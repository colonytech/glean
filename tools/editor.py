"""Exercise a real editor session against the selected toolchain and its bootstrap."""
import json, os, pathlib, signal, statistics, subprocess, sys, tempfile, time

def send(p, payload):
    data = json.dumps(dict(jsonrpc="2.0", **payload)).encode()
    p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(data) + data)
    p.stdin.flush()

def receive(p):
    length = None
    while True:
        line = p.stdout.readline()
        if not line:
            raise RuntimeError("language server closed its output")
        if line == b"\r\n":
            break
        if line.lower().startswith(b"content-length:"):
            length = int(line.split(b":")[1])
    return json.loads(p.stdout.read(length))

def session(binary, cwd, versions):
    env = dict(os.environ, GLEAN_TRACE="1")
    for name in ("LEAN_SYSROOT", "LEAN_WORKER_PATH", "LEAN_PATH"):
        env.pop(name, None)
    doc = cwd / "Branch.lean"
    doc.write_text(versions[0])
    uri = doc.as_uri()
    log = cwd / (binary.name + ".log")
    samples, observed = [], []
    with log.open("w") as err:
        p = subprocess.Popen([str(binary), "--server", "-Dserver.reportDelayMs=0"],
            cwd=cwd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=err, start_new_session=True)
        def msg(method, params, id=None):
            payload = dict(method=method, params=params)
            if id is not None:
                payload["id"] = id
            send(p, payload)
        def until(ticket, version):
            errors = None
            while True:
                event = receive(p)
                if "method" in event and "id" in event:
                    send(p, {"id":event["id"], "result":None})
                elif event.get("id") == ticket:
                    if "error" in event:
                        raise RuntimeError(event)
                    return errors
                elif event.get("method") == "textDocument/publishDiagnostics":
                    params = event["params"]
                    if params["uri"] == uri and params.get("version",version) == version:
                        errors = [(m.get("severity"), m["message"], m["range"]) for m in params["diagnostics"]]
        try:
            msg("initialize", {"processId":os.getpid(),"rootUri":cwd.as_uri(),"capabilities":{}}, 0)
            until(0, 0)
            msg("initialized", {})
            for v, source in enumerate(versions, 1):
                start = time.monotonic_ns()
                td = {"uri":uri, "version":v}
                if v == 1:
                    msg("textDocument/didOpen", {"textDocument":dict(td, languageId="lean4", text=source)})
                else:
                    msg("textDocument/didChange", {"textDocument":td, "contentChanges":[{"text":source}]})
                msg("textDocument/waitForDiagnostics", td, v)
                diags = until(v, v)
                samples.append(round((time.monotonic_ns()-start)/1e6, 2))
                if diags is None:
                    raise RuntimeError(f"no versioned diagnostics at edit {v}")
                observed.append(diags)
            msg("textDocument/didClose", {"textDocument":{"uri":uri}})
            msg("shutdown", {}, len(versions)+1)
            until(len(versions)+1, 0)
            send(p, {"method":"exit"})
            p.stdin.close()
            p.wait(timeout=15)
        finally:
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGTERM)
                p.wait()
            err.flush()
            if sys.exc_info()[0]:
                print(log.read_text()[-2200:], file=sys.stderr)
    hits = log.read_text().count("glean editor restore")
    print(binary.name, "ms", samples, "restores", hits, flush=True)
    return observed, samples, hits

def run():
    def timeout(*unused):
        raise TimeoutError("LSP response timeout")
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(120)
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d).resolve()
        body = pathlib.Path(sys.argv[3]).read_text() if len(sys.argv) > 3 else "".join(
            f"theorem t{i} (n : Nat) : n + 0 = n := by simp\n" for i in range(128))
        good = "import Std\nexample : 1 = 1 := rfl\n" + body.removeprefix("import Std\n")
        bad = good.replace("1 = 1", "1 = 2", 1)
        fresh = good + "\nexample : 2 = 2 := rfl\n"
        versions = [good,bad] * 4 + [fresh,good] + [good+f"\n-- {i}\n" for i in range(9)] + [bad,good]
        ref, a, _ = session(pathlib.Path(sys.argv[1]).resolve(), path, versions)
        got, b, hits = session(pathlib.Path(sys.argv[2]).resolve(), path, versions)
        for k,(x,y) in enumerate(zip(ref,got)):
            if x != y:
                raise RuntimeError(f"diagnostics mismatch {k+1}: {x[:1]} vs {y[:1]}")
            if any(d[0]==1 for d in x) != (versions[k]==bad):
                raise RuntimeError(f"unexpected compiler verdict {k+1}: {x[:1]}")
        if hits != 7:
            raise RuntimeError(f"expected 7 restores, observed {hits}")
        times = [statistics.median(t[2:8]) for t in (a,b)]
        print("matching diagnostics", len(got), "alternating edit median ms", times,
              "ratio", round(times[0]/times[1],2))

if __name__ == "__main__":
    run()
