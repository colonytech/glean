"""Compile eight new modules, import the objects with Lean, then reject a broken set."""
import json
import os
from pathlib import Path
import statistics
import subprocess as sp
import tempfile
from time import perf_counter_ns

root = Path(__file__).resolve().parents[1]
lean = Path(sp.check_output(['lean', '--print-prefix'], cwd=root, text=True).strip()) / 'bin/lean'
glean = root / '.build/toolchain/bin/glean'
modules = [f'Group.Mod{i}' for i in range(8)]
files = [name.replace('.', '/') + '.lean' for name in modules]


def run(*args, expected=0, inputs=''):
    env = dict(os.environ, LEAN_PATH=str(inputs))
    p = sp.run(args, cwd=project, env=env, capture_output=True, timeout=120)
    if p.returncode != expected:
        raise RuntimeError((p.returncode, args, p.stdout[-1000:], p.stderr[-1000:]))
    return p.stdout


def compile_set(tool, dest):
    if tool == 'lean':
        (dest / 'Group').mkdir(parents=True)
        for name in files:
            run(lean, '-o', (dest / name).with_suffix('.olean'), name)
    else:
        run(glean, '--compile-batch', dest, *files)


def audit(dest):
    objects = {str(p.relative_to(dest)) for p in dest.rglob('*.olean')}
    expected = {str(Path(f).with_suffix('.olean')) for f in files}
    if objects != expected:
        raise RuntimeError(('object set', objects, expected))
    return run(lean, 'Audit.lean', inputs=dest)


with tempfile.TemporaryDirectory(dir=root / '.build') as d:
    project = Path(d).resolve()
    (project / 'Group').mkdir()
    for i, name in enumerate(files):
        (project / name).write_text(
            f'import Lean\nprivate def x := {i}\n'
            f'theorem checked{i} : x + 1 = {i + 1} := rfl\n')
    (project / 'Audit.lean').write_text(''.join(f'import {n}\n' for n in modules) +
        ''.join(f'#print axioms checked{i}\n' for i in range(len(files))))
    ref = None
    times = {'lean': [], 'glean': []}
    for i in range(4):
        for tool in (['lean', 'glean'] if i % 2 == 0 else ['glean', 'lean']):
            dest = project / (tool + str(i))
            start = perf_counter_ns()
            compile_set(tool, dest)
            times[tool].append(round((perf_counter_ns() - start) / 1e6, 3))
            observed = audit(dest)
            if ref is None:
                ref = observed
            if observed != ref or len(observed.splitlines()) != len(files):
                raise RuntimeError(('audit mismatch', observed))
            print(tool, i, times[tool][-1], flush=True)

    # The second source cannot refer to an earlier declaration without its import.
    (project / 'Broken.lean').write_text('import Lean\n#check checked0\n')
    (project / 'Other.lean').write_text('import Std\nexample : 1 = 1 := rfl\n')
    out = project / 'broken'
    got = run(glean, '--compile-batch', out, files[0], 'Other.lean', 'Broken.lean', expected=1)
    if got != run(lean, 'Broken.lean', expected=1) or (out / 'Broken.olean').exists():
        raise RuntimeError(('isolation failure', got))
    (project / 'False.lean').write_text('import Lean\nexample : 1 = 2 := rfl\n')
    got = run(glean, '--compile-batch', project / 'invalid', 'False.lean', expected=1)
    if got != run(lean, 'False.lean', expected=1) or (project / 'invalid/False.olean').exists():
        raise RuntimeError(('invalid proof', got))
    print('stock imports, private names, diagnostic parity and invalid proofs passed')
    med = {k: statistics.median(v) for k, v in times.items()}
    result = dict(run='python3 tools/compile.py', modules=modules, rounds=4, unit='ms',
        baseline='Eight lean -o invocations, one per module',
        candidate='One glean --compile-batch invocation',
        timed='Directory creation, compilation and object writes. Stock imports run after timing.',
        upstream=run(lean, '--version').decode().strip(), audit=ref.decode().splitlines(),
        times=times, median_ms=med, ratio=round(med['lean'] / med['glean'], 2))
    (root / '.build/compile.json').write_text(json.dumps(result, indent=2) + '\n')
    print(med, result['ratio'])
