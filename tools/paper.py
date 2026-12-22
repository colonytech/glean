"""Compare clean builds of the abilitesophi v1.2.0 proof tree.

Point the command at the paper's lean directory after fetching its Lake
dependencies. Only the package libraries enter LEAN_PATH. Each run builds all
paper modules in an empty directory and checks the resulting axiom report.
"""
import argparse
import concurrent.futures as cf
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
FLAGS = ['-j2', '-DwarningAsError=true']
WORKERS = 3


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def build(compiler, source, packages, work):
    src, out = work / 'paper', work / 'objects'
    src.mkdir()
    out.mkdir()
    for f in [*source.glob('*.lean'), source / 'audit.py']:
        shutil.copyfile(f, src / f.name)
    names = {f.stem for f in src.glob('*.lean')} - {'Audit'}
    require(len(names) == 77, 'expected 77 modules plus Audit.lean')
    deps = {n: set(re.findall(r'^import (\S+)', (src / (n + '.lean')).read_text(),
                              re.MULTILINE)) & names for n in names}
    libs = [p / '.lake/build/lib/lean' for p in sorted(packages.iterdir()) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
    env.pop('LEAN_SRC_PATH', None)
    done = {}

    def compile_module(name):
        start = time.monotonic()
        sp.run([compiler, *FLAGS, '-o', out / (name + '.olean'), name + '.lean'],
               cwd=src, env=env, check=True, timeout=180)
        return round(1000 * (time.monotonic() - start), 2)

    start = time.monotonic()
    with cf.ThreadPoolExecutor(max_workers=WORKERS) as pool:
        jobs = {}
        while deps or jobs:
            for name in sorted(deps):
                if len(jobs) == WORKERS:
                    break
                if deps[name] <= done.keys():
                    jobs[pool.submit(compile_module, name)] = name
                    del deps[name]
            require(jobs, f'unresolved module dependencies {deps}')
            for job in cf.wait(jobs, return_when=cf.FIRST_COMPLETED).done:
                name = jobs.pop(job)
                done[name] = job.result()
                print(compiler.name, len(done), name, done[name], flush=True)
    report = sp.check_output([compiler, FLAGS[1], 'Audit.lean'],
                             cwd=src, env=env, timeout=180)
    (src / 'audit.log').write_bytes(report)
    summary = sp.check_output([sys.executable, 'audit.py'], cwd=src, text=True)
    elapsed = round(time.monotonic() - start, 2)
    require('883 distinct public declarations checked' in summary, summary)
    print(compiler.name, elapsed, summary.strip(), flush=True)
    return dict(elapsed_s=elapsed, module_ms=done, audit=summary.splitlines()), report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('paper', type=Path)
    p.add_argument('--packages', type=Path, help='defaults to the paper project .lake/packages')
    p.add_argument('--lean', type=Path)
    p.add_argument('--glean', type=Path, default=ROOT / '.build/toolchain/bin/glean')
    p.add_argument('--output', type=Path, default=ROOT / '.build/paper.json')
    args = p.parse_args()
    source = args.paper.resolve()
    packages = (args.packages or source / '.lake/packages').resolve()
    require(packages.is_dir(), 'fetch the paper dependencies first')
    lean = args.lean or Path(sp.check_output(['lean', '--print-prefix'],
                                           cwd=ROOT, text=True).strip()) / 'bin/lean'
    tools = {'lean': lean.resolve(), 'glean': args.glean.resolve()}
    versions = {k: sp.check_output([v, '--version'], text=True).strip() for k, v in tools.items()}
    require(versions['lean'] == versions['glean'] and '4.35.0,' in versions['lean'],
            f'expected matching Lean 4.35.0 compilers {versions}')
    version = sp.check_output([tools['glean'], '--glean-version'], text=True).strip()
    order = ['lean', 'glean', 'glean', 'lean']
    data = dict(lean=versions['lean'], glean=version, options=FLAGS, workers=WORKERS,
                modules=77, order=order, runs=[])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    reference = None
    for key in order:
        with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
            row, report = build(tools[key], source, packages, Path(tmp))
        if reference is None:
            reference = report
        require(reference == report, 'different declaration or axiom reports')
        data['runs'].append(dict(compiler=key, **row))
    data['identical_audit_output'] = True
    args.output.write_text(json.dumps(data, indent=2) + '\n')


if __name__ == '__main__':
    main()
