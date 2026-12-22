"""Rebuild four paper modules with two distinct import headers.

Start with a clean Lean build. Hide the four original objects, retain the
other 73, then audit each replacement set with the stock compiler.
"""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess as sp
import tempfile
import time

from paper import ROOT, build, require

SOURCES = ['Bias.lean', 'Switch.lean', 'Noise.lean', 'Double.lean']


def compare(lean, glean, packages, work, reference):
    src, deps = work / 'paper', work / 'objects'
    expected = {Path(f).with_suffix('.olean').name for f in SOURCES}
    # Only the disposable baseline produced by build() is modified.
    for name in expected:
        (deps / name).unlink()
    require(len(list(deps.glob('*.olean'))) == 73, 'expected 73 fixed modules')
    libs = [p / '.lake/build/lib/lean' for p in sorted(packages.iterdir()) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [deps, *libs])))
    env.pop('LEAN_SRC_PATH', None)
    order = ['lean', 'glean', 'glean', 'lean']
    times = {'lean': [], 'glean': []}
    for i, key in enumerate(order):
        dest = work / str(i)
        start = time.perf_counter()
        if key == 'lean':
            dest.mkdir()
            for name in SOURCES:
                sp.run([lean, '-o', dest / Path(name).with_suffix('.olean'), name],
                       cwd=src, env=env, check=True, timeout=120)
        else:
            sp.run([glean, '--compile-batch', dest, *SOURCES], cwd=src,
                   env=env, check=True, timeout=180)
        elapsed = round((time.perf_counter() - start) * 1000, 3)
        require({x.name for x in dest.glob('*.olean')} == expected, 'wrong object set')
        check_env = dict(env, LEAN_PATH=str(dest) + os.pathsep + env['LEAN_PATH'])
        report = sp.check_output([lean, '-DwarningAsError=true', 'Audit.lean'],
                                 cwd=src, env=check_env, timeout=120)
        require(report == reference, 'different declaration or axiom reports')
        print(key, elapsed, 'ms, identical audit', flush=True)
        times[key].append(elapsed)
    med = {k: round(statistics.median(v), 3) for k, v in times.items()}
    return dict(sources=SOURCES, order=order, unit='ms', times=times, median_ms=med,
                ratio=round(med['lean'] / med['glean'], 2), identical_audit_output=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('paper', type=Path)
    p.add_argument('--packages', type=Path)
    p.add_argument('--lean', type=Path)
    p.add_argument('--glean', type=Path, default=ROOT / '.build/toolchain/bin/glean')
    p.add_argument('--output', type=Path, default=ROOT / '.build/subset.json')
    args = p.parse_args()
    source = args.paper.resolve()
    packages = (args.packages or source / '.lake/packages').resolve()
    require(packages.is_dir(), 'fetch the paper dependencies first')
    lean = args.lean or Path(sp.check_output(['lean', '--print-prefix'],
                                           cwd=ROOT, text=True).strip()) / 'bin/lean'
    lean, glean = lean.resolve(), args.glean.resolve()
    version = sp.check_output([lean, '--version'])
    require(b'4.35.0,' in version and version == sp.check_output([glean, '--version']),
            'expected matching Lean 4.35.0 compilers')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.output.parent.resolve()) as tmp:
        work = Path(tmp)
        _, report = build(lean, source, packages, work)
        result = compare(lean, glean, packages, work, report)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(result['median_ms'], result['ratio'])


if __name__ == '__main__':
    main()
