"""law.py FOLDER: every law in it, through the eight phases in their order.

    model      the law itself, written once and forward
    proof      it loses nothing, checked by the kernel, and `returns` stands for it
    native1-3  the c it prints, at -O3, at -O0 and with every number the theorem asks for looked at
    retire     no way back is written by hand anywhere in the folder
    positive   the three stand on one digest far out, and all of them come back to the bytes they left
    witness    not one of the numbers was wrong

a file called refused.lean holds laws that would lose something. each has to be refused, in the words above it."""
import json, os, re, subprocess as sp, sys, time
from pathlib import Path

root = Path(__file__).resolve().parents[1]
glean = root / '.build/toolchain/bin/glean'
folder = Path(sys.argv[1]).resolve()
out = root / '.build/law'; out.mkdir(parents=True, exist_ok=True)
cc = os.environ.get('CC', 'cc')
flags = ['-std=c11', '-Wall', '-Wextra', '-Werror', '-I', out, '-I', folder]
bad = 0

def told(ok, what):
    global bad
    bad += not ok
    print(f"{what:<92}{'pass' if ok else 'FAIL'}", flush=True)

for law in sorted(folder.glob('*.lean')):
    if law.name == 'refused.lean':
        text = law.read_text().splitlines()
        rows = [json.loads(x) for x in sp.run([glean, '--json', law], capture_output=True, text=True).stdout.splitlines()]
        said = {r['pos']['line']: r['data'] for r in rows if r['severity'] == 'error'}
        for n, line in enumerate(text, 1):
            if line.startswith('law '):
                told(text[n - 2][3:] in said.get(n, ''), f"{law.stem} {line.split()[1]}: {text[n - 2][3:]}")
        told(len(said) == sum(x.startswith('law ') for x in text), 'and nothing else is said')
        continue
    t = time.perf_counter()
    p = sp.run([glean, '--law', law], capture_output=True, text=True)
    t = time.perf_counter() - t
    told(p.returncode == 0, f'{law.stem}: it loses nothing, checked and printed in {t:.2f} s')
    if p.returncode:
        print(p.stdout + p.stderr); continue
    (out / (law.stem + '.inc')).write_text(p.stdout)
    c = law.with_suffix('.c')
    if not c.exists():
        continue
    told(not re.search(r'^static [^\n]*_back\(', c.read_text(), re.M), f'{law.stem}: no way back is written by hand')
    digests = []
    for name, extra in (('o3', ['-O3']), ('o0', ['-O0']), ('true', ['-O2', '-DGLEAN_TRUE'])):
        exe = out / f'{law.stem}-{name}'
        sp.run([cc, *extra, *flags, c, '-o', exe], check=True)
        r = sp.run([exe], capture_output=True, text=True)
        digests.append(r.stdout.strip())
        if name == 'true':
            told(r.returncode == 0 and re.search(r'^\d+ numbers were asked for and 0 of them were wrong$', r.stderr, re.M) is not None, f'{law.stem}: {r.stderr.strip()}')
        elif r.returncode:
            told(False, f'{law.stem}: {name} did not come back')
    told(len(set(digests)) == 1 and digests[0].endswith('returned'), f'{law.stem}: {digests[0]}, one digest on three builds')
sys.exit(bad > 0)
