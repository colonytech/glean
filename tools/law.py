"""law.py FOLDER: every law in it, through the eight phases in their order.

    model      the law itself, written once and forward
    proof      it loses nothing, checked by the kernel, and `returns` stands for it
    native1-3  the c it prints, at -O3, at -O0 and with every number the theorem asks for looked at
    retire     no way back is written by hand anywhere in the folder
    positive   the three stand on one digest far out, and all of them come back to the bytes they left
    witness    not one of the numbers was wrong

a file whose name begins with refused holds laws that would lose something, laws that step out of a closed world and worlds
that are not what they say. each has to be refused where it stands, in the words above it. a closed world also gives its
seal, and the seal has to say that nothing in it was written anywhere else. names after the folder choose the files."""
import json, os, re, subprocess as sp, sys, time
from pathlib import Path

root = Path(__file__).resolve().parents[1]
glean = root / '.build/toolchain/bin/glean'
folder = Path(sys.argv[1]).resolve()
names = sys.argv[2:]
out = root / '.build/law'; out.mkdir(parents=True, exist_ok=True)
cc = os.environ.get('CC', 'cc')
flags = ['-std=c11', '-Wall', '-Wextra', '-Werror', '-I', out, '-I', folder]
bad = good = 0

def told(ok, what):
    global bad, good
    bad += not ok
    good += bool(ok)
    print(f"{what:<92}{'pass' if ok else 'FAIL'}", flush=True)

all_laws = [p for p in sorted(folder.glob('*.lean')) if not names or any(p.stem.startswith(x) for x in names)]
batched_laws = [p for p in all_laws if not p.name.startswith('refused')]
batch_ok = False
batch_t = 0.0
if len(batched_laws) >= 2:
    t0 = time.perf_counter()
    bp = sp.run([glean, '--law-batch', out, '--seal', *batched_laws], capture_output=True, text=True)
    batch_t = time.perf_counter() - t0
    batch_ok = (bp.returncode == 0)

for law in all_laws:
    if law.name.startswith('refused'):
        text = law.read_text().splitlines()
        rows = [json.loads(x) for x in sp.run([glean, '--json', law], capture_output=True, text=True).stdout.splitlines()]
        said = {r['pos']['line']: r['data'] for r in rows if r['severity'] == 'error'}
        due = [n for n, line in enumerate(text, 1) if line.startswith(('law ', 'world ')) and text[n - 2].startswith('-- ')]
        for n in due:
            told(text[n - 2][3:] in said.get(n, ''), f"{law.stem} {re.split(r'[ (]', text[n - 1])[1]}: {text[n - 2][3:]}")
        told(len(said) == len(due), 'and nothing else is said')
        continue
    inc_path = out / (law.stem + '.inc')
    seal_path = out / (law.stem + '.seal')
    if batch_ok and inc_path.exists() and seal_path.exists():
        told(True, f'{law.stem}: it loses nothing, checked and printed in {batch_t / len(batched_laws):.2f} s (batched)')
    else:
        t = time.perf_counter()
        p = sp.run([glean, '--law', '--seal-out', seal_path, law], capture_output=True, text=True)
        t = time.perf_counter() - t
        told(p.returncode == 0, f'{law.stem}: it loses nothing, checked and printed in {t:.2f} s')
        if p.returncode:
            print(p.stdout + p.stderr); continue
        inc_path.write_text(p.stdout)
    c = law.with_suffix('.c')
    if not c.exists():
        continue
    told(not re.search(r'^static [^\n]*_back\(', c.read_text(), re.M), f'{law.stem}: no way back is written by hand')
    digests = []
    for name, extra in (('o3', ['-O3']), ('o0', ['-O0']), ('true', ['-O2', '-DGLEAN_TRUE'])):
        exe = out / f'{law.stem}-{name}'
        sp.run([cc, *extra, *flags, c, '-o', exe, '-lm'], check=True)
        r = sp.run([exe], capture_output=True, text=True)
        digests.append(r.stdout.strip())
        if name == 'true':
            told(r.returncode == 0 and re.search(r'^\d+ numbers were asked for and 0 of them were wrong$', r.stderr, re.M) is not None, f'{law.stem}: {r.stderr.strip()}')
        elif r.returncode:
            told(False, f'{law.stem}: {name} did not come back')
    told(len(set(digests)) == 1 and digests[0].endswith('returned'), f'{law.stem}: {digests[0]}, one digest on three builds')
    seal = json.loads(seal_path.read_text() if seal_path.exists() else (sp.run([glean, '--seal', law], capture_output=True, text=True).stdout or '{}'))
    if seal.get('closed'):
        told(seal['foreign'] == [], f"{law.stem}: closed, {len(seal['registers'])} registers, {len(seal['laws'])} laws, nothing in it that glean did not print")
print(f'{good} passes and {bad} failures')
sys.exit(bad > 0)
