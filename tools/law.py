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
glean = Path(os.environ.get('GLEAN', str(root / '.build/toolchain/bin/glean')))
folder = Path(sys.argv[1]).resolve()
names = sys.argv[2:]
out = root / '.build/law'; out.mkdir(parents=True, exist_ok=True)
cc = os.environ.get('CC', 'cc')
flags = ['-std=c11', '-Wall', '-Wextra', '-Werror', '-I', out, '-I', folder]
bad = good = 0
SEAL_KEYS = {'glean', 'world', 'closed', 'bytes', 'registers', 'lent', 'fns', 'laws', 'foreign'}

def told(ok, what):
    global bad, good
    bad += not ok
    good += bool(ok)
    print(f"{what:<92}{'pass' if ok else 'FAIL'}", flush=True)

def load_seal(law_path):
    p = sp.run([glean, '--seal', law_path], capture_output=True, text=True)
    if p.returncode != 0 or not p.stdout.strip():
        return None, (p.stdout + p.stderr).strip() or f'exit {p.returncode} with empty seal'
    try:
        data = json.loads(p.stdout)
    except json.JSONDecodeError as e:
        return None, f'invalid seal json: {e}'
    if not isinstance(data, dict):
        return None, 'seal report is not a json object'
    missing = sorted(SEAL_KEYS - set(data))
    if missing:
        return None, f"incomplete seal report, missing {', '.join(missing)}"
    if (not isinstance(data['world'], str) or not data['world']
            or not isinstance(data['closed'], bool)
            or not isinstance(data['registers'], list)
            or not isinstance(data['lent'], list)
            or not isinstance(data['fns'], list)
            or not isinstance(data['laws'], list)
            or not isinstance(data['foreign'], list)
            or not data['laws']):
        return None, 'incomplete or malformed seal fields'
    for item in data['laws']:
        if not isinstance(item, dict) or not isinstance(item.get('name'), str) or not item['name']:
            return None, 'malformed law entry in seal report'
    return data, None

all_laws = sorted(folder.glob('*.lean'))
if not all_laws:
    told(False, f'no .lean law files found in {folder.name}')

matched = 0
matched_names = {x: 0 for x in names}
for law in all_laws:
    if names:
        hits = [x for x in names if law.stem.startswith(x)]
        if not hits:
            continue
        for x in hits:
            matched_names[x] += 1
    matched += 1
    if law.name.startswith('refused'):
        text = law.read_text().splitlines()
        p_ref = sp.run([glean, '--json', law], capture_output=True, text=True)
        due = [n for n, line in enumerate(text, 1) if line.startswith(('law ', 'world ')) and n >= 2 and text[n - 2].startswith('-- ')]
        if not due:
            told(False, f'{law.stem}: refused file declares no expected error lines')
            continue
        if p_ref.returncode == 0:
            told(False, f'{law.stem}: refused file exited 0 unexpectedly')
            continue
        rows = []
        parse_err = None
        for raw_line in p_ref.stdout.splitlines():
            if not raw_line.strip():
                continue
            try:
                rows.append(json.loads(raw_line))
            except json.JSONDecodeError as e:
                parse_err = str(e)
                break
        if parse_err or not rows:
            told(False, f'{law.stem}: incomplete diagnostic json ({parse_err or "empty output"})')
            continue
        said = {}
        for r in rows:
            if not isinstance(r, dict) or 'severity' not in r:
                continue
            if r['severity'] == 'error':
                pos = r.get('pos')
                if not isinstance(pos, dict) or 'line' not in pos or 'data' not in r:
                    parse_err = 'error row missing pos.line or data'
                    break
                said[pos['line']] = str(r['data'])
        if parse_err:
            told(False, f'{law.stem}: {parse_err}')
            continue
        for n in due:
            told(text[n - 2][3:] in said.get(n, ''), f"{law.stem} {re.split(r'[ (]', text[n - 1])[1]}: {text[n - 2][3:]}")
        told(len(said) == len(due), 'and nothing else is said')
        continue
    t = time.perf_counter()
    p = sp.run([glean, '--law', law], capture_output=True, text=True)
    t = time.perf_counter() - t
    ok_law = p.returncode == 0 and bool(p.stdout.strip())
    told(ok_law, f'{law.stem}: it loses nothing, checked and printed in {t:.2f} s')
    if not ok_law:
        print(p.stdout + p.stderr); continue
    (out / (law.stem + '.inc')).write_text(p.stdout)
    law_src = law.read_text()
    is_nested_decl = re.search(r'^world\s+\w+\s+nested\s+where\b', law_src, re.M) is not None
    is_closed_decl = re.search(r'^world\s+\w+\s+closed\s+where\b', law_src, re.M) is not None
    c = law.with_suffix('.c')
    if c.exists():
        told(not re.search(r'^static [^\n]*_back\(', c.read_text(), re.M), f'{law.stem}: no way back is written by hand')
        digests = []
        build_ok = True
        for name, extra in (('o3', ['-O3']), ('o0', ['-O0']), ('true', ['-O2', '-DGLEAN_TRUE'])):
            exe = out / f'{law.stem}-{name}'
            cp = sp.run([cc, *extra, *flags, c, '-o', exe, '-lm'], capture_output=True, text=True)
            if cp.returncode != 0:
                told(False, f'{law.stem}: {name} failed to compile')
                print(cp.stdout + cp.stderr)
                build_ok = False
                break
            r = sp.run([exe], capture_output=True, text=True)
            digests.append(r.stdout.strip())
            if name == 'true':
                witness_lines = re.findall(r'^(\d+) numbers were asked for and (\d+) of them were wrong$', r.stderr, re.M)
                witness_ok = (r.returncode == 0 and len(witness_lines) == 1 and witness_lines[0][1] == '0')
                told(witness_ok, f'{law.stem}: {r.stderr.strip() or "missing witness report"}')
            elif r.returncode != 0:
                told(False, f'{law.stem}: {name} did not come back')
                build_ok = False
        if build_ok:
            told(len(digests) == 3 and len(set(digests)) == 1 and bool(digests[0]) and digests[0].endswith('returned'),
                 f'{law.stem}: {digests[0]}, one digest on three builds')
    seal, seal_err = load_seal(law)
    if seal_err is not None:
        told(False, f'{law.stem}: seal failed ({seal_err[:80]})')
        continue
    if is_nested_decl:
        nest = seal.get('nest', [])
        regs = [r for r in seal.get('registers', []) if r.get('name') not in nest]
        reached = [r for r in seal.get('registers', []) if r.get('name') in nest]
        direct = (bool(regs) and all(r.get('laid') in (['1'], ['2']) and re.search(r'\d+', str(r.get('type', ''))) for r in regs)
                  and all(r.get('laid') == [] and re.search(r'\d+', str(r.get('type', ''))) for r in reached))
        size = sum(int(re.search(r'\d+', r['type'])[0]) // 8 * int(r['laid'][0])
                   for r in regs) if direct else 0
        told(seal.get('closed') is True and seal.get('nested') is True and seal.get('foreign') == []
             and 0 < size <= 4096 and seal.get('cursor_bytes') == size,
             f'{law.stem}: nested cursor, {size} bytes' + (f', and {len(reached)} registers of the nest that it reaches' if reached else ''))
    if is_closed_decl or seal.get('closed'):
        told(seal.get('closed') is True and seal['foreign'] == [] and len(seal['registers']) > 0 and len(seal['laws']) > 0,
             f"{law.stem}: closed, {len(seal['registers'])} registers, {len(seal['laws'])} laws, nothing in it that glean did not print")

for x, count in matched_names.items():
    if count == 0:
        told(False, f'no law matching filter {x} in {folder.name}')
if matched == 0 or (good == 0 and bad == 0):
    told(False, f'no law checks executed in {folder.name}')
print(f'{good} passes and {bad} failures')
sys.exit(bad > 0)
