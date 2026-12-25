"""Build a toolchain beside the pinned upstream libraries. Leave elan defaults intact."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import sys
import subprocess as sp

here = Path(__file__).resolve().parents[1]
os.chdir(here)
lock = json.loads(Path('architecture-lock.json').read_text())
spec = lock['lean_spec']
build = here / '.build'
out = build / 'toolchain'
lib = build / 'lean'
c = build / 'c'
for directory in (lib, c, out / 'bin'):
    directory.mkdir(exist_ok=True, parents=True)

prefix = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip()).resolve()
if prefix == out.resolve():
    raise SystemExit('select the upstream toolchain to bootstrap glean')
lean = prefix / 'bin/lean'
leanc = prefix / 'bin/leanc'
version = sp.check_output([lean, '--version'], text=True)
if 'version 4.35.0,' not in version:
    raise SystemExit('select leanprover/lean4:v4.35.0 for this checkout')
os.environ['LEAN_PATH'] = str(lib)

def run(*argv):
    sp.run(argv, check=True)

def link(target, path):
    if path.is_symlink():
        path.unlink()
    path.symlink_to(target)

def compile_module(root, name):
    (lib / name).parent.mkdir(exist_ok=True, parents=True)
    stem = name.replace('/', '.')
    result = sp.run([lean, '-DwarningAsError=true', '-R', root,
        '-c', c / (stem + '.c'), '-o', lib / (name + '.olean'),
        root / (name + '.lean')], text=True, stdout=sp.PIPE)
    (build / (stem + '.log')).write_text(result.stdout)
    if result.returncode:
        raise SystemExit(result.stdout or f'failed to compile {name}')
    return result.stdout

def reports(log):
    if 'sorryAx' in log:
        raise SystemExit('unfinished proof')
    for axioms in re.findall(r'depends on axioms:\s*\[([^]]*)\]', log):
        if {x.strip() for x in axioms.split(',') if x.strip()} - set(spec['allowed_axioms']):
            raise SystemExit(axioms)
    return set(re.findall(r"^'([^']+)'\s+(?:depends on axioms|does not depend on any axioms)", log, re.M))

seen = set()
for filename in spec['required_files']:
    seen.update(reports(compile_module(Path(spec['root']), Path(filename).stem)))
seen.update(reports(compile_module(Path('src'), 'history')))
# the language stands on qbit's arbitrary state, held here byte for byte at its commit
state = lock['law']['state']
if hashlib.sha256(Path(state['file']).read_bytes()).hexdigest() != state['sha256']:
    raise SystemExit(f"{state['file']} is not the file of {state['from']} at {state['commit'][:7]}")
parts = ('glean/step', 'qbit/state', 'glean/protocol', 'glean/speak')
for part in parts:
    seen.update(reports(compile_module(Path('src'), part)))
required_theorems = set(spec['required_theorems']) | set(lock['law'].get('required_theorems', []))
missing = required_theorems - seen
if missing:
    raise SystemExit('missing axiom reports: ' + ', '.join(sorted(missing)))
for sym in lock.get('mandatory_generated_symbols', []):
    if sym not in (c / 'model.c').read_text():
        raise SystemExit(f'missing generated symbol: {sym}')
print(f'{len(seen)} axiom reports checked', flush=True)
run(sys.executable, 'tools/worker.py', prefix, build / 'worker.lean')
compile_module(build, 'worker')
compile_module(Path('src'), 'glean')
for sub in ['include', 'share', 'src']:
    link(prefix / sub, out / sub)
# the language stands in the toolchain's own library. a law needs nothing but its import
if (out / 'lib').is_symlink():
    (out / 'lib').unlink()
(out / 'lib/lean/glean').mkdir(exist_ok=True, parents=True)
for path in (prefix / 'lib').iterdir():
    if path.name != 'lean':
        link(path, out / 'lib' / path.name)
for path in (prefix / 'lib/lean').iterdir():
    link(path, out / 'lib/lean' / path.name)
(out / 'lib/lean/qbit').mkdir(exist_ok=True)
for part in parts:
    shutil.copy2(lib / (part + '.olean'), out / 'lib/lean' / (part + '.olean'))
for path in (prefix / 'bin').iterdir():
    if path.name in ('lean', 'glean'):
        continue
    dest = out / 'bin' / path.name
    if path.name == 'lake':
        if dest.is_symlink():
            dest.unlink()
        shutil.copy2(path, dest)
    else:
        link(path, dest)
run(leanc, '-O2', '-Dmain=glean_main', '-c', c / 'glean.c', '-o', build / 'glean.o')
run(os.environ.get('CC', 'cc'), '-O2', '-c', 'src/main.c', '-o', build / 'main.o')
rpath = '@executable_path' if sys.platform == 'darwin' else '$ORIGIN'
run(leanc, '-leanshared', '-O2', 'src/prefix.c', build / 'main.o', build / 'glean.o',
    *(c / (x + '.c') for x in ('worker', 'history', 'model', 'cavity_core', 'jolt_spec', 'intent_header')),
    f'-Wl,-rpath,{rpath}/../lib', f'-Wl,-rpath,{rpath}/../lib/lean', '-o', out / 'bin/glean')
link('glean', out / 'bin/lean')
run(out / 'bin/glean', '--glean-version')
