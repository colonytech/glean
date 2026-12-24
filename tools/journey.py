"""Exercise a local Lake project, compilation, imported proofs, rejected edits and branch replay."""
import json
import os
import subprocess as sp
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
tools = root / '.build/toolchain/bin'
g = tools / 'glean'
lean = Path(sp.check_output(['lean', '--print-prefix'], text=True, cwd=root).strip()) / 'bin/lean'

with tempfile.TemporaryDirectory(dir=root / '.build') as work:
    os.chdir(work)
    env = dict(os.environ, LEAN_PATH='.')
    def run(*cmd, ok=True, stdin=None):
        p = sp.run(cmd, text=True, capture_output=True, input=stdin, env=env, timeout=90)
        if p.returncode != (0 if ok else 1):
            raise RuntimeError((cmd, p.returncode, p.stdout, p.stderr))
        return p.stdout

    Path('lakefile.toml').write_text('name = "trial"\n[[lean_lib]]\nname = "Trial"\n')
    Path('Trial.lean').write_text('def twice (n : Nat) := n+n\n')
    assert 'glean 0.5.0' in run(tools / 'lake', 'env', 'lean', '--glean-version')
    run(tools / 'lake', 'build', 'Trial')
    assert Path('.lake/build/lib/lean/Trial.olean').exists()
    run(g, '-o', 'Trial.olean', '-i', 'Trial.ilean', '-c', 'Trial.c', 'Trial.lean')
    assert all(Path('Trial.' + ext).stat().st_size for ext in ('olean', 'ilean', 'c'))
    Path('Run.lean').write_text('import Trial\ndef main : IO Unit := IO.println (twice 21)\n')
    assert run(g, '--run', 'Run.lean').strip() == '42'
    assert run(g, '--stdin', stdin='#eval 3 * 14\n') == '42\n'

    prefix = 'import Trial\n-- α β γ\ntheorem h : twice 21 = '
    text = prefix + '42 := rfl\n'
    bad = prefix + '43 := rfl\n'
    Path('A.lean').write_text(text)
    Path('B.lean').write_text('import Trial\nexample : twice 21 = 42 := h\n')
    Path('C.lean').write_text('import Trial\nprivate def h := twice 21\n#eval h\n')
    Path('D.lean').write_text('import Std\n#check Nat\n')
    good = ['A.lean', 'C.lean', 'D.lean', 'A.lean']
    assert run(g, '--batch', *good) == ''.join(run(lean, x) for x in good)
    assert run(g, '--batch', 'A.lean', 'B.lean', ok=False) == run(lean, 'B.lean', ok=False)
    assert run(g, 'B.lean', ok=False) == run(lean, 'B.lean', ok=False)
    edits = [
        {'op':'read'},
        {'op':'edit','start':len(prefix),'stop':len(prefix)+2,'text':'43'},
        {'op':'undo'},
        {'op':'check','text':text + '#check h\n'},
        {'op':'redo','revision':2},
        {'op':'undo'},
        {'op':'redo','revision':2},
        {'op':'edit','start':2,'stop':999,'text':''},
        {'op':'check','text':text},
        {'op':'check','text':'theorem removed : twice 21 = 42 := rfl\n'},
        {'op':'check','text':'import Trial\nexample : twice 21 = 42 := rfl\n'}]
    rows = [json.loads(x) for x in run(g, '--session', 'A.lean',
        stdin=''.join(json.dumps(e)+'\n' for e in edits)).splitlines()]
    assert len(rows) == len(edits), rows
    assert [r.get('revision') for r in rows] == [1,2,1,3,None,1,2,None,4,5,6], rows
    assert [r.get('accepted') for r in rows] == [True,False,True,True,None,True,False,None,True,False,True], rows
    assert rows[1]['messages'] == rows[6]['messages']
    assert 'error' in rows[4] and 'error' in rows[7]
    Path('A.lean').write_text(bad)
    assert [m['data'] for m in rows[1]['messages']] == [
        json.loads(x)['data'] for x in run(lean, '--json', 'A.lean', ok=False).splitlines()]
    print('lake build, olean import, ilean, C, run, stdin, batch isolation, edits and branch replay passed')

    Path('A.lean').write_text(text)
    Path('E.lean').write_text('import Trial\nprivate def h := 12\ntheorem n : h = 12 := rfl\n')
    run(g, '--compile-batch', 'objects', 'A.lean', 'D.lean', 'E.lean')
    Path('Together.lean').write_text('import A\nimport D\nimport E\n#print axioms n\n')
    env['LEAN_PATH'] = os.pathsep.join(['objects', '.'])
    assert "'n' does not depend on any axioms" in run(lean, 'Together.lean')
    env['LEAN_PATH'] = '.'
    assert run(g, '--compile-batch', 'separate', 'A.lean', 'B.lean', ok=False) == run(lean, 'B.lean', ok=False)
    assert not Path('separate/B.olean').exists()
    print('compiled mixed imports, checked the combined objects with Lean and rejected declaration leakage')
