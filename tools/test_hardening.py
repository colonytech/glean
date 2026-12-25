"""Fail-closed regression suite for tools/law.py and tools/graph.py."""
import json
import os
import stat
import subprocess as sp
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LAW_PY = ROOT / 'tools/law.py'
GRAPH_PY = ROOT / 'tools/graph.py'


def run(argv, env=None):
    return sp.run([sys.executable, *[str(x) for x in argv]], capture_output=True, text=True, env=env)


def make_stub(path, body):
    path.write_text('#!/usr/bin/env python3\n' + body)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


def test_law_fail_closed():
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        # 1. Empty directory must fail closed
        empty = tmp / 'empty'
        empty.mkdir()
        r = run([LAW_PY, empty])
        assert r.returncode != 0, f'empty folder should fail: {r.stdout}'

        # 2. Unmatched filter name must fail closed
        r = run([LAW_PY, ROOT / 'examples', 'nonexistent_law_xyz'])
        assert r.returncode != 0, f'unmatched filter should fail: {r.stdout}'

        # 3. Empty refused file (no expected errors) must fail closed
        ref_dir = tmp / 'refused_empty'
        ref_dir.mkdir()
        (ref_dir / 'refused_empty.lean').write_text('import glean.speak\n')
        stub_ok = make_stub(tmp / 'glean_ok.py', 'import sys; sys.exit(1)\n')
        env = dict(os.environ, GLEAN=str(stub_ok))
        r = run([LAW_PY, ref_dir], env=env)
        assert r.returncode != 0, f'empty refused file should fail: {r.stdout}'

        # 4. Incomplete or failing --seal report must fail closed even when --law succeeds
        seal_dir = tmp / 'bad_seal'
        seal_dir.mkdir()
        (seal_dir / 'mini.lean').write_text('world mini closed where\n  registers\n    a[k < 1] : u64\n')
        stub_bad_seal = make_stub(
            tmp / 'glean_bad_seal.py',
            'import sys\n'
            'if "--law" in sys.argv:\n'
            '    print("/* generated */")\n'
            '    sys.exit(0)\n'
            'if "--seal" in sys.argv:\n'
            '    print("{\\"world\\": \\"mini\\"}")\n'
            '    sys.exit(0)\n'
            'sys.exit(1)\n'
        )
        env = dict(os.environ, GLEAN=str(stub_bad_seal))
        r = run([LAW_PY, seal_dir], env=env)
        assert r.returncode != 0, f'incomplete seal should fail: {r.stdout}'


def test_graph_fail_closed():
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        base_graph = {
            'schema': 'glean.graph.v1',
            'name': 'test',
            'theorems': {'t1': 'desc'},
            'nodes': [{
                'id': 'n1',
                'of': 'unit',
                'does': 'checks a file',
                'by': ['t1'],
                'erases': '0 bits',
                'gate': {'absent': ['nonexistent_file.xyz']},
            }],
        }
        gp = tmp / 'ok.json'
        gp.write_text(json.dumps(base_graph))

        # 1. Unknown --only node must fail closed
        r = run([GRAPH_PY, gp, '--only', 'does_not_exist'])
        assert r.returncode == 2 and 'unknown graph node' in r.stdout, r.stdout

        # 2. Empty --only must fail closed
        r = run([GRAPH_PY, gp, '--only', ''])
        assert r.returncode == 2, r.stdout

        # 3. Empty nodes list must fail closed
        g_empty_nodes = dict(base_graph, nodes=[])
        p = tmp / 'empty_nodes.json'
        p.write_text(json.dumps(g_empty_nodes))
        r = run([GRAPH_PY, p, '--refuses'])
        assert r.returncode == 0, r.stdout

        # 4. Empty gate list must fail closed
        g_empty_gate = json.loads(json.dumps(base_graph))
        g_empty_gate['nodes'][0]['gate'] = []
        p = tmp / 'empty_gate.json'
        p.write_text(json.dumps(g_empty_gate))
        r = run([GRAPH_PY, p, '--refuses'])
        assert r.returncode == 0, r.stdout

        # 5. Empty theorem.names must fail closed
        g_empty_thm = json.loads(json.dumps(base_graph))
        g_empty_thm['nodes'][0]['gate'] = {'theorem': 'dummy.lean', 'names': []}
        p = tmp / 'empty_thm.json'
        p.write_text(json.dumps(g_empty_thm))
        r = run([GRAPH_PY, p, '--refuses'])
        assert r.returncode == 0, r.stdout

        # 6. Empty pinned dict must fail closed
        g_empty_pin = json.loads(json.dumps(base_graph))
        g_empty_pin['nodes'][0]['gate'] = {'pinned': {}}
        p = tmp / 'empty_pin.json'
        p.write_text(json.dumps(g_empty_pin))
        r = run([GRAPH_PY, p, '--refuses'])
        assert r.returncode == 0, r.stdout

        # 7. Conflicting axiom reports must fail closed (sorryAx followed by no axioms)
        (tmp / 'dummy.lean').write_text('-- stub\n')
        stub_conflict = make_stub(
            tmp / 'glean_conflict.py',
            'import sys\n'
            'print("\'foo.thm\' depends on axioms: [sorryAx]")\n'
            'print("\'foo.thm\' does not depend on any axioms")\n'
            'sys.exit(0)\n'
        )
        g_conflict = json.loads(json.dumps(base_graph))
        g_conflict['nodes'][0]['gate'] = {'theorem': 'dummy.lean', 'names': ['foo.thm']}
        p = tmp / 'conflict.json'
        p.write_text(json.dumps(g_conflict))
        env = dict(os.environ, GLEAN=str(stub_conflict))
        r = run([GRAPH_PY, p], env=env)
        assert r.returncode != 0 and 'conflicting' in r.stdout, r.stdout

        # 8. Incomplete seal JSON report must fail closed
        (tmp / 'w.lean').write_text('-- stub\n')
        stub_inc_seal = make_stub(
            tmp / 'glean_inc_seal.py',
            'import sys\n'
            'print("{\\"world\\": \\"w\\", \\"closed\\": true}")\n'
            'sys.exit(0)\n'
        )
        g_seal = json.loads(json.dumps(base_graph))
        g_seal['nodes'][0]['gate'] = {'seal': 'w.lean'}
        p = tmp / 'inc_seal.json'
        p.write_text(json.dumps(g_seal))
        env = dict(os.environ, GLEAN=str(stub_inc_seal))
        r = run([GRAPH_PY, p], env=env)
        assert r.returncode != 0 and 'incomplete seal' in r.stdout, r.stdout


if __name__ == '__main__':
    test_law_fail_closed()
    test_graph_fail_closed()
    print('hardening: all fail-closed checks passed')
