"""Validate glean language registration assets (TextMate, Linguist, Tree-sitter, Pygments)."""
import json
import re
import subprocess as sp
import sys
from pathlib import Path

LANG = Path(__file__).resolve().parent
ROOT = LANG.parent


def check_textmate():
    tm = json.loads((LANG / 'glean.tmlanguage.json').read_text())
    assert tm['name'] == 'glean'
    assert tm['scopeName'] == 'source.glean'
    assert 'glean' in tm['fileTypes']

    def walk(node):
        if isinstance(node, dict):
            for k in ('match', 'begin', 'end'):
                if k in node:
                    re.compile(node[k])
            for v in node.values():
                walk(v)
        elif isinstance(node, list):
            for v in node:
                walk(v)

    walk(tm)
    print('textmate grammar: valid json and all regex patterns compile')


def check_linguist():
    yml = (LANG / 'linguist/languages.yml').read_text()
    assert yml.startswith('glean:\n')
    assert 'type: programming' in yml
    assert 'tm_scope: source.glean' in yml
    assert '".glean"' in yml
    samples = sorted((LANG / 'linguist/samples/glean').glob('*.glean'))
    assert len(samples) >= 3
    for s in samples:
        txt = s.read_text()
        assert 'import glean.speak' in txt
        assert re.search(r'^world\s+\w+\s+(?:closed|nested)\s+where\b', txt, re.M)
        assert re.search(r'^law\s+\w+', txt, re.M)
    print(f'linguist stanza and {len(samples)} closed-world samples: valid')


def check_tree_sitter():
    pkg = json.loads((LANG / 'tree-sitter-glean/package.json').read_text())
    assert pkg['name'] == 'tree-sitter-glean'
    grammar_js = LANG / 'tree-sitter-glean/grammar.js'
    # Validate grammar.js evaluates cleanly under Node with a minimal grammar() shim
    shim = (
        'global.grammar = (spec) => spec;'
        'global.seq = (...a) => a; global.choice = (...a) => a;'
        'global.repeat = (a) => a; global.repeat1 = (a) => a;'
        'global.optional = (a) => a; global.field = (n, r) => [n, r];'
        'global.token = (a) => a;'
        'global.prec = Object.assign((p, r) => [p, r], { left: (p, r) => [p, r], right: (p, r) => [p, r] });'
        f'const g = require({json.dumps(str(grammar_js))});'
        'if (g.name !== "glean" || !g.rules || !g.rules.world_decl || !g.rules.law_decl) process.exit(2);'
        'console.log("rules:", Object.keys(g.rules).length);'
    )
    r = sp.run(['node', '-e', shim], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    assert (LANG / 'tree-sitter-glean/queries/highlights.scm').is_file()
    assert (LANG / 'tree-sitter-glean/test/corpus/basic.txt').is_file()
    print(f'tree-sitter grammar: valid ({r.stdout.strip()})')


def check_pygments():
    test_script = LANG / 'pygments/test_glean_lexer.py'
    # Check syntax even if pygments is not installed in the system python
    r_syn = sp.run([sys.executable, '-m', 'py_compile', str(LANG / 'pygments/glean_lexer.py'), str(test_script)],
                   capture_output=True, text=True)
    assert r_syn.returncode == 0, r_syn.stderr
    r = sp.run([sys.executable, str(test_script)], capture_output=True, text=True)
    if r.returncode == 0:
        print(r.stdout.strip())
    elif 'No module named' in r.stderr and 'pygments' in r.stderr:
        print('pygments lexer: syntax verified (pygments package not installed in current python)')
    else:
        raise AssertionError(r.stdout + r.stderr)


if __name__ == '__main__':
    check_textmate()
    check_linguist()
    check_tree_sitter()
    check_pygments()
    print('lang: all registration assets passed')
