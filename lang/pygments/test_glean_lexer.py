"""Unit tests for the glean Pygments lexer."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from glean_lexer import GleanLexer
from pygments.token import Keyword, Name, Operator


def test_samples():
    lexer = GleanLexer()
    samples = sorted((HERE.parent / 'linguist/samples/glean').glob('*.glean'))
    assert len(samples) >= 3, 'expected at least 3 sample files'
    for sample in samples:
        tokens = list(lexer.get_tokens(sample.read_text()))
        values = {val for _, val in tokens}
        types = {ttype for ttype, _ in tokens}
        assert 'world' in values and 'law' in values, f'{sample.name} missing world/law'
        assert Keyword.Declaration in types, f'{sample.name} missing declaration keyword token'
        assert Operator in types, f'{sample.name} missing operator token'
        assert any(t in (Name.Builtin, Keyword.Type) for t in types), f'{sample.name} missing type/builtin'
    print(f'pygments lexer verified on {len(samples)} samples')


if __name__ == '__main__':
    test_samples()
