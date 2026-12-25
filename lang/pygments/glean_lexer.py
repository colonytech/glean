"""Pygments lexer for the glean 0.9.0 reversible law language."""
from pygments.lexer import RegexLexer, words
from pygments.token import Comment, Keyword, Name, Number, Operator, Punctuation, String, Text

__all__ = ['GleanLexer']


class GleanLexer(RegexLexer):
    name = 'glean'
    url = 'https://git.colony.technology/glean'
    aliases = ['glean']
    filenames = ['*.glean']
    mimetypes = ['text/x-glean']
    version_added = '2.19'

    tokens = {
        'root': [
            (r'\s+', Text.Whitespace),
            (r'--[^\n]*', Comment.Single),
            (r'/-[-!]', Comment.Multiline, 'comment'),
            (r'/-', Comment.Multiline, 'comment'),
            (r'"([^"\\]|\\.)*"', String.Double),
            (words((
                'world', 'closed', 'nested', 'where', 'registers', 'fns', 'tables',
                'looks', 'law', 'part', 'of', 'is', 'all', 'makes', 'lent', 'struck',
                'at', 'from', 'as', 'import', 'open', 'def', 'theorem', 'example',
                'namespace', 'end',
            ), suffix=r'\b'), Keyword.Declaration),
            (words((
                'each', 'when', 'let', 'once', 'with', 'rungs', 'borrow',
                'do', 'undo', 'turn', 'trade', 'by',
            ), suffix=r'\b'), Keyword.Reserved),
            (words(('i8', 'i16', 'i32', 'i64', 'u8', 'u16', 'u32', 'u64', 'IO', 'Unit'), suffix=r'\b'), Keyword.Type),
            (words((
                'mulq', 'divq', 'sqrtq', 'log2q', 'hypq', 'rootq',
                'addf', 'subf', 'mulf', 'divf', 'remf', 'cmpf', 'fmaf',
                'addd', 'subd', 'muld', 'divd', 'remd', 'cmpd', 'fmad', 'sqrtd',
                'ftod', 'dtof', 'itof', 'ltof', 'itod', 'ltod', 'ftoi', 'ftol', 'dtoi', 'dtol',
                'addl', 'subl', 'mull', 'shll', 'shrl', 'speak',
            ), suffix=r'\b'), Name.Builtin),
            (r'\b0[xX][0-9a-fA-F]+\b', Number.Hex),
            (r'\b0[bB][01]+\b', Number.Bin),
            (r'\b[0-9]+\b', Number.Integer),
            (r'<->|\+=|-=|\^=|\.\.<|:=|<<|>>|<=|>=|==|!=|&&|\|\|', Operator),
            (r'[+\-*/%&^|!~<>?:=]', Operator),
            (r'[\[\]{}(),.]', Punctuation),
            (r'[A-Za-z_][A-Za-z0-9_]*', Name),
        ],
        'comment': [
            (r'/-', Comment.Multiline, '#push'),
            (r'-/', Comment.Multiline, '#pop'),
            (r'[^/-]+', Comment.Multiline),
            (r'[/-]', Comment.Multiline),
        ],
    }
