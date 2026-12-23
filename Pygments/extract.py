"""Takes the tables out of Pygments and Python that the Lean code beside this file works with.

    python3 Pygments/extract.py FOLDER

FOLDER has the package `pygments`, or is the wheel that TeX Live has in `texmf-dist/scripts/minted`.
"""

import ast
import importlib
import inspect
import os
import re
import sys
import textwrap
from encodings.aliases import aliases as encodings
from pathlib import Path
from re import _parser

if sys.flags.hash_randomization:
    # Two lexers join the words of a set, whose order would otherwise depend on the run and on cached bytecode.
    repeatable = {'PYTHONHASHSEED': '0', 'PYTHONPYCACHEPREFIX': os.devnull, 'PYTHONDONTWRITEBYTECODE': '1'}
    os.execve(sys.executable, [sys.executable, *sys.argv], os.environ | repeatable)

sys.path.insert(0, sys.argv[1])

from pygments import lexer, unistring
from pygments.lexers import _mapping, lilypond, pascal, perl, sql
from pygments.styles import STYLES, get_style_by_name
from pygments.token import STANDARD_TYPES, Keyword, Name, _TokenType
from pygments.util import Future

TABLES = Path(__file__).parent / 'Tables'
CHARACTERS = [chr(code) for code in range(0x110000) if not 0xD800 <= code < 0xE000]


def builtins(name):
    return importlib.import_module(f'pygments.lexers._{name}_builtins')


# Characters


def class_text(matches):
    """The characters that satisfy a condition, written as in the brackets of a regular expression."""
    ranges = []
    for c in filter(matches, CHARACTERS):
        if ranges and ord(ranges[-1][1]) + 1 == ord(c):
            ranges[-1][1] = c
        else:
            ranges.append([c, c])
    escape = lambda c: '\\' + c if c in '\\-' else c
    return ''.join(escape(first) + (last != first and '-' + escape(last) or '') for first, last in ranges)


def write_unicode():
    classes = {'digit': r'\d', 'space': r'\s', 'word': r'\w'}
    for name in unistring.cats + ['xid_start', 'xid_continue']:
        classes[name] = f'[{getattr(unistring, name)}]'
    lines = [f'{name} {class_text(re.compile(pattern).match)}\n' for name, pattern in classes.items() if name != 'Cs']
    (TABLES / 'unicode.txt').write_text(''.join(lines))


def write_casing():
    """Writes the groups of characters that are the same when case does not matter."""
    forms = lambda c: {c, c.lower(), c.upper(), c.title(), c.casefold()}
    cased = ''.join(sorted({form for c in CHARACTERS if len(forms(c)) > 1 for form in forms(c) if len(form) == 1}))
    groups, done = [], set()
    for c in cased:
        if c not in done:
            groups.append(re.findall(re.escape(c), cased, re.I))
            done.update(groups[-1])
    (TABLES / 'casing.txt').write_text(' '.join(''.join(group) for group in groups if len(group) > 1) + '\n')


def write_encodings():
    """Writes the characters from 128 on of each encoding that has a byte for every character, with its names in Python."""
    names = {module: {module} for module in encodings.values()}
    for alias, module in encodings.items():
        names[module].add(alias)
    lines = []
    for module in sorted(set(names) - {'cp932', 'shift_jis', 'utf_8'}):
        try:
            low, high = [bytes(codes).decode(module, 'replace') for codes in (range(128), range(128, 256))]
        except LookupError:
            continue
        if low == bytes(range(128)).decode() and len(high) == 128 and not module.startswith('iso2022'):
            lines.append(' '.join(sorted({re.sub(r'\W|_', '', name).lower() for name in names[module]})) + '\t' + high + '\n')
    (TABLES / 'encodings.txt').write_text(''.join(lines))


# Regular expressions


def tokens_of(pattern):
    """The characters of a pattern, together with the backslash before them, and whether they are in brackets."""
    in_brackets, start = False, 0
    for part in re.finditer(r'\\.|.', pattern, re.S):
        text = part.group()
        yield text, in_brackets
        if not in_brackets and text == '[':
            in_brackets, start = True, part.end() + (pattern[part.end():part.end() + 1] == '^')
        elif in_brackets and text == ']' and part.start() > start:
            in_brackets = False


def without_blanks(pattern):
    """A verbose pattern without what does not count in it."""
    result, in_comment = '', False
    for text, in_brackets in tokens_of(pattern):
        if in_comment:
            in_comment = text != '\n' and not text.endswith('\n')
        elif in_brackets or not (text.isspace() or text == '#'):
            result += text
        else:
            in_comment = text == '#'
    return result


def printable(pattern):
    names = {'\n': r'\n', '\t': r'\t'}
    escape = lambda c: names.get(c) or f'\\x{ord(c):02x}'
    return ''.join(escape(text[-1]) if text[-1] < ' ' else text for text, _ in tokens_of(pattern))


CLASSES = sorted(((getattr(unistring, name), name) for name in unistring.cats + ['xid_start', 'xid_continue']),
                 key=lambda item: -len(item[0]))


def regex_text(pattern, flags):
    """A pattern in one line, with the names of long classes. It is not verbose, whatever its flags say."""
    inline = re.match(r'\(\?([a-z]+)\)', pattern)
    short = pattern
    if flags & re.X or inline and 'x' in inline[1]:
        short = without_blanks(pattern)
        if inline:
            letters = inline[1].replace('x', '')
            short = (letters and f'(?{letters})') + short[inline.end():]
    short = printable(short)
    plain = flags & ~re.X
    assert repr(_parser.parse(pattern, flags)) == repr(_parser.parse(short, plain)), pattern
    for characters, name in CLASSES:
        if name == 'Cs':
            # There are no surrogates in UTF-8.
            short = short.replace(characters, '')
        elif len(characters) > 12:
            short = short.replace(characters, f'\\p{{{name}}}')
    return short


# Lexers


def closure(function):
    return dict(zip(function.__code__.co_freevars, [cell.cell_contents for cell in function.__closure__ or ()]))


def type_text(kind):
    return '.'.join(kind) or 'Token'


def value_text(value):
    return type_text(value) if isinstance(value, _TokenType) else str(value)


def state_text(state):
    return state.replace(' ', '_')


def call_text(name, arguments, states=()):
    options = [f'{key}={value_text(value)}' for key, value in arguments.items()]
    return ','.join([';'.join([name] + options)] + [state_text(state) for state in states])


def action_text(action):
    """A type of tokens, `(A B)` for groups, `>Lexer;option=value,state` for another lexer, or `!name;key=value` for a function."""
    if action is None:
        return '-'
    if isinstance(action, _TokenType):
        return type_text(action)
    name, values = action.__qualname__, closure(action)
    if name == 'bygroups.<locals>.callback':
        return '(' + ' '.join(map(action_text, values['args'])) + ')'
    if name == 'using.<locals>.callback':
        other = values.get('_other')
        if other:
            used.append(other)
        return '>' + call_text(other.__name__ if other else 'this', values['kwargs'], values['gt_kwargs'].get('stack', ()))
    function = [part for part in name.split('.') if part not in ('<locals>', 'callback')][-1]
    return FUNCTIONS.get(function) or '!' + call_text(function, values)


# What some functions do, written as an action.
FUNCTIONS = {'get_x_header_tokens': '(Comment.Special Comment.Multiline)', 'word_callback': '>this,word'}


def word_rules(function):
    """The rules of a function that tries one pattern after the other on a word."""
    for test in ast.walk(ast.parse(textwrap.dedent(inspect.getsource(function)))):
        if isinstance(test, ast.If):
            yield ast.literal_eval(test.test.args[0]), ast.unparse(test.body[0].value.value.elts[1])
            last = test.orelse
    yield '.+', ast.unparse(last[0].value.value.elts[1])


def new_state_text(state, combined):
    if isinstance(state, lexer.combined):
        name = '&'.join(map(state_text, state))
        combined[name] = state
        return name
    return ' '.join(map(state_text, [state] if isinstance(state, str) else state))


def rule_text(rule, flags, combined):
    if isinstance(rule, lexer.include):
        return 'include ' + state_text(rule)
    if isinstance(rule, lexer.default):
        return '\t-\t' + new_state_text(rule.state, combined)
    regex, action, *states = rule
    if isinstance(regex, Future):
        regex = regex.get()
    # Pygments itself only looks at the first three parts of a rule.
    return '\t'.join([regex_text(regex, flags), action_text(action)] + [new_state_text(state, combined) for state in states[:1]])


def rules_text(cls, states):
    """The rules of all states. A state that is made of others only includes them."""
    letters = ''.join(letter for letter, flag in [('i', re.I), ('m', re.M), ('s', re.S)] if cls.flags & flag)
    if cls.__name__ in LOWER_CASE:
        letters += 'w'
    lines, combined = [' '.join(['rules', letters]).strip()], {}
    for state, rules in states.items():
        lines.append('state ' + state_text(state))
        lines += [rule_text(rule, cls.flags, combined) for rule in rules if rule is not lexer.inherit]
    for name, parts in combined.items():
        lines += ['state ' + name] + ['include ' + state_text(part) for part in parts]
    if hasattr(cls, 'word_callback'):
        # These patterns do not have the flags of the others.
        lines += ['state word'] + [f'(?-i:{regex_text(pattern, 0)})\t{kind}' for pattern, kind in word_rules(cls.word_callback)]
    return lines


# Words that get another type once a lexer is done: the types that they have before, where nothing means any, the new one, the
# words, where none means all, and the option that turns this off.
CHANGES = {
    'ArduinoLexer': lambda cls: [
        ('', 'Name.Builtin', cls.structure), ('', 'Operator', cls.operators), ('', 'Keyword.Reserved', cls.variables),
        ('', 'Name', cls.suppress_highlight), ('', 'Name.Function', cls.functions)],
    'AspectJLexer': lambda cls: [
        ('Name', 'Keyword', cls.aj_keywords), ('Name.Decorator', 'Keyword', cls.aj_inter_type_annotation)],
    'AsymptoteLexer': lambda cls: [
        ('Name', 'Name.Function', builtins('asy').ASYFUNCNAME), ('Name', 'Name.Variable', builtins('asy').ASYVARNAME)],
    'CFamilyLexer': lambda cls: [
        ('Name', 'Keyword.Type', cls.stdlib_types, 'stdlibhighlighting'),
        ('Name', 'Keyword.Type', cls.c99_types, 'c99highlighting'),
        ('Name', 'Keyword.Type', cls.c11_atomic_types, 'c11highlighting'),
        ('Name', 'Keyword.Type', cls.linux_types, 'platformhighlighting')],
    'CommonLispLexer': lambda cls: [
        ('Name.Variable', 'Name.Builtin', builtins('cl').BUILTIN_FUNCTIONS),
        ('Name.Variable', 'Keyword', builtins('cl').SPECIAL_FORMS), ('Name.Variable', 'Name.Builtin', builtins('cl').MACROS),
        ('Name.Variable', 'Keyword', builtins('cl').LAMBDA_LIST_KEYWORDS),
        ('Name.Variable', 'Keyword', builtins('cl').DECLARATIONS), ('Name.Variable', 'Keyword.Type', builtins('cl').BUILTIN_TYPES),
        ('Name.Variable', 'Name.Class', builtins('cl').BUILTIN_CLASSES)],
    'CryptolLexer': lambda cls: [('Name', 'Name.Builtin', cls.EXTRA_KEYWORDS)],
    'CudaLexer': lambda cls: [
        ('Name', 'Keyword.Type', cls.variable_qualifiers), ('Name', 'Keyword.Type', cls.vector_types),
        ('Name', 'Name.Builtin', cls.variables), ('Name', 'Keyword.Pseudo', cls.execution_confs),
        ('Name', 'Keyword.Reserved', cls.function_qualifiers), ('Name', 'Name.Function', cls.functions)],
    'DylanLexer': lambda cls: [
        ('Name', 'Name.Builtin', cls.builtins), ('Name', 'Keyword', cls.keywords), ('Name', 'Name.Builtin', cls.functions),
        ('Name', 'Operator', cls.operators)],
    'ElixirLexer': lambda cls: [
        ('Name', 'Keyword', cls.KEYWORD), ('Name', 'Operator.Word', cls.KEYWORD_OPERATOR), ('Name', 'Keyword', cls.BUILTIN),
        ('Name', 'Keyword.Declaration', cls.BUILTIN_DECLARATION), ('Name', 'Keyword.Namespace', cls.BUILTIN_NAMESPACE),
        ('Name', 'Name.Constant', cls.CONSTANT), ('Name', 'Name.Builtin.Pseudo', cls.PSEUDO_VAR)],
    'EmacsLispLexer': lambda cls: [
        ('Name.Variable', 'Name.Function', cls.builtin_function), ('Name.Variable', 'Keyword', cls.special_forms),
        ('Name.Variable', 'Name.Exception', cls.error_keywords),
        ('Name.Variable', 'Name.Builtin', cls.builtin_function_highlighted), ('Name.Variable', 'Name.Builtin', cls.macros),
        ('Name.Variable', 'Keyword.Pseudo', cls.lambda_list_keywords)],
    'FreeFemLexer': lambda cls: [
        ('', 'Operator', cls.operators), ('', 'Keyword.Type', cls.types), ('', 'Name.Class', cls.fespaces),
        ('', 'Comment.Preproc', cls.preprocessor), ('', 'Keyword.Reserved', cls.keywords), ('', 'Name.Function', cls.functions),
        ('', 'Keyword.Pseudo', cls.parameters), ('', 'Name', cls.suppress_highlight)],
    'GeneratedObjectiveCVariant': lambda cls: [('Name Name.Class', 'Name.Builtin.Pseudo', cocoa())],
    'JsonLdLexer': lambda cls: [('Name.Tag', 'Name.Decorator', cls.json_ld_keywords)],
    'LassoLexer': lambda cls: [
        ('Name.Other', 'Name.Builtin', names_in(builtins('lasso').BUILTINS), 'builtinshighlighting'),
        ('Name.Other.Member', 'Name.Builtin',
         {name + end for name in names_in(builtins('lasso').MEMBERS) for end in ('', '=')}, 'builtinshighlighting')],
    'LilyPondLexer': lambda cls: [('Name.Function Name.Variable', 'Name.Builtin.SchemeFunction', lilypond.scheme_functions)],
    'NumPyLexer': lambda cls: [('Name', 'Keyword.Pseudo', cls.EXTRA_KEYWORDS)],
    'PhpLexer': lambda cls: [
        ('Name.Other', 'Name.Builtin', names_in(builtins('php').MODULES, but='unknown'), 'funcnamehighlighting')],
    'SchemeLexer': lambda cls: [
        ('Name.Function Name.Variable', 'Keyword', builtins('scheme').scheme_keywords),
        ('Name.Function Name.Variable', 'Name.Builtin', builtins('scheme').scheme_builtins)],
    'SlurmBashLexer': lambda cls: [('Text', 'Name.Builtin', cls.EXTRA_KEYWORDS)],
    'SourcePawnLexer': lambda cls: [
        ('Name', 'Keyword.Type', cls.SM_TYPES, 'sourcemod'),
        ('Name', 'Name.Builtin', builtins('sourcemod').FUNCTIONS, 'sourcemod')],
    'SwiftLexer': lambda cls: [('Name Name.Class', 'Name.Builtin.Pseudo', cocoa())],
    'VimLexer': lambda cls: [
        ('Name.Other', 'Keyword', short_forms(cls, builtins('vim').command)),
        ('Name.Other', 'Name.Builtin', short_forms(cls, builtins('vim').option) | short_forms(cls, builtins('vim').auto)),
        ('Name.Other', 'Text', ())],
    'XsltLexer': lambda cls: [
        ('Name.Tag', 'Keyword', {text for name in cls.EXTRA_KEYWORDS for text in (f'<xsl:{name}', f'</xsl:{name}>')})],
}
# The lexers for which these words are in lower case, whatever case they have in the code.
LOWER_CASE = {'DylanLexer', 'LassoLexer'}


def cocoa():
    names = builtins('cocoa')
    return names.COCOA_INTERFACES | names.COCOA_PROTOCOLS | names.COCOA_PRIMITIVES


def names_in(modules, but=None):
    return {name for module, names in modules.items() if module != but for name in names}


def short_forms(cls, names):
    """All that Vim takes for one of its names. They can be cut short, down to a certain length."""
    forms = {name[:length] for short, name in names for length in range(len(short), len(name) + 1)}
    return {form for form in forms if cls().is_in(form, names)}


def words_text(words):
    words = set(words)
    assert not any(re.search(r'[\n\t]', word) or not word for word in words), words
    return '\t'.join(sorted(words))


def changes_text(cls):
    changes = [change for base in reversed(cls.__mro__) for change in CHANGES.get(base.__name__, lambda cls: [])(cls)]
    # What does not depend on the type has the last word in Pygments, so it comes first here.
    for types, new_type, words, *option in sorted(changes, key=lambda change: change[0] != ''):
        yield ' '.join(['change', new_type] + option + ['from'] + types.split())
        yield words_text(words)


# The rules of lexers that have none in Pygments, but do the same.
JSON_TEXT = r'"(?:[^"\\]|\\(?:[^u]|u(?:[0-9a-fA-F]{4}|[0-9a-fA-F]{0,3}[^0-9a-fA-F])))*+"'
JSON_COMMENT = r'//[^\n]*+|/\*.*?\*/'
JSON = [
    # In front of a colon, a text is a key.
    rf'{JSON_TEXT}(?=(?:[ \n\r\t]++|{JSON_COMMENT}|{JSON_TEXT})*+:)' + '\tName.Tag',
    JSON_TEXT + '\tLiteral.String.Double',
    r'[ \n\r\t]+' + '\tText.Whitespace',
    r'[fnt][aeflnrstu]*' + '\tKeyword.Constant',
    r'[-0-9]+(?![-0-9.eE+])' + '\tLiteral.Number.Integer',
    r'[-0-9][-0-9.eE+]*' + '\tLiteral.Number.Float',
    r'[]{}[,:][]{}[,]*' + '\tPunctuation',
    r'//[^\n]*' + '\tComment.Single',
    r'/\*.*?\*/' + '\tComment.Multiline',
    r'(?:"|/\*).*' + '\tError']
ERB_TAG = r'<%%|%%>|<%[=#-]?|-?%>|^%[^%].*?$'
PASCAL_NUMBERS = [
    r'\d+(?![eE]|\.[^.])' + '\tLiteral.Number.Integer',
    r'\d+(\.\d+([eE][+-]?\d+)?|[eE][+-]?\d+)' + '\tLiteral.Number.Float']
PASCAL_COMMENTS = [r'\{.*?\}|\(\*.*?\*\)' + '\tComment.Multiline', r'//.*?$' + '\tComment.Single']
RULES = {
    'DelphiLexer': [
        'rules ims',
        'state root',
        r'\s+' + '\tText.Whitespace',
        *PASCAL_COMMENTS,
        ';\t!semicolon',
        r'[-+*/=<>:,.@^]' + '\tOperator',
        r'[()[\]]+' + '\t!bracket',
        '[a-z_][a-z_0-9]*\t!name',
        "'\tLiteral.String\tstring",
        r'#(\d+|\$[0-9a-f]+)' + '\tLiteral.String.Char',
        r'\$[0-9a-f]+' + '\tLiteral.Number.Hex',
        *PASCAL_NUMBERS,
        'state string',
        "''\tLiteral.String.Escape",
        "'\tLiteral.String\t#pop",
        "[^']+\tLiteral.String",
        'state asm',
        r'\s+' + '\tText.Whitespace',
        'end\tKeyword\t#pop',
        *PASCAL_COMMENTS,
        "'\tLiteral.String\tstring",
        '@@[a-z_][a-z_0-9]*\tName.Label',
        '[a-z_][a-z_0-9]*\t!asm',
        r'[-+*/=<>:;,.@^]+' + '\tOperator',
        r'[()[\]]+' + '\tPunctuation',
        r'\$[0-9a-f]+' + '\tLiteral.Number.Hex',
        *PASCAL_NUMBERS,
        '.\tError\t#pop'],
    'PortugolLexer': [
        'rules ims',
        'state root',
        r'\s+' + '\tText.Whitespace',
        r'//.*?$' + '\tComment.Single',
        r'<-|>=|<=|[-%<>+*=/.:,]' + '\tOperator',
        r'[()[\]]+' + '\t!bracket',
        '[a-z_][a-z_0-9]*\t!name',
        '"\tLiteral.String\tstring',
        *PASCAL_NUMBERS,
        'state string',
        "''\tLiteral.String.Escape",
        '"\tLiteral.String\t#pop',
        '[^"]+\tLiteral.String'],
    'TextLexer': ['rules s', 'state root', '.+\tText'],
    'OutputLexer': ['rules s', 'state root', '.+\tGeneric.Output'],
    'GosuTemplateLexer': ['rules s', 'state root', '.+\t>GosuLexer,templateText'],
    'JsonLexer': ['rules s', 'state root', *JSON],
    'JsonLdLexer': ['rules s', 'state root', *JSON],
    'ErbLexer': [
        'rules m',
        'state root',
        r'<%%|%%>' + '\tOther',
        rf'(<%#)((?:(?!{ERB_TAG})[\s\S])*)' + '\t(Comment.Preproc Comment)\tend',
        rf'(<%[=-]?)((?:(?!{ERB_TAG})[\s\S])*)' + '\t(Comment.Preproc >RubyLexer)\tend',
        r'-?%>' + '\tError',
        r'(^%)([^%].*?$)' + '\t(Comment.Preproc >RubyLexer)',
        rf'(?:(?!{ERB_TAG})[\s\S])+' + '\tOther',
        'state end',
        r'-?%>' + '\tComment.Preproc\t#pop',
        ERB_TAG + '\tOther\t#pop'],
}
# The words that functions in Lean look up, by the names of their lists.
WORDS = {
    'AspectJLexer': lambda cls: {'labels': cls.aj_inter_type},
    'CsoundOrchestraLexer': lambda cls: {
        'opcodes': builtins('csound').OPCODES | builtins('csound').DEPRECATED_OPCODES | builtins('csound').REMOVED_OPCODES},
    'Dasm16Lexer': lambda cls: {'registers': cls.REGISTERS},
    'DelphiLexer': lambda cls: {
        'keywords': {*cls.TURBO_PASCAL_KEYWORDS, *cls.DELPHI_KEYWORDS, *cls.FREE_PASCAL_KEYWORDS}, 'blocks': cls.BLOCK_KEYWORDS,
        'modifiers': cls.FUNCTION_MODIFIERS, 'types': cls.BUILTIN_TYPES, 'directives': cls.DIRECTIVES,
        'builtins': {word for words in cls.BUILTIN_UNITS.values() for word in words},
        'registers': cls.ASM_REGISTERS, 'instructions': cls.ASM_INSTRUCTIONS},
    'LuaLexer': lambda cls: {'functions': names_in(builtins('lua').MODULES)},
    'LuauLexer': lambda cls: {'builtins': builtins('luau').LUAU_BUILTINS},
    'Perl6Lexer': lambda cls: {'brackets': {first + last for first, last in perl.Perl6Lexer.PERL6_BRACKETS.items()}},
    'PortugolLexer': lambda cls: {
        'keywords': pascal.DelphiLexer.PORTUGOL_KEYWORDS, 'types': pascal.DelphiLexer.PORTUGOL_BUILTIN_TYPES},
    'SMLLexer': lambda cls: {'words': cls.alphanumid_reserved, 'symbols': cls.symbolicid_reserved},
    'ShenLexer': lambda cls: {
        'declarations': cls.DECLARATIONS, 'keywords': [word for word, kind in cls.MAPPINGS.items() if kind is Keyword],
        'builtins': [word for word, kind in cls.MAPPINGS.items() if kind is Name.Builtin], 'anywhere': cls.BUILTINS_ANYWHERE},
}


def word_lists(cls):
    for name, words in WORDS.get(cls.__name__, lambda cls: {})(cls).items():
        yield 'words ' + name
        yield words_text(words)


def dialects_text(cls):
    """What each dialect of Modula-2 makes of names, and which signs it does not have."""
    for dialect in cls.dialects:
        lexer = cls(dialect=dialect)
        names = [(lexer.reserved_words, 'Keyword.Reserved'), (lexer.builtins, 'Name.Builtin'),
                 (lexer.pseudo_builtins | lexer.adts, 'Name.Builtin.Pseudo'), (lexer.modules, 'Name.Namespace'),
                 (lexer.types, 'Name.Class'), (lexer.procedures, 'Name.Function'), (lexer.variables, 'Name.Variable'),
                 (lexer.constants, 'Name.Constant')]
        lines = ['rules'] + [line for words, kind in names if words for line in (f'change {kind} from Name', words_text(words))]
        if lexer.lexemes_to_reject:
            lines += ['words rejected', words_text(lexer.lexemes_to_reject)]
        yield f'{cls.__name__}/{dialect}', lines


VARIANTS = {'CSharpLexer': ('unicodelevel', 'basic'), 'NemerleLexer': ('unicodelevel', 'basic'),
            'Inform7Lexer': ('i6t', '+i6t-not-inline'), 'Inform6TemplateLexer': ('i6t', '+i6t-not-inline')}


def sections(cls):
    """The names and lines of what there is for a lexer."""
    name = cls.__name__
    if issubclass(cls, lexer.RegexLexer):
        if name in VARIANTS:
            yield name, [' '.join(('variants',) + VARIANTS[name])]
            for variant, states in cls.tokens.items():
                yield f'{name}/{variant}', rules_text(cls, states)
        else:
            yield name, rules_text(cls, cls.get_tokendefs()) + list(changes_text(cls)) + list(word_lists(cls))
        if name == 'Modula2Lexer':
            yield from dialects_text(cls)
    elif issubclass(cls, lexer.DelegatingLexer):
        delegate = cls()
        inner = [delegate.root_lexer, delegate.language_lexer]
        used.extend(map(type, inner))
        yield name, [' '.join(['delegate'] + [call_text(type(part).__name__, part.options) for part in inner]
                              + [type_text(delegate.needle)])]
    else:
        # What has no table is written in Lean.
        yield name, RULES.get(name, []) + list(changes_text(cls)) + list(word_lists(cls))


# Only code in Lean uses the first one.
used = [sql.PsqlRegexLexer]


def write_lexers():
    """Writes one text with the tables of all lexers. An index has for each its place in bytes, its names, and after a colon
    its MIME types."""
    aliases = {}
    for name, (module, _, names, _, types) in _mapping.LEXERS.items():
        cls = getattr(importlib.import_module(module), name)
        aliases[cls] = names + ((':',) + types if types else ())
        used.append(cls)
    index, tables, done = [], b'', set()
    while used:
        cls = used.pop(0)
        if cls in done:
            continue
        done.add(cls)
        for name, lines in sections(cls):
            table = '\n'.join(lines).encode()
            if not table and not aliases.get(cls):
                continue
            index.append(' '.join([name, str(len(tables)), str(len(table)), *(aliases.get(cls, ()) if name == cls.__name__ else ())]))
            tables += table + b'\n\n'
    (TABLES / 'lexers.txt').write_bytes(tables)
    (TABLES / 'index.txt').write_text('\n'.join(index) + '\n')


# Styles


def write_types():
    """Writes the short names of types, for the commands in LaTeX."""
    (TABLES / 'types.txt').write_text(''.join(f'{type_text(kind)} {short}\n' for kind, short in STANDARD_TYPES.items()))


def short_name(kind):
    rest = ''
    while kind not in STANDARD_TYPES:
        kind, rest = kind.parent, kind[-1] + rest
    return STANDARD_TYPES[kind] + rest


def look_text(look):
    words = [name for name in ('bold', 'italic', 'underline', 'roman', 'sans', 'mono') if look[name]]
    colors = [('', 'color'), ('border:', 'border'), ('bg:', 'bgcolor')]
    return ' '.join(words + [prefix + look[name] for prefix, name in colors if look[name]])


def write_styles():
    """Writes what each style does with the types for which it does anything."""
    lines = []
    for _, name, _ in STYLES.values():
        looks = {}
        for kind, look in get_style_by_name(name):
            if look_text(look):
                looks[short_name(kind)] = look_text(look)
        lines += ['style ' + name] + [f'{short} {look}' for short, look in looks.items()]
    (TABLES / 'styles.txt').write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    TABLES.mkdir(exist_ok=True)
    write_unicode()
    write_casing()
    write_encodings()
    write_lexers()
    write_types()
    write_styles()
