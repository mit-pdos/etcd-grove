"""A Lean file's header (`module`, `prelude`, the imports), parsed as Lean parses it.

A transliteration of the two parsers of Lean 4.37.0: the compiler's (`Lean.Parser.parseHeader`,
`Lean/Parser/Module.lean`, over `whitespace` of `Lean/Parser/Basic.lean`) and Lake's
(`Lean.parseImports'`, `Lean/Elab/ParseImportsFast.lean`). Whitespace and comments (nested) may stand
between any two words, and newlines mean nothing. It fails closed: whatever either parser rejects, or the
two read differently, is a `HeaderError`, never a header with fewer imports. Stricter than Lean on purpose:

* a header word glued to another one (`importall X`: Lake reads `import all X`, the compiler does not);
* text on the line of the last import (`import A B`: `B` is no import, and no command either);
* a name component that is empty or has a `.`, `/` or `\\` in it (`Proof.«net/ListenerServe»` names the
  file of `Proof.net.ListenerServe`, and is another module).

`etc/import-all-check.py` uses it, and its self-test has the cases; to compare it with Lean's own parsers
on every file, `etc/LeanHeaderCompare.lean`.
"""
import re


class HeaderError(Exception):
    pass


class Import:
    __slots__ = ("name", "all", "public", "meta")

    def __init__(self, name, all_, public, meta):
        self.name, self.all, self.public, self.meta = name, all_, public, meta


class Header:
    __slots__ = ("module", "prelude", "imports", "end")

    def __init__(self):
        self.module = self.prelude = False
        self.imports = []
        self.end = 0


# `isLetterLike`, `isSubScriptAlnum`, `isIdFirst`, `isIdRest` (`Init/Meta/Defs.lean`)
_LETTER = ("\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe"
           "\u2100-\u214f\U0001d49c-\U0001d59f\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff\u0100-\u017f")
_FIRST = "A-Za-z_" + _LETTER
_REST = _FIRST + "0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
_BLANK = re.compile(r"[ \n]*(?:--[^\n]*(?:\n|\Z)[ \n]*)*")
_PART = re.compile(f"«([^»]*)»|([{_FIRST}][{_REST}]*)")
_WORD = re.compile(f"[{_FIRST}][{_REST}]*")
_CONT = re.compile(f"\\.(?=[«{_FIRST}])")
_GLUED = re.compile(f"[{_REST}«]|\\.[«{_FIRST}]")
_BADPART = re.compile(r"[./\\\0]")


def _comment(t, i):
    """The end of the block comment whose text starts at `i` (Lean's `finishCommentBlock`)."""
    depth = 1
    while depth:
        a, b = t.find("-/", i), t.find("/-", i)
        if a < 0:
            raise HeaderError("unterminated comment")
        if 0 <= b < a:
            depth, i = depth + 1, b + 2
        else:
            depth, i = depth - 1, a + 2
    return i


def _space(t, i):
    while True:
        i = _BLANK.match(t, i).end()
        c = t[i:i + 1]
        if c == "\t":
            raise HeaderError("a tab")
        if c == "\r":
            raise HeaderError("an isolated carriage return")
        # `/--` and `/-!` are tokens, not comments
        if c == "/" and t[i + 1:i + 2] == "-" and t[i + 2:i + 3] not in ("-", "!"):
            # Lean's `whitespace` steps over the character after `/-` too: `/-/-/` is a whole comment
            i = _comment(t, i + 3)
        else:
            return i


def _word(t, i, w):
    """The position after the header word `w` (and the space after it) if it stands at `i`, else None."""
    if not t.startswith(w, i):
        return None
    j = i + len(w)
    if _GLUED.match(t, j):
        raise HeaderError(f"`{w}` glued to what follows it")
    return _space(t, j)


def _name(t, i):
    parts = []
    while True:
        m = _PART.match(t, i)
        if not m:
            raise HeaderError("a module name expected")
        p = m.group(1) if m.group(2) is None else m.group(2)
        if not p or _BADPART.search(p):
            raise HeaderError(f"the name component «{p}»")
        parts.append(p)
        i = m.end()
        c = _CONT.match(t, i)
        if not c:
            break
        i = c.end()
    if _GLUED.match(t, i) or t[i:i + 1] == ".":
        raise HeaderError("something glued to a module name")
    return tuple(parts), i


def parse(text: str) -> Header:
    t = text.replace("\r\n", "\n")  # as `mkInputContext`
    h = Header()
    i = _space(t, 0)
    if (j := _word(t, i, "module")) is not None:
        h.module, i = True, j
    if (j := _word(t, i, "prelude")) is not None:
        h.prelude, i = True, j
    last = None  # where the last import's name ends
    while True:
        j, public, meta = i, False, False
        if (k := _word(t, j, "public")) is not None:
            j, public = k, True
        if (k := _word(t, j, "meta")) is not None:
            j, meta = k, True
        if (k := _word(t, j, "import")) is None:
            break  # `public section`, `meta def`, ...: a command, the modifiers its own
        j, all_ = k, False
        if (k := _word(t, j, "all")) is not None:
            j, all_ = k, True
        if (public or meta or all_) and not h.module:
            raise HeaderError("`public`, `meta` or `all` without `module`")
        name, last = _name(t, j)
        h.imports.append(Import(name, all_, public, meta))
        i = _space(t, last)
    h.end = i
    m = _WORD.match(t, i)
    if m and m.group() in ("module", "prelude", "import", "all"):
        raise HeaderError(f"`{m.group()}` out of place")
    if last is not None and i < len(t) and "\n" not in t[last:i]:
        raise HeaderError("text on the last import's line")
    return h
