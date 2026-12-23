"""The GooseLang extensions a generated Link's (or initializer proof's) results need, carried up
from the results they apply.

A result that applies another (a callee's linked result, a Perennial result named by an `=` term,
a package initializer's `wp_initialize'`) needs that result's `[HasExt X]` binders in its own
context. As Perennial's `etc/gen-link.py` does (reflect-ext, 5266644ed), each result takes the
binders it needs as its own, explicit binders (`theorem T [HasExt reflectExt] : ...`), never a
section variable: an instance-implicit section variable would be included in every theorem of the
section, so a result whose proof reaches no reflection would take one too. `add_ext_binders` gives
a theorem of the generated text the binder when its declaration names a result that has it: a
theorem of a module the text imports (this repository's or Perennial's) declared with the binder
or in a section with it as a variable, or a theorem of the text itself that gets it (to a
fixpoint), through the imports transitively.

Only the extensions whose semantics and ghost state are global instances are carried
(`PROPAGATED`): a Link takes another extension's `ExtSemantics`/`HasExt` from its mode's own binders
(`gen-link.py`'s `EXTS`), which name the semantics the mode's specs are over.
"""

import os
import re

PROPAGATED = ("reflectExt", "clockExt")

# Carried too in the Links of etcd's server and of what is linked over it (`gen-link.py`; 2026-12-22): the gRPC
# server's log interceptor calls `TCPAddr.String` on the peer's address (`v3rpc.logUnaryRequestStats`).
NET = "Net.netExt"

# The binders a result needing an extension takes, where more than its `[HasExt X]`: the clock's
# proofs are generic in its semantics (`etc/clock-generic-sweep.py`, #90), as the file extension's
# are (`[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]`).
BINDERS = {"clockExt": "[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]"}

_DECL = re.compile(r"^(?:private |protected )?(?:theorem|lemma) ([^\s:({\[]+)", re.M)


# In an imported module a trust-boundary axiom (`axiom reflect.New.wp_proof [HasExt reflectExt]`) is a
# result too.
_DECL_AX = re.compile(r"^(?:private |protected )?(?:theorem|lemma|axiom) ([^\s:({\[]+)", re.M)


def _module_file(mod, root, perennial):
    parts = mod.split(".")
    if parts[0] == "Perennial":
        return os.path.join(perennial, *parts) + ".lean" if perennial else None
    return os.path.join(root, *parts) + ".lean"


def _decls(text, decl=_DECL):
    """(name, start, end) of each theorem (each match of `decl`) of `text`, its declaration up to the next one or the
    next `end`/`section`/`variable` line."""
    starts = [(m.group(1), m.start(), m.end()) for m in decl.finditer(text)]
    out = []
    for i, (n, s, e) in enumerate(starts):
        stop = starts[i + 1][1] if i + 1 < len(starts) else len(text)
        m = re.compile(r"^(?:end|section|variable|namespace|/-)", re.M).search(text, e, stop)
        out.append((n, s, e, m.start() if m else stop))
    return out


def _needing(text, ext):
    """The theorems and axioms of a module that take `[HasExt ext]`: declared with it, or in a section that
    has it as a variable."""
    binder = f"[HasExt {ext}]"
    out = set()
    sect = False
    lines = text.split("\n")
    pos = 0
    var_at = []
    for l in lines:
        if l.startswith("section") or l.startswith("end"):
            var_at.append((pos, False))
        elif l.startswith("variable ") and binder in l:
            var_at.append((pos, True))
        pos += len(l) + 1
    for n, s, e, stop in _decls(text, _DECL_AX):
        on = False
        for p, v in var_at:
            if p > s:
                break
            on = v
        sig = text[s:text.find(":=", e) if 0 <= text.find(":=", e) < stop else stop]
        if on or binder in sig:
            out.add(n)
    return out


def _suffixes(tok):
    """The dotted names a token may name a result by: its contiguous runs of components
    (`_root_.Perennial.errors.wp_As.2.2` names `errors.wp_As`)."""
    parts = tok.split(".")
    return {".".join(parts[i:j]) for i in range(len(parts)) for j in range(i + 1, len(parts) + 1)}


_MEMO = {}


def _module_needing(mod, root, perennial, ext):
    """The theorems taking `[HasExt ext]` of `mod` and of the modules it imports, transitively."""
    key = (mod, ext)
    if key in _MEMO:
        return _MEMO[key]
    _MEMO[key] = set()
    f = _module_file(mod, root, perennial)
    if not f or not os.path.exists(f):
        return set()
    src = open(f).read()
    out = _needing(src, ext) if f"HasExt {ext}]" in src else set()
    for m in re.findall(r"^(?:public )?import (?:all )?(\S+)$", src, re.M):
        out |= _module_needing(m, root, perennial, ext)
    _MEMO[key] = out
    return out


def imported_needing(text, root, perennial, ext):
    out = set()
    for mod in re.findall(r"^(?:public )?import (?:all )?(\S+)$", text, re.M):
        out |= _module_needing(mod, root, perennial, ext)
    return out


_BINDER_HYP = re.compile(r"\((\w+) :\s*∀ (?:\[[^\]]*\] )*\[HasExt (?:[\w.]*\.)?(\w+)\]")


def _self_supplied(text, root, ext):
    """{full name of a proof: its hypotheses stated `∀ [HasExt ext], ...`} of the modules `text`
    imports directly. Such a proof has the extension from its own precondition (`etcdstart.Serve`: from
    the address it listens at, `netAddrFree`), so a result passed for the hypothesis needs no binder on
    the linked theorem."""
    out = {}
    for mod in re.findall(r"^(?:public )?import (?:all )?(\S+)$", text, re.M):
        f = _module_file(mod, root, None)
        if not f or not os.path.exists(f):
            continue
        src = open(f).read()
        if "∀ [" not in src:
            continue
        for n, s, e, stop in _decls(src):
            hyps = {h for h, x in _BINDER_HYP.findall(src[s:stop]) if x == ext.split(".")[-1]}
            if hyps:
                stack = []
                for kw, name in re.findall(r"^(namespace|section|end)\b *(\S*)", src[:s], re.M):
                    if kw == "end":
                        stack.pop()
                    else:
                        stack.append(name if kw == "namespace" else "")
                out[".".join([x for x in stack if x] + [n])] = hyps
    return out


def add_ext_binders(text, root, perennial, force=(), exts=PROPAGATED):
    """`text` (a generated Link or initializer proof) with `[HasExt X]` (X in `exts`; the binders
    `BINDERS[X]` where given) on each
    theorem that names a result taking it (Perennial's modules read from `$PERENNIAL_DIR` if set,
    else `perennial`). `force` is accepted for compatibility and ignored."""
    perennial = os.environ.get("PERENNIAL_DIR") or perennial
    for ext in exts:
        need = imported_needing(text, root, perennial, ext)
        if not need:
            continue
        decls = _decls(text)
        own = _self_supplied(text, root, ext)
        # (a token that is exactly the name of a theorem of the text names that theorem, as Lean
        # resolves it in the text's namespace, not an imported result it shadows: the etcdserver
        # Link's own `context.wp_WithValue` is not Perennial's, which takes `[HasExt reflectExt]`
        # since Perennial eb2ce8e04; the fixpoint below decides whether the text's own needs it)
        local = {n for n, _, _, _ in decls}
        toks = []
        for n, s, e, stop in decls:
            ts, ls = set(), set()
            names = re.findall(r"[\w.'«»]+", text[e:stop])
            free = {h for full, hs in own.items() if any("." in t and ("." + full).endswith("." + t) for t in names)
                    for h in hs}
            for t in names:
                if t.split(".")[-1] in free:
                    continue
                if t in local:
                    ls.add(t)
                else:
                    ts |= _suffixes(t)
            toks.append((ts, ls))
        mark = set()
        changed = True
        while changed:
            changed = False
            for i, (n, s, e, stop) in enumerate(decls):
                if n in mark:
                    continue
                ts, ls = toks[i]
                if ts & need or (ts | ls) & mark:
                    mark.add(n)
                    changed = True
        binder = " " + BINDERS.get(ext, f"[HasExt {ext}]")
        for n, s, e, stop in reversed(decls):
            if n in mark and binder.strip() not in text[s:text.find(":=", e)]:
                text = text[:e] + binder + text[e:]
    return text
