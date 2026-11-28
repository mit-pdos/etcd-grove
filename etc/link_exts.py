"""The GooseLang extensions a generated Link's results need, carried up from what it imports.

A result that applies another (a callee's linked result, a Perennial result named by an `=` term)
needs that result's `[HasExt X]` binders in its own context. Perennial's `etc/gen-link.py` carries
them from a callee package to its callers' Links (errors' initializer steps `reflectExt`, so every
Link above `errors` takes `[HasExt reflectExt]`); the link generators here do the same with
`add_ext_binders`: every `[HasExt X]` binder of a `variable` line of a module the Link imports
(this repository's or Perennial's) becomes a `variable [HasExt X]` line, after the
`variable [GooseExts] ...` line, of each of the Link's sections that does not already name it.
Imported Links carry their own callees', so one level of imports is enough.

Only the extensions whose semantics and ghost state are global instances are carried
(`PROPAGATED`): a Link takes another extension's `ExtSemantics`/`HasExt` from its mode's own binders
(`gen-link.py`'s `EXTS`), which name the semantics the mode's specs are over.
"""

import os
import re

PROPAGATED = ("reflectExt",)

_HASEXT = re.compile(r"\[(?:\w+ : )?HasExt ([^\]]+)\]")


def _module_file(mod, root, perennial):
    parts = mod.split(".")
    if parts[0] == "Perennial":
        return os.path.join(perennial, *parts) + ".lean" if perennial else None
    return os.path.join(root, *parts) + ".lean"


def imported_exts(text, root, perennial):
    """The extensions `X` of the `[HasExt X]` binders of the modules `text` imports, in order."""
    out = []
    for mod in re.findall(r"^(?:public )?import (?:all )?(\S+)$", text, re.M):
        f = _module_file(mod, root, perennial)
        if not f or not os.path.exists(f):
            continue
        for line in open(f).read().splitlines():
            if line.startswith("variable "):
                for x in _HASEXT.findall(line):
                    x = x.strip()
                    if x in PROPAGATED and x not in out:
                        out.append(x)
    return out


def add_ext_binders(text, root, perennial, force=()):
    """`text` (a generated Link) with the imported modules' `[HasExt X]` binders added to each of
    its sections that takes `[GooseExts]` and does not name `HasExt X` already (Perennial's modules
    read from `$PERENNIAL_DIR` if set, else `perennial`); `force`: these extensions instead."""
    perennial = os.environ.get("PERENNIAL_DIR") or perennial
    exts = list(force) or imported_exts(text, root, perennial)
    if not exts:
        return text
    lines = text.split("\n")
    out = []
    # the sections: from a `section` line to its `end`; a binder already in the section's
    # variables is not repeated
    starts = [i for i, l in enumerate(lines) if l.startswith("variable [GooseExts]")
              and "[GooseSemantics]" in l and "[GooseInterp]" in l]
    for i, l in enumerate(lines):
        out.append(l)
        if i in starts:
            j = i
            while j > 0 and not lines[j - 1].startswith("section"):
                j -= 1
            k = i
            while k < len(lines) and not lines[k].startswith("end"):
                k += 1
            sect = "\n".join(l2 for l2 in lines[j:k] if l2.startswith("variable "))
            for x in exts:
                if not re.search(r"HasExt " + re.escape(x) + r"\]", sect):
                    out.append(f"variable [HasExt {x}]")
    return "\n".join(out)
