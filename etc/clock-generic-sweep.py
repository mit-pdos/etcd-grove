#!/usr/bin/env python3
"""Make every proof over the clock extension generic in the clock's semantics (#90, lease-timing).

Each `[HasExt clockExt]` binder of this repository's Lean files (a `variable`, a theorem's binder, a
generated Link's or initializer's) becomes `[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]`,
as the file extension's proofs take `[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]`: the
proof then holds over any semantics of the clock with Perennial's `ClockSemOk` (the clock's own
`clock_semantics`, or the restricted `clockSemStall R`), not only over the global instance
`clock_semantics`, which a binder-less `[HasExt clockExt]` resolved to. Nothing else changes: the
places that instantiate the clock (`... clock_semantics ...` in a `GooseSemantics`, `def
..._hasClock : HasExt clockExt`, `local instance : HasExt clockExt := ...`) are not binders and stay
as they are; a result applied there finds `clock_semantics` and `clock_semantics_ok` by instance
search.

A file that gets the binders and does not already reach `Perennial.GooseLang.Ext.Clock.Specs`
(where `ClockSemOk` is declared) through its imports gets `public import` of it, after its last
import (decided in import order, so that an importer of a file that got it does not get it again).

The generated files (Links, initializers, the parts' copies) are rewritten the same way; their
generators emit the same text (`etc/link_exts.py`'s `BINDERS` gives the clock's triple), which
`--verify` checks by running every generator's `--check`.

    etc/clock-generic-sweep.py            rewrite the files (idempotent: a second run changes nothing)
    etc/clock-generic-sweep.py --check    exit 1 if a file would change (lists them)
    etc/clock-generic-sweep.py --verify   also run the generators' checks after the sweep
    etc/clock-generic-sweep.py --binders-only REF
                                          exit 1 if a .lean file differs from git REF by more
                                          than the binders (and the import) this sweep adds
    etc/clock-generic-sweep.py --axioms REF
                                          list every axiom that has the clock binders in scope
                                          (its own or a section variable) and did not in REF:
                                          an axiom-text change (stronger), for its own review;
                                          exit 1 if any

Perennial's sources are read from `$PERENNIAL_DIR`, else `.lake/packages/perennial` (to see which
of its modules import `Clock.Specs`).
"""

import os
import re
import subprocess
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
PERENNIAL = os.environ.get("PERENNIAL_DIR") or os.path.join(ROOT, ".lake/packages/perennial")
SPECS_MOD = "Perennial.GooseLang.Ext.Clock.Specs"
TRIPLE = "[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]"
BARE = re.compile(r"(?<!\[ClockSemOk\] )\[HasExt clockExt\]")
IMPORT = re.compile(r"^(?:public )?import (?:all )?(\S+)\s*$", re.M)
SKIP_DIRS = {".lake", ".git", "old", "node_modules"}


def lean_files():
    for d, subs, files in os.walk(ROOT):
        subs[:] = sorted(s for s in subs if s not in SKIP_DIRS and not (d == ROOT and s.startswith(".")))
        for f in sorted(files):
            if f.endswith(".lean"):
                yield os.path.join(d, f)


def module_file(mod):
    parts = mod.split(".")
    base = PERENNIAL if parts[0] == "Perennial" else ROOT
    return os.path.join(base, *parts) + ".lean"


def module_of(path):
    return os.path.relpath(path, ROOT)[: -len(".lean")].replace(os.sep, ".")


def main():
    check = "--check" in sys.argv[1:]
    verify = "--verify" in sys.argv[1:]
    if "--axioms" in sys.argv[1:]:
        sys.exit(axioms_gaining(sys.argv[sys.argv.index("--axioms") + 1]))
    if "--binders-only" in sys.argv[1:]:
        ref = sys.argv[sys.argv.index("--binders-only") + 1]
        sys.exit(binders_only(ref))
    if not os.path.isdir(os.path.join(PERENNIAL, "Perennial")):
        sys.exit(f"clock-generic-sweep: no Perennial sources at {PERENNIAL}: set PERENNIAL_DIR")
    if not os.path.exists(module_file(SPECS_MOD)):
        sys.exit(f"clock-generic-sweep: {SPECS_MOD} not in this Perennial (no ClockSemOk)")

    new_text = {}  # path -> text after the binder rewrite (only files that have a clock binder)
    for p in lean_files():
        t = open(p).read()
        if "[HasExt clockExt]" in t:
            new_text[p] = BARE.sub(TRIPLE, t)

    texts = {}

    def text_of(mod):
        f = module_file(mod)
        if f in new_text:
            return new_text[f]
        if f not in texts:
            texts[f] = open(f).read() if os.path.exists(f) else ""
        return texts[f]

    reach = {}

    def reaches(mod):
        """Whether `mod` imports `Clock.Specs` (transitively), after this sweep's additions."""
        if mod == SPECS_MOD:
            return True
        if mod in reach:
            return reach[mod]
        reach[mod] = False  # (cycle guard: Lean has none)
        r = False
        for m in IMPORT.findall(text_of(mod)):
            if reaches(m):
                r = True
        f = module_file(mod)
        if not r and f in new_text and TRIPLE in new_text[f]:
            t = new_text[f]
            last = list(IMPORT.finditer(t))
            if not last:
                sys.exit(f"clock-generic-sweep: {f}: no import line to add {SPECS_MOD} after")
            e = last[-1].end()
            new_text[f] = t[:e] + f"\npublic import {SPECS_MOD}" + t[e:]
            r = True
        reach[mod] = r
        return r

    for p in sorted(new_text):
        reaches(module_of(p))

    changed = []
    for p in sorted(new_text):
        if open(p).read() != new_text[p]:
            changed.append(os.path.relpath(p, ROOT))
            if not check:
                with open(p, "w") as fh:
                    fh.write(new_text[p])
    if check:
        for c in changed:
            print(f"would change: {c}")
        print(f"clock-generic-sweep: {len(changed)} file(s) would change")
        if changed:
            sys.exit(1)
    else:
        print(f"clock-generic-sweep: {len(changed)} file(s) changed, {len(new_text)} with clock binders")
    if verify:
        sys.exit(run_generator_checks())


def binders_only(ref):
    """Whether every `.lean` file differs from `ref` only by this sweep's text: with the binders
    `[ExtSemantics clockExt] [ClockSemOk] ` (and a line `public import ...Clock.Specs`) removed,
    and the clock's `variable` lines split one per line as `ref`'s, the file is `ref`'s."""
    names = subprocess.run(["git", "diff", "--name-status", ref, "--", "*.lean"], cwd=ROOT,
                           capture_output=True, text=True, check=True).stdout.split("\n")
    bad = 0
    n = 0
    for line in filter(None, names):
        st, f = line.split("\t", 1)
        n += 1
        if st != "M":
            print(f"not a modification: {st} {f}")
            bad += 1
            continue
        old = subprocess.run(["git", "show", f"{ref}:{f}"], cwd=ROOT, capture_output=True,
                             text=True, check=True).stdout
        new = open(os.path.join(ROOT, f)).read()
        new = new.replace("[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]", "[HasExt clockExt]")
        new = new.replace(f"\npublic import {SPECS_MOD}", "") if f"public import {SPECS_MOD}" not in old else new
        if new != old:
            print(f"differs by more than the binders: {f}")
            bad += 1
    print(f"binders-only: {n} .lean file(s) differ from {ref}, {bad} by more than the clock binders")
    return 1 if bad else 0


_SCOPE = re.compile(r"^(section|namespace|end|noncomputable section)\b(.*)$")
_AXIOM = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected )?axiom\s+([^\s:({\[]+)")


def clock_axioms(text):
    """The axioms of `text` with the clock's `[ClockSemOk]` in scope: in their own declaration
    (up to the next unindented line), or in a `variable` of an enclosing section or namespace.
    Conservative: a section variable in scope counts even if Lean would not include it."""
    out = set()
    frames = [False]
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        l = lines[i]
        j = i + 1
        while j < len(lines) and (lines[j].startswith((" ", "\t")) or lines[j] == ""):
            if lines[j] == "" and (j + 1 >= len(lines) or not lines[j + 1].startswith((" ", "\t"))):
                break
            j += 1
        block = "\n".join(lines[i:j])
        m = _SCOPE.match(l)
        if m:
            if m.group(1) == "end":
                if len(frames) > 1:
                    frames.pop()
            else:
                frames.append(frames[-1])
        elif l.startswith("variable") and "[ClockSemOk]" in block:
            frames[-1] = True
        else:
            a = _AXIOM.match(l)
            if a and (frames[-1] or "[ClockSemOk]" in block):
                out.add(a.group(1))
        i = j
    return out


def axioms_gaining(ref):
    """The axioms that have the clock's binders in scope here and did not in `ref`: each a change
    of an axiom's text (quantified over every clock semantics with `ClockSemOk`, so stronger), for
    its own review."""
    gained = []
    for p in lean_files():
        t = open(p).read()
        if "axiom" not in t or "[ClockSemOk]" not in t:
            continue
        now = clock_axioms(t)
        if not now:
            continue
        rel = os.path.relpath(p, ROOT)
        r = subprocess.run(["git", "show", f"{ref}:{rel}"], cwd=ROOT, capture_output=True, text=True)
        before = clock_axioms(r.stdout) if r.returncode == 0 else set()
        gained += [f"{rel}: {a}" for a in sorted(now - before)]
    for g in gained:
        print(f"axiom gains the clock binders: {g}")
    print(f"axioms: {len(gained)} axiom(s) gain the clock binders relative to {ref}")
    return 1 if gained else 0


def run_generator_checks():
    env = dict(os.environ, PERENNIAL_DIR=PERENNIAL)
    fail = 0

    def run(desc, cmd, out_file=None):
        nonlocal fail
        r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        ok = r.returncode == 0
        if ok and out_file is not None:
            ok = r.stdout == open(os.path.join(ROOT, out_file)).read()
        print(f"{'ok' if ok else 'FAILED'}: {desc}")
        if not ok:
            fail = 1
            sys.stdout.write((r.stderr or "")[-2000:])

    gl = open(os.path.join(ROOT, "etc/gen-link.py")).read()
    for mode, f in sorted(set(re.findall(r"etc/gen-link\.py (--[a-z0-9-]+) > (\S*Link\.lean)", gl))):
        run(f"gen-link {mode} = {f}", [sys.executable, "etc/gen-link.py", mode], f)
    bt = open(os.path.join(ROOT, "etc/gen-btree-link.py")).read()
    bf = re.search(r"> (\S*Link\.lean)", bt).group(1)
    run(f"gen-btree-link = {bf}", [sys.executable, "etc/gen-btree-link.py"], bf)
    run("gen-raft-tla --check", [sys.executable, "etc/gen-raft-tla.py", "--check"])
    run("copy-part --check", [sys.executable, "etc/copy-part.py", "--check"])
    run("gen-init --check", [sys.executable, "etc/gen-init.py", "--check"])
    return fail


if __name__ == "__main__":
    main()
