#!/usr/bin/env python3
"""Report the trusted computing base (TCB) of this repository's proofs.

usage: etc/tcb-report.py [-o REPORT.md] [--defs] [--json TCB.json] [--reuse]
                         [--check [--update]]
       etc/tcb-report.py (--roots PATTERN... | --collection FILE...) [--per-root]
                         [--check [--update]] [-o OUT] [--json TCB.json] [--reuse]
       etc/tcb-report.py --selftest

  -o       where to write the Markdown report (default: stdout)
  --defs   also list every definition the results' statements rest on
  --json   where to keep the raw output of etc/tcb-report.lean (default
           .lake/tcb.json); --reuse skips re-running Lean if it is of the current
           root modules (etc/proof_roots.py)
  --check  compare the project's axioms, sorries and trusted opaques with
           etc/tcb-baseline.txt and exit 1 if they differ (`--check --update` rewrites
           the baseline): a gate for CI, where the report is a viewer. An axiom's line
           is `axiom X FP`, FP its deep fingerprint: a hash of its elaborated type
           (section `variable`s and instance arguments it takes included; binder names
           not) together with every constant of this repository its meaning reaches,
           definitions unfolded as for the opaques (types, definitions' bodies,
           constructors; not proofs), each constant's `meaningHash` (the perf runs'
           statement fingerprint, .claude/skills/proof-perf/fingerprint.lean) with its
           name, sorted; so a changed body of a definition the axiom is stated in terms
           of changes it, a changed proof does not. Of a name declared in several
           trees, each distinct one, joined by `,`. --check exits 1 on a changed FP
           (`CHANGED meaning of axiom X`, with the reached constants whose hash changed
           since the previous run, `.lake/tcb.prev.json`, when that run had the
           baseline's FP) or on an `axiom X` line without one; --check --update records
           the new one once the change is approved. A Lean toolchain bump may change
           every FP: rerun --check --update then
  --selftest  run etc/tcb-report.lean on a small environment of its own (Lean's core
           only, compiled into `.lake/`) and check which `opaque`s it counts, and
           check `--check`'s handling of `opaque` lines, and the criterion lines (the
           `require`d constants and `nomention`ed names it finds, the entries and `--check`),
           and the axioms' fingerprints (the shallow one equal to fingerprint.lean's;
           the deep one changed by a changed statement, section variable or instance
           argument, by a changed body of a definition the statement reaches or a
           constructor's type, not by a renamed binder, a changed proof or an unrelated
           definition; `--check`, its naming of the changed definitions, `--update` and
           name-only lines); exit 1 on a failure

  --roots  only the roots matching one of the regular expressions, searched in the
           root's name (`T.wp_M`, without the namespace of the `Link.lean` files), its
           module's file (`Proof/<pkg>/Link.lean`) and its spec's file
           (`Spec/<pkg>/T__M.lean`): print this repository's
           axioms and the `sorry`s they rest on, how many of them reach each, and the
           roots that reach a `sorry` (--per-root: every root)
  --collection  the same for the `roots PATTERN` lines of FILE (one per line, as
           `etc/tcb-collections/*.txt`), whose `axiom X FP`/`sorry X`/`opaque X` lines are
           its baseline: with --check, compared (exit 1 if they differ); with
           --check --update, rewritten (the other lines kept). With --check, several
           FILEs are checked in one run, each as on its own (exit 1 if any differs;
           `tcb: collection FILE: FAILED` names it), the JSON loaded once.
           A collection's `axioms PATTERN` lines (regular expressions) restrict its
           report and baseline to the axioms, `sorry`s and opaques whose name (without
           the namespace) or declaring module's file matches one of them: what one
           family of declarations contributes to the roots, instead of all they rest on.
           Its criterion lines (a NAME matches a constant whose name ends with NAME's
           components: `raft.Step.wp_proof`): `require NAME`, a constant the roots'
           proofs must depend on; `nomention NAME`, a name no axiom of the roots' trust
           base may mention in its statement, definitions unfolded as for the opaques
           (types, definitions' bodies, constructors; not proofs); `allow-mention AXIOM
           NAME`, an exemption. Their baseline, the failures today: `missing NAME` and
           `mention AXIOM NAME` lines, compared by --check as the others are; --check
           --update only removes them (a new failure is not recorded: fix it, or add its
           line by hand)

The Lean runs (one per group of root modules) run in two lanes, natively
(etc/proof_roots.py: `run_groups`, `lean_script`); with `$TCB_CACHE` a directory, each
run's output is cached there under a key of everything it can read (etc/lean_cache.py: its
whole import closure's `.olean`s, proofs included), as etc/gates.sh does.

Needs an up-to-date build of the root modules: it never builds, and exits saying so
if `lake build --no-build` finds them out of date (`$LAKE_OPTS` is passed to lake, e.g.
`--packages=<file>` when the build used it). `--check --update` (with or without `--reuse`)
also refuses, writing nothing, unless the JSON was computed on the current build (its meta line's
build fingerprint, etc/proof_roots.py's `check_update`), so a failed or partial `lake build` never
yields a baseline.  For a Goose verification project laid out as
CLAUDE.md describes (`Spec/<pkg>/`, `Proof/<pkg>/` with a `Link.lean` per package, the
projects and parts of `etc/goose.py`; etc/proof_roots.py); nothing in it names a
project.  The TCB is read off the elaborated environment, not the source text, so
nothing is a lower bound:

  * assumed -- the axioms the results' proofs depend on and the declarations
    containing a `sorry` (what `#print axioms` shows, with the `sorry`s located);
  * opaques -- the trusted `opaque` constants the results' statements and those axioms
    are written in terms of (`opaque NAME` lines, checked as the `axiom` lines are). An
    `opaque` is not an axiom, but a statement or an axiom about one means only what the
    reader takes the constant to be. Counted: the kernel's `opaque` constants (`opaque`,
    `partial def`) declared in this repository's modules (the roots of its Lake
    libraries: etc/proof_roots.py's `local_roots`), reached from a root's statement or
    from the type of an axiom it depends on through types, definitions' bodies (not
    proofs, nor an opaque's value) and constructors, walking only this repository's
    modules. Not counted: Lean's, Std's, Mathlib's, Iris's and Perennial's (trusted as a
    whole, as their axioms are), and those of this repository's Goose translations
    (`Code/`, `GeneratedProof/`, a part's `<root>/Code/`, `<root>/GeneratedProof/`: an
    untranslated type's `T.underlying`, `T.zero_val`, an untranslated constant), which
    are Goose's output, trusted with the translator as Perennial's are. So of the names
    under `Perennial.<pkg>`, a translated package's namespace, a trusted model's
    (`TrustedCode/`, `<root>/TrustedCode/`) count and Goose's do not: the rule is by
    declaring module, not namespace. The trust base's are those of the exported results
    (below) and of every axiom; a collection's those of its roots;
  * results -- the statements of what the proof exports: the linked result of a Go
    function that no other proof uses (every theorem of a package's
    `Proof/<pkg>/Link.lean` is one function's spec instantiated with its callees'
    results; a spec some other proof uses is internal: were it wrong, that proof would
    fail), and the theorems of each `Results.lean` (results restated or derived);
  * definitions -- this repository's definitions those statements are written in
    terms of, transitively through their bodies.  A wrong definition makes a true
    theorem say nothing, so these are trusted exactly as the axioms are.

Perennial (the framework, the Goose translation, Go's semantics) and Lean are trusted
as a whole and only named.
"""

import argparse
import collections
import json
import os
import re
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
LEAN_AX = ["propext", "Classical.choice", "Quot.sound"]
BASELINE = os.path.join(ROOT, "etc", "tcb-baseline.txt")

# Where a linked result's statement lives: `Link.lean` states `T.wp_M : T.M.spec`.
SPEC_DIR = "Spec"

sys.dont_write_bytecode = True  # no etc/__pycache__
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402  (etc/proof_roots.py: the root modules, running Lean)

# The namespace of this repository's declarations, not shown.
NS = proof_roots.namespace()
# The modules of linked results (each states `T.wp_M : T.M.spec`): every `Link.lean`
# under `Proof/` (and a part's `<root>/Proof/`).
LINKS = frozenset(proof_roots.link_modules())
# This repository's specs and proofs: `Spec/`, `Proof/`, and the parts'.
PROJECT_DIRS = proof_roots.PROJECT_DIRS
PROJECT_MODS = proof_roots.PROJECT_MODS

_PRIVATE_RE = re.compile(r"_private\.(?:[^.]+\.)*?0\.(.*)$")

# Source constructs that weaken what the kernel checks.
RISKY = [
    (r"\bnative_decide\b", "`native_decide` (trusts the compiler)"),
    (r"@\[\s*implemented_by", "`implemented_by`"),
    (r"@\[\s*extern", "`extern`"),
    (r"\bunsafe\b", "`unsafe`"),
    (r"debug\.skipKernelTC", "`debug.skipKernelTC`"),
    (r"^\s*opaque\b", "`opaque`"),
    (r"\bOfReduceBool\b|\bLean\.ofReduceBool\b", "`ofReduceBool`"),
]


def short(n):
    # a private name is `_private.<module>.0.<name>`
    if n.startswith("_private."):
        m = _PRIVATE_RE.match(n)
        if m:
            n = m.group(1)
    return n.removeprefix(NS)


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def fingerprint(axioms, n):
    """The deep fingerprint of axiom `n` (etc/tcb-report.lean's `dfp`: its statement with this
    repository's definitions its meaning reaches): of each module declaring the name (a name in
    several trees, a part's copy), the distinct ones, sorted, joined by `,`."""
    fps = sorted({o.get("dfp") for o in axioms[n]} - {None, ""})
    if not fps:
        sys.exit(f"tcb: no fingerprint for axiom {short(n)}: the JSON predates them (rerun "
                 "without --reuse)")
    return ",".join(fps)


def dh_graph(objs):
    """The `dh` lines of `objs` (the constants the deep fingerprints are made of): name ->
    (its hashes, the names it reaches directly); a name in several trees has each's."""
    g = {}
    for o in objs:
        if o["t"] == "dh":
            h, d = g.setdefault(o["name"], (set(), set()))
            h.add(o["h"])
            d.update(o["d"])
    return g


def dh_reach(g, n):
    """The constants of `g` axiom `n`'s fingerprint is made of: name -> its hashes."""
    out, todo = {}, [n]
    while todo:
        x = todo.pop()
        if x in out or x not in g:
            continue
        out[x] = g[x][0]
        todo.extend(g[x][1])
    return out


def fp_diff(old, new, n):
    """What changed in axiom `n`'s fingerprint between two runs' `dh_graph`s: the constants
    whose hash changed, the new ones and the gone ones (names, sorted)."""
    a, b = dh_reach(old, n), dh_reach(new, n)
    return (sorted(x for x in a.keys() & b.keys() if a[x] != b[x]),
            sorted(b.keys() - a.keys()), sorted(a.keys() - b.keys()))


def _load_dh_graph(json_path):
    """Read only the `group` and `dh` lines of `json_path` and build its `dh_graph`."""
    loads = json.loads
    objs = []
    with open(json_path, encoding="utf-8") as f:
        for line in f:
            if line.startswith(('{"t":"group"', '{"t":"dh"')):
                objs.append(loads(line))
    return dh_graph(proof_roots._names(objs))


def fp_explainer(axioms, graph, prev_json):
    """`check`'s `explain`: for a changed `axiom X` entry with the baseline's fingerprint, the
    constants whose hash changed since the previous run (`prev_json`, read once if needed),
    when that run had the baseline's fingerprint; else why not. `graph` may be a `dh_graph` dict
    or the path to the current JSON (loaded lazily only if a fingerprint actually changed)."""
    full = collections.defaultdict(list)
    for n in axioms:
        full[short(n)].append(n)
    prev = []
    cur_graph = [] if isinstance(graph, str) else [graph]

    def explain(k, base_fp):
        if not cur_graph:
            cur_graph.append(_load_dh_graph(graph))
        if not prev:
            objs = []
            if os.path.exists(prev_json):
                with open(prev_json, encoding="utf-8") as f:
                    objs = proof_roots._names([json.loads(x) for x in f if x.strip()])
            pax = {}
            for o in objs:
                if o["t"] == "axiom":
                    pax.setdefault(o["name"], []).append(o)
            prev.append((pax, dh_graph(objs)))
        pax, pg = prev[0]
        cg = cur_graph[0]
        names = full.get(k.split()[1], [])
        olds = [n for n in names if n in pax
                and ",".join(sorted({o.get("dfp") for o in pax[n]} - {None, ""})) == base_fp]
        if not olds:
            return (f"no earlier run with the baseline's fingerprint to name the changed "
                    f"definitions ({proof_roots.shown(prev_json)})")
        ch, new, gone = set(), set(), set()
        for n in olds:
            c, a, r = fp_diff(pg, cg, n)
            ch.update(c)
            new.update(a)
            gone.update(r)

        def ls(xs):
            xs = sorted(short(x) for x in xs)
            return ", ".join(xs[:20]) + (f", ... ({len(xs)})" if len(xs) > 20 else "")
        return "; ".join(f"{w}: {ls(xs)}" for w, xs in
                         (("changed", ch), ("now reached", new), ("no longer reached", gone))
                         if xs) or "no reached constant's hash changed"
    return explain


def mod_path(m):
    return m.replace(".", "/") + ".lean"


def loc(o):
    return f"`{mod_path(o['module'])}:{o['line']}`"


def first_para(doc):
    doc = doc.strip()
    if not doc:
        return ""
    para = re.split(r"\n\s*\n", doc)[0]
    return " ".join(para.split())


def spec_file(root, defs, at_):
    """The Spec file of a linked result: the module of the `….spec` it states (the one of
    the root's own part: `at_(defs, module, name)` resolves a name declared in several)."""
    for d in root["defs"]:
        if d.endswith(".spec") and d in defs:
            return mod_path(at_(defs, root["module"], d)["module"])
    return mod_path(root["module"])


def git(*args):
    try:
        return subprocess.run(
            ["git", *args], cwd=ROOT, capture_output=True, text=True, check=False
        ).stdout.strip()
    except OSError:
        return ""


_RISKY_RE = [(re.compile(pat), what) for pat, what in RISKY]
_RISKY_TOKENS = ("unsafe", "opaque", "extern", "native_decide", "implemented_by",
                 "skipKernelTC", "ReduceBool")


def scan_sources():
    hits = []
    tokens = _RISKY_TOKENS
    for dp, _, fs in (w for d in PROJECT_DIRS for w in os.walk(os.path.join(ROOT, d))):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(dp, f)
            text = read(p)
            if not any(tok in text for tok in tokens):
                continue
            in_comment = 0
            rel_p = None
            for i, line in enumerate(text.splitlines(), 1):
                if not in_comment and "/-" not in line:
                    k = line.find("--")
                    out = line if k < 0 else line[:k]
                else:
                    # drop block and line comments (good enough for these keywords)
                    parts = []
                    j = 0
                    n = len(line)
                    while j < n:
                        if in_comment:
                            k = line.find("-/", j)
                            if k < 0:
                                j = n
                            else:
                                in_comment -= 1
                                j = k + 2
                        else:
                            k_blk = line.find("/-", j)
                            k_ln = line.find("--", j)
                            if k_blk < 0 and k_ln < 0:
                                parts.append(line[j:])
                                break
                            if k_ln >= 0 and (k_blk < 0 or k_ln < k_blk):
                                parts.append(line[j:k_ln])
                                break
                            parts.append(line[j:k_blk])
                            in_comment += 1
                            j = k_blk + 2
                    out = "".join(parts)
                if not any(tok in out for tok in tokens):
                    continue
                for rx, what in _RISKY_RE:
                    if rx.search(out):
                        if rel_p is None:
                            rel_p = os.path.relpath(p, ROOT)
                        hits.append((what, rel_p, i))
    return hits


def go_models():
    """The Go model overlays (perennial#692): every `[model]` table of a goose config of this
    repository (`Code/**.toml` and the parts' `<root>/Code/**.toml`), as (config, dir, replaces,
    added_methods, the model files' Go lines, the primitive stubs: the config's `trusted` names that
    the model files declare). A model's replaced declarations are trusted Go (each with its `MODEL:`
    comment); its additions are translated and verified like any code."""
    try:
        import tomllib
    except ImportError:
        import tomli as tomllib
    out = []
    for d in ["Code"] + [os.path.join(r, "Code") for r in proof_roots.PART_ROOTS]:
        for dp, _, fs in sorted(os.walk(os.path.join(ROOT, d))):
            for f in sorted(fs):
                if not f.endswith(".toml"):
                    continue
                path = os.path.join(dp, f)
                try:
                    cfg = tomllib.loads(read(path))
                except Exception:
                    continue
                m = cfg.get("model")
                if not m:
                    continue
                mdir = os.path.join(ROOT, m.get("dir", ""))
                lines, names = 0, set()
                if os.path.isdir(mdir):
                    for g in sorted(os.listdir(mdir)):
                        if g.endswith(".go") and not g.endswith("_test.go"):
                            t = read(os.path.join(mdir, g))
                            lines += len(t.splitlines())
                            for mm in re.finditer(r"^func (?:\((?:\w+ )?\*?(\w+)(?:\[[^]]*\])?\) )?(\w+)", t, re.M):
                                names.add((mm.group(1) + "." if mm.group(1) else "") + mm.group(2))
                stubs = [n for n in cfg.get("trusted", []) if n in names]
                out.append((os.path.relpath(path, ROOT), m.get("dir", ""), m.get("replaces", []),
                            m.get("added_methods", []), lines, stubs))
    return out


def matches(r, pat, defs, at_):
    """Whether root `r` is selected by the regular expression `pat`: searched in its
    name (`T.wp_M`), its module's file and, for a linked result, its spec's file
    (`Spec/<pkg>/T__M.lean`)."""
    keys = [short(r["name"]), mod_path(r["module"])]
    if r["module"] in LINKS:
        keys.append(spec_file(r, defs, at_))
    return any(re.search(pat, k) for k in keys)


# a collection's criterion baseline: the `require`s not met, the `nomention`s an axiom breaks
CRIT_KINDS = ("missing ", "mention ")
ENTRY_KINDS = ("axiom ", "sorry ", "opaque ") + CRIT_KINDS


def name_ends_with(pat, name):
    """Whether the components of `name` end with those of `pat` (etc/tcb-report.lean's
    `nameEndsWith`)."""
    return name == pat or name.endswith("." + pat)


def criterion(coll, sel, axioms):
    """A collection's criterion lines (`require NAME`, `nomention NAME`, `allow-mention AXIOM
    NAME`) against the roots `sel`: the baseline entries their failures make (`missing NAME`,
    `mention AXIOM NAME`), and, for the report, what each `require` is met by and each mention
    (allowed ones included, as (axiom, name, allowed))."""
    arg = lambda k: [x.split(None, 1)[1].strip() for x in coll if x.startswith(k + " ")
                     and len(x.split(None, 1)) > 1]
    reqs, noms = arg("require"), arg("nomention")
    allow = {tuple(x.split()[1:3]) for x in coll if x.startswith("allow-mention ")}
    reached = sorted({c for r in sel for c in r.get("requires", [])})
    met = {p: [c for c in reached if name_ends_with(p, c)] for p in reqs}
    mentions = []
    for a in sorted({a for r in sel for a in r["axioms"]}):
        ms = {m for o in axioms.get(a, []) for m in o.get("mentions", [])}
        for p in noms:
            if any(name_ends_with(p, m) for m in ms):
                mentions.append((short(a), p, (short(a), p) in allow))
    entries = sorted([f"missing {p}" for p in reqs if not met[p]]
                     + [f"mention {a} {p}" for a, p, ok in mentions if not ok])
    return entries, met, mentions


def criterion_report(coll, met, mentions):
    allow = {tuple(x.split()[1:3]) for x in coll if x.startswith("allow-mention ")}
    out = []
    w = out.append
    if met:
        w(f"Required constants (`require`): {sum(1 for p in met if met[p])} of {len(met)} met")
        for p, cs in met.items():
            w(f"  {p}  {'met by ' + ', '.join(short(c) for c in cs) if cs else 'MISSING'}")
        w("")
    noms = [x.split(None, 1)[1].strip() for x in coll if x.startswith("nomention ")]
    if noms:
        bad = [(a, p) for a, p, ok in mentions if not ok]
        w(f"Axioms mentioning {', '.join(noms)} (`nomention`): {len(bad)} not allowed")
        for a, p, ok in mentions:
            w(f"  {a}  {p}{'  (allowed)' if ok else ''}")
        used = {(a, p) for a, p, _ in mentions}
        for a, p in sorted(allow - used):
            w(f"  (allow-mention {a} {p}: mentions nothing now)")
        w("")
    return "\n".join(out)


def entry_key(x):
    """An entry without its fingerprint: `axiom X FP` -> (`axiom X`, `FP`); the others whole,
    with no fingerprint (an `axiom X` line without one gives `None`)."""
    if x.startswith("axiom "):
        f = x.split()
        return " ".join(f[:2]), (f[2] if len(f) > 2 else None)
    return x, None


def check(path, current, kept, srs, sorries, update, explain=None):
    """Compare the `axiom X FP`/`sorry X`/`opaque X`/`missing X`/`mention A X` entries `current`
    with those of the file `path` (exit status 1 if they differ, if an axiom's fingerprint `FP`
    differs or is not recorded, or if a `sorry` of `srs` is an elaboration error); `update`
    rewrites its entries, keeping the lines `kept` (comments, `roots` lines), but records no new
    `missing`/`mention` entry (exit status 1 if there is one). `explain(entry, old FP)`, if given,
    says what changed in an axiom whose fingerprint changed (`fp_explainer`)."""
    rel = proof_roots.shown(path)
    base = dict(entry_key(x.strip()) for x in read(path).splitlines()
                if x.startswith(ENTRY_KINDS))
    cur = dict(entry_key(x) for x in current)
    added = sorted(set(cur) - set(base))
    removed = sorted(set(base) - set(cur))
    changed = sorted(k for k in set(cur) & set(base) if base[k] != cur[k])
    if update:
        crit_new = [x for x in added if x.startswith(CRIT_KINDS)]
        current = [x for x in current if x not in crit_new]
        with open(path, "w") as f:
            f.write("".join(x + "\n" for x in kept + current))
        print(f"tcb: wrote {rel} ({len(current)} entries)")
        for a in crit_new:
            print(f"tcb: NEW criterion failure, not recorded (fix it, or add the line to {rel} "
                  f"by hand): {a}")
        return 1 if crit_new else 0
    synth = [n for n in srs if any(o["synthetic"] for o in sorries[n])]
    for k in changed:
        if base[k] is None:
            print(f"tcb: no fingerprint recorded for {k} (--check --update records it: "
                  f"`{k} {cur[k]}`)")
        else:
            print(f"tcb: CHANGED meaning of {k} (its statement or a definition it reaches; "
                  f"fingerprint {base[k]} -> {cur[k]}; if the change is approved, --check "
                  f"--update records it)")
            if explain is not None:
                print(f"tcb:   {explain(k, base[k])}")
    for a in added:
        if a.startswith(CRIT_KINDS):
            print(f"tcb: NEW criterion failure: {a}")
        else:
            print(f"tcb: NEW in the trust base: {a}")
    for a in removed:
        if a.startswith(CRIT_KINDS):
            print(f"tcb: criterion failure gone (update {rel}): {a}")
        else:
            print(f"tcb: gone from the trust base (update {rel}): {a}")
    for x in synth:
        print(f"tcb: elaboration error (synthetic sorry) in {short(x)}")
    if added or removed or changed or synth:
        return 1
    n = {k: sum(1 for x in current if x.startswith(k)) for k in ENTRY_KINDS}
    print(f"tcb: trust base matches {rel} ({n['axiom ']} axioms, {n['sorry ']} sorries, "
          f"{n['opaque ']} opaques"
          + (f"; criterion: {n['missing ']} missing, {n['mention ']} mentions"
             if n["missing "] or n["mention "] else "") + ")")
    return 0


def selection_report(sel, pats, n_roots, sel_ax, sel_sr, axioms, sorries, users, fw_ax,
                     defs, at_, per_root, ax_pats=None, sel_op=(), opaques=None, op_users=None):
    """What the roots `sel` rest on, in plain text (with `ax_pats`, of the axioms,
    `sorry`s and opaques `sel_ax`/`sel_sr`/`sel_op` were restricted to, only those)."""
    names = {(r["module"], r["name"]) for r in sel}
    # a declaration's location(s): one per module declaring it
    locs = lambda recs: ", ".join(loc(o).strip("`") for o in recs)
    out = []
    w = out.append
    w(f"{len(sel)} of {n_roots} roots match {' '.join(repr(p) for p in pats)}.")
    if ax_pats:
        w(f"Only the axioms, `sorry`s and opaques matching {' '.join(repr(p) for p in ax_pats)}.")
    in_sr = lambda r: [x for x in r["sorries"] if x in sel_sr]
    clean = [r for r in sel if not in_sr(r)]
    w(f"{len(clean)} of them reach no `sorry`.")
    w("")
    w(f"This repository's axioms they rest on: {len(sel_ax)}")
    rows = [(short(n), locs(axioms[n]), len(names & set(users[n]))) for n in sel_ax]
    rows += [] if rows else [("(none)", "", 0)]
    wa = max(len(x[0]) for x in rows)
    wb = max(len(x[1]) for x in rows)
    for a, l, k in rows:
        w(f"  {a.ljust(wa)}  {l.ljust(wb)}  {f'reached by {k}' if l else ''}".rstrip())
    w("")
    w(f"Trusted `opaque`s their statements and those axioms reach: {len(sel_op)}")
    rows = [(short(n), locs(opaques[n]), len(names & set(op_users[n]))) for n in sel_op]
    rows += [] if rows else [("(none)", "", 0)]
    wa = max(len(x[0]) for x in rows)
    wb = max(len(x[1]) for x in rows)
    for a, l, k in rows:
        w(f"  {a.ljust(wa)}  {l.ljust(wb)}  {f'reached by {k}' if l else ''}".rstrip())
    w("")
    w(f"Unfinished proofs (`sorry`) they reach: {len(sel_sr)}")
    rows = [(short(n), locs(sorries[n])
             + (" (elaboration error)" if any(o["synthetic"] for o in sorries[n]) else ""),
             len(names & set(users[n]))) for n in sel_sr]
    rows += [] if rows else [("(none)", "", 0)]
    wa = max(len(x[0]) for x in rows)
    wb = max(len(x[1]) for x in rows)
    for a, l, k in rows:
        w(f"  {a.ljust(wa)}  {l.ljust(wb)}  {f'reached by {k}' if l else ''}".rstrip())
    w("")
    n_fw = len({a for r in sel for a in r["axioms"] if a in fw_ax})
    w(f"Perennial's axioms (its hand-written ones: Goose's untranslated declarations are `opaque`): {n_fw}.")
    w("")
    listed = sel if per_root else [r for r in sel if in_sr(r)]
    if listed:
        w(("Every root" if per_root else "The roots that reach a `sorry` (--per-root: every root)")
          + ":")
        wa = max([len(short(r["name"])) for r in listed] + [4])
        w(f"  {'root'.ljust(wa)}  sorry  axioms  opaques  statement")
        op_set = set(sel_op)
        for r in listed:
            pa = sum(1 for a in r["axioms"] if a in sel_ax)
            po = sum(1 for o in r["opaques"] if o in op_set)
            where = spec_file(r, defs, at_) if r["module"] in LINKS else mod_path(r["module"])
            w(f"  {short(r['name']).ljust(wa)}  {len(in_sr(r)):5}  {pa:6}  {po:7}  {where}")
        w("")
    return "\n".join(out)


# `--selftest`'s environment: module -> source. `Dep` stands for a dependency (not `--local`),
# `Code`/`Prt.Code` for Goose translations, `TrustedCode` for a trusted model, `Proof`/`Prt.Proof`
# for this repository's specs and proofs; `SELFTEST_WANT`, the opaques each root must count.
SELFTEST_MODS = {
    "Dep.Lib": """
opaque depOpq : Nat
def depDef : Nat := depOpq
""",
    "TrustedCode.Pkg": """
namespace Perennial.pkg
/-- a trusted model's (namespace `Perennial.pkg`): counted -/
opaque trustedOpq : Nat
opaque trustedUnused : Nat
end Perennial.pkg
""",
    "Code.Pkg": """
import Dep.Lib
import TrustedCode.Pkg
namespace Perennial.pkg
/-- Goose's untranslated declaration: not counted -/
opaque T.underlying : Nat
def F.impl : Nat := T.underlying + trustedOpq + depDef
end Perennial.pkg
""",
    "Prt.Code.Q": """
namespace Perennial.q
opaque partGenOpq : Nat
end Perennial.q
""",
    "Prt.Proof.R": """
import Prt.Code.Q
namespace Perennial.EtcdGrove
opaque partOpq : Nat → Prop
theorem rPart : partOpq Perennial.q.partGenOpq → True := fun _ => trivial
end Perennial.EtcdGrove
""",
    "Proof.Defs": """
import Code.Pkg
namespace Perennial.EtcdGrove
opaque stmtOpq : Nat → Prop
def stmtDef (n : Nat) : Prop := stmtOpq n
opaque axOpq : Nat → Prop
axiom ax1 : axOpq Perennial.pkg.F.impl
opaque proofOpq : Nat
theorem helper : proofOpq = proofOpq := rfl
opaque ctorOpq : Type
inductive Ind where
  | mk (x : ctorOpq → Nat)
opaque mutOpq : Type
mutual
  inductive MA where
    | a (b : MB)
    | stop
  inductive MB where
    | b (m : mutOpq → MA)
end
-- the criterion lines: `require`d constants, `nomention`ed names
theorem reqTarget.wp_proof : True := trivial
def watched (n : Nat) : Prop := n = n
def wrap (n : Nat) : Prop := watched n
theorem usesW : 2 = 2 := (fun (_ : watched 2) => rfl) rfl  -- in its proof only
axiom axMention : wrap 0
axiom axDirect : watched 1
axiom axNo : usesW = usesW
end Perennial.EtcdGrove
""",
    "Proof.Link": """
import Proof.Defs
namespace Perennial.EtcdGrove
theorem rStmt : stmtDef 0 ∨ True := Or.inr trivial
theorem rAx : axOpq Perennial.pkg.F.impl := ax1
theorem rProof : True := (fun _ => trivial) helper
theorem rInd : Nonempty Ind → True := fun _ => trivial
theorem rMut : Nonempty MA → True := fun _ => trivial
theorem rDep : depDef = depDef := rfl
theorem rReq : True := (fun _ => trivial) reqTarget.wp_proof
theorem rMen : wrap 0 ∧ watched 1 ∧ usesW = usesW := ⟨axMention, axDirect, axNo⟩
end Perennial.EtcdGrove
""",
}
SELFTEST_WANT = {
    "rStmt": {"stmtOpq"},                                    # through a definition
    "rAx": {"axOpq", "Perennial.pkg.trustedOpq"},            # an axiom's, through translated code
    "rProof": set(),                                         # a proof's: not trusted
    "rInd": {"ctorOpq"},                                     # a constructor's
    "rMut": {"mutOpq"},                                      # a mutual block's other type's
    "rDep": set(),                                           # a dependency's
    "rPart": {"partOpq"},                                    # a part's, not its translation's
    "rReq": set(),
    "rMen": set(),
}
# The criterion lines' cases: the `--require` names each root's proof reaches, the `--mention`
# names each axiom's statement reaches (definitions unfolded, proofs not), and a collection's
# criterion lines with the baseline entries they make (`allow-mention` exempting `axDirect`).
SELFTEST_REQUIRE = ["reqTarget.wp_proof", "absent.wp_proof"]
SELFTEST_MENTION = ["watched"]
SELFTEST_WANT_REQ = {"rReq": {"reqTarget.wp_proof"}, "rMen": set(), "rProof": set()}
SELFTEST_WANT_MEN = {"axMention": {"watched"},    # through a definition's body
                     "axDirect": {"watched"},     # in the statement itself
                     "axNo": set()}               # only in a proof its statement names
SELFTEST_CRIT = ["roots x", "require reqTarget.wp_proof", "require absent.wp_proof",
                 "nomention watched", "allow-mention axDirect watched"]
SELFTEST_CRIT_WANT = ["mention axMention watched", "missing absent.wp_proof"]
# The axioms' fingerprints: a module in two versions (SELFTEST_FP_ARGS, the old and the new
# text), and whether each axiom's fingerprint must change between them.
SELFTEST_FP_SRC = """
namespace Perennial.EtcdGrove
axiom axStmt : {0} = {0}                          -- the statement
section
variable ({1} : {2})
axiom axVar : {1} = {1}                           -- a section variable's type
end
section
variable {{α : Type}} {3}
axiom axInst : ∀ x : α, x + x = x                 -- a section instance argument's class
end
axiom axSame : ∀ {4} : Nat, {4} = {4}             -- a binder renamed only
def bodyDef (n : Nat) : Prop := n = {5}           -- a definition's body, reached through another
def wrapDef (n : Nat) : Prop := bodyDef n
axiom axDeep : wrapDef 0
theorem prfPos : 0 < 1 := {6}                     -- a proof a definition's body names
def sub : {{n : Nat // 0 < n}} := ⟨1, prfPos⟩
axiom axProof : sub.val = 1
def unrelated : Nat := {7}                        -- a definition no axiom reaches
def stable : Nat := 3
axiom axUnrel : stable = stable
inductive Box where
  | mk (x : {8})                                  -- a constructor's type
axiom axInd : Nonempty Box
end Perennial.EtcdGrove
"""
SELFTEST_FP_ARGS = (("1", "n", "Nat", "[HAdd α α α]", "x", "1", "Nat.zero_lt_one", "1", "Nat"),
                    ("2", "n", "Int", "[Add α]", "y", "2", "by decide", "2", "Int"))
SELFTEST_FP_LINK = """
import Proof.Fp
namespace Perennial.EtcdGrove
theorem rFp : True :=
  (fun _ _ _ _ _ _ _ _ => trivial) axStmt (@axVar) (@axInst) axSame axDeep axProof axUnrel axInd
end Perennial.EtcdGrove
"""
SELFTEST_FP_WANT = {"axStmt": True, "axVar": True, "axInst": True, "axSame": False,
                    "axDeep": True, "axProof": False, "axUnrel": False, "axInd": True}
# `--check`'s naming of what changed in a changed fingerprint (against the old run's lines)
SELFTEST_FP_EXPLAIN = {"axDeep": "changed: bodyDef", "axInd": "changed: Box",
                       "axStmt": "changed: axStmt"}


# SCC cycle cases in `closure`: an inductive -> constructor -> constructor's type -> inductive
# cycle must propagate axioms and `sorry`s to every member of the SCC regardless of DFS visit
# order (several inductive names cover both hash-sorted and traversal-ordered dependency lists).
SELFTEST_CYC_SRC = """
namespace Perennial.EtcdGrove
axiom cycAx : True
def cycD : Prop := cycAx = cycAx
inductive CycS1 : Prop where | mk : cycD → CycS1
inductive CycS2 : Prop where | mk : cycD → CycS2
inductive CycS3 : Prop where | mk : cycD → CycS3
theorem t1_1 : True := (fun _ : CycS1 => True.intro) (CycS1.mk rfl)
theorem t2_1 : CycS1 → CycS1 := id
theorem t1_2 : True := (fun _ : CycS2 => True.intro) (CycS2.mk rfl)
theorem t2_2 : CycS2 → CycS2 := id
theorem t1_3 : True := (fun _ : CycS3 => True.intro) (CycS3.mk rfl)
theorem t2_3 : CycS3 → CycS3 := id
def cycSorryD : Prop := sorry
inductive CycSr1 : Prop where | mk : cycSorryD → CycSr1
inductive CycSr2 : Prop where | mk : cycSorryD → CycSr2
theorem ts1_1 : True := (fun _ : CycSr1 => True.intro) (CycSr1.mk sorry)
theorem ts2_1 : CycSr1 → CycSr1 := id
theorem ts1_2 : True := (fun _ : CycSr2 => True.intro) (CycSr2.mk sorry)
theorem ts2_2 : CycSr2 → CycSr2 := id
mutual
  inductive CycMA : Prop where | a : CycMB → CycMA
  inductive CycMB : Prop where | b : cycD → CycMA → CycMB
end
theorem tm1 : True := (fun _ : CycMA => True.intro) (CycMA.a (CycMB.b rfl (sorry : CycMA)))
theorem tm2 : CycMA → CycMA := id
end Perennial.EtcdGrove
"""


def selftest():
    import contextlib
    import io
    import shutil
    import tempfile
    fails = []
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep
               + os.environ.get("PATH", ""))
    os.makedirs(os.path.join(ROOT, ".lake"), exist_ok=True)
    tmp = tempfile.mkdtemp(dir=os.path.join(ROOT, ".lake"), prefix="tcb-selftest-")
    try:
        build = os.path.join(tmp, "build")

        def compile_mods(mods, build):
            env["LEAN_PATH"] = build
            for m, src in mods.items():  # in import order
                f = os.path.join(build, "src", mod_path(m))
                os.makedirs(os.path.dirname(f), exist_ok=True)
                with open(f, "w") as g:
                    g.write(src)
                o = os.path.join(build, m.replace(".", "/") + ".olean")
                os.makedirs(os.path.dirname(o), exist_ok=True)
                r = subprocess.run(["lean", "-o", o, f], cwd=ROOT, env=env,
                                   capture_output=True, text=True)
                if r.returncode:
                    sys.exit(f"tcb selftest: lean {m}: {r.stdout}{r.stderr}")

        def by_name(objs):
            axs = {}
            for o in objs:
                if o["t"] == "axiom":
                    axs.setdefault(o["name"], []).append(o)
            return axs

        def perf_fps(args):
            """`.claude/skills/proof-perf/fingerprint.lean`'s `axiom` lines: name -> hash."""
            r = subprocess.run(["lean", "--run", os.path.join(
                ROOT, ".claude", "skills", "proof-perf", "fingerprint.lean"), *args],
                cwd=ROOT, env=env, capture_output=True, text=True)
            if r.returncode:
                sys.exit(f"tcb selftest: fingerprint.lean: {r.stderr}")
            return {short(x.split("\t")[1]): x.split("\t")[2]
                    for x in r.stdout.splitlines() if x.startswith("axiom\t")}

        tcb_cmd = proof_roots.lean_script("etc/tcb-report.lean", env)
        compile_mods(SELFTEST_MODS, build)
        r = subprocess.run([*tcb_cmd,
                            "--part=Prt", *(f"--local={x}" for x in
                                            ("Code", "TrustedCode", "Proof", "Prt")),
                            *(f"--require={x}" for x in SELFTEST_REQUIRE),
                            *(f"--mention={x}" for x in SELFTEST_MENTION),
                            "Proof.Link", "Prt.Proof.R"],
                           cwd=ROOT, env=env, capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"tcb selftest: etc/tcb-report.lean: {r.stderr}")
        objs = proof_roots._names([json.loads(x) for x in r.stdout.splitlines()
                                   if x.startswith("{")])  # not Lean's messages
        # the axioms' fingerprints are fingerprint.lean's (the perf runs')
        perf = perf_fps(["--part=Prt", "Proof.Link", "Prt.Proof.R"])
        axs = by_name(objs)
        ours = {short(n): ",".join(sorted({o["fp"] for o in axs[n]}))
                for n in axs if short(n) in perf}
        if len(ours) < 4 or any(perf[n] != ours[n] for n in ours):
            fails.append(f"fingerprints {ours}, fingerprint.lean's {perf}")
        got = {short(o["name"]): {short(x) for x in o["opaques"]}
               for o in objs if o["t"] == "root"}
        for root, want in SELFTEST_WANT.items():
            if got.get(root) != want:
                fails.append(f"{root}: opaques {sorted(got.get(root, []))}, want {sorted(want)}")
        # `--check`'s `opaque` lines: a new one and a gone one fail, `--update` writes them
        coll = os.path.join(tmp, "coll.txt")
        kept = ["# comment", "roots x"]
        current = ["axiom a", "opaque p", "opaque q"]
        with open(coll, "w") as f:
            f.write("\n".join(kept + ["axiom a", "opaque p", "opaque stale"]) + "\n")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            st = check(coll, current, kept, [], {}, False)
        text = out.getvalue()
        if st != 1 or "NEW in the trust base: opaque q" not in text \
                or "opaque stale" not in text or "gone" not in text:
            fails.append(f"--check on changed opaque lines: exit {st}, {text!r}")
        with contextlib.redirect_stdout(io.StringIO()):
            check(coll, current, kept, [], {}, True)
            st = check(coll, current, kept, [], {}, False)
        if st != 0 or read(coll).splitlines() != kept + current:
            fails.append(f"--check --update: exit {st} after, file {read(coll)!r}")
        # the criterion lines: what etc/tcb-report.lean finds, then the entries and `--check`
        got = {short(o["name"]): {short(x) for x in o.get("requires", [])}
               for o in objs if o["t"] == "root"}
        for root, want in SELFTEST_WANT_REQ.items():
            if got.get(root) != want:
                fails.append(f"{root}: requires {sorted(got.get(root, []))}, want {sorted(want)}")
        axs = {}
        for o in objs:
            if o["t"] == "axiom":
                axs.setdefault(o["name"], []).append(o)
        got = {short(n): {short(x) for o in os_ for x in o.get("mentions", [])}
               for n, os_ in axs.items()}
        for ax, want in SELFTEST_WANT_MEN.items():
            if got.get(ax) != want:
                fails.append(f"{ax}: mentions {sorted(got.get(ax, []))}, want {sorted(want)}")
        sel = [o for o in objs if o["t"] == "root" and short(o["name"]) in ("rReq", "rMen")]
        crit, _, _ = criterion(SELFTEST_CRIT, sel, axs)
        if crit != SELFTEST_CRIT_WANT:
            fails.append(f"criterion entries {crit}, want {SELFTEST_CRIT_WANT}")
        # `--check` on them: matching passes; a new failure and a gone one fail; `--update`
        # removes the gone one and does not record the new one
        kept = SELFTEST_CRIT
        with open(coll, "w") as f:
            f.write("\n".join(kept + crit) + "\n")
        with contextlib.redirect_stdout(io.StringIO()):
            st = check(coll, crit, kept, [], {}, False)
        if st != 0:
            fails.append(f"--check on matching criterion lines: exit {st}")
        with open(coll, "w") as f:
            f.write("\n".join(kept + ["missing absent.wp_proof", "missing gone.wp_proof"]) + "\n")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            st = check(coll, crit, kept, [], {}, False)
        text = out.getvalue()
        if st != 1 or "NEW criterion failure: mention axMention watched" not in text \
                or "criterion failure gone" not in text or "missing gone.wp_proof" not in text:
            fails.append(f"--check on changed criterion lines: exit {st}, {text!r}")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            st = check(coll, crit, kept, [], {}, True)
        if st != 1 or read(coll).splitlines() != kept + ["missing absent.wp_proof"] \
                or "not recorded" not in out.getvalue():
            fails.append(f"--check --update on criterion lines: exit {st}, file {read(coll)!r}")
        # an axiom's fingerprint: its statement, a section variable or an instance argument
        # changed changes it, a binder renamed does not; `--check` names the changed ones,
        # `--update` records them, a line without a fingerprint fails
        ents, runs = [], []
        for i, a in enumerate(SELFTEST_FP_ARGS):
            b = os.path.join(tmp, f"fp{i}")
            compile_mods({"Proof.Fp": SELFTEST_FP_SRC.format(*a),
                          "Proof.FpLink": SELFTEST_FP_LINK}, b)
            r = subprocess.run([*tcb_cmd,
                                "--local=Proof", "Proof.FpLink"],
                               cwd=ROOT, env=env, capture_output=True, text=True)
            if r.returncode:
                sys.exit(f"tcb selftest: etc/tcb-report.lean: {r.stderr}")
            runs.append(r.stdout)
            axs = by_name(proof_roots._names([json.loads(x) for x in r.stdout.splitlines()
                                              if x.startswith("{")]))
            ents.append(sorted(f"axiom {short(n)} {fingerprint(axs, n)}" for n in axs
                               if short(n) in SELFTEST_FP_WANT))
        old, new = ({e.split()[1]: e for e in x} for x in ents)
        if set(old) != set(SELFTEST_FP_WANT) or set(new) != set(SELFTEST_FP_WANT):
            fails.append(f"fingerprint entries {ents}")
        else:
            for n, want in SELFTEST_FP_WANT.items():
                if (old[n] != new[n]) != want:
                    fails.append(f"{n}: fingerprint {'unchanged' if want else 'changed'}: "
                                 f"{old[n]} / {new[n]}")
            kept = ["roots x"]
            with open(coll, "w") as f:
                f.write("\n".join(kept + ents[0]) + "\n")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                st = check(coll, ents[1], kept, [], {}, False)
            text = out.getvalue()
            named = {n for n in SELFTEST_FP_WANT if f"CHANGED meaning of axiom {n} " in text}
            if st != 1 or named != {n for n, w in SELFTEST_FP_WANT.items() if w}:
                fails.append(f"--check on changed fingerprints: exit {st}, {text!r}")
            # with the old run's lines as the previous run's: the changed constants named
            prev = os.path.join(tmp, "prev.json")
            with open(prev, "w") as f:
                f.write("".join(x + "\n" for x in runs[0].splitlines() if x.startswith("{")))
            new_objs = proof_roots._names([json.loads(x) for x in runs[1].splitlines()
                                           if x.startswith("{")])
            explain = fp_explainer(by_name(new_objs), dh_graph(new_objs), prev)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                check(coll, ents[1], kept, [], {}, False, explain)
            lines = out.getvalue().splitlines()
            for n, want in SELFTEST_FP_EXPLAIN.items():
                i = next((j for j, x in enumerate(lines)
                          if f"CHANGED meaning of axiom {n} " in x), None)
                got = lines[i + 1] if i is not None and i + 1 < len(lines) else ""
                if got != f"tcb:   {want}":
                    fails.append(f"{n}: --check explains {got!r}, want {want!r}")
            os.remove(prev)  # no previous run: said so
            explain = fp_explainer(by_name(new_objs), dh_graph(new_objs), prev)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                check(coll, ents[1], kept, [], {}, False, explain)
            if "no earlier run with the baseline's fingerprint" not in out.getvalue():
                fails.append(f"--check without a previous run: {out.getvalue()!r}")
            with contextlib.redirect_stdout(io.StringIO()):
                check(coll, ents[1], kept, [], {}, True)
                st = check(coll, ents[1], kept, [], {}, False)
            if st != 0 or read(coll).splitlines() != kept + ents[1]:
                fails.append(f"--check --update on fingerprints: exit {st}, file {read(coll)!r}")
            with open(coll, "w") as f:  # the name-only format: read, and refused
                f.write("\n".join(kept + [" ".join(e.split()[:2]) for e in ents[1]]) + "\n")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                st = check(coll, ents[1], kept, [], {}, False)
            if st != 1 or out.getvalue().count("no fingerprint recorded") != len(ents[1]):
                fails.append(f"--check on name-only axiom lines: exit {st}, {out.getvalue()!r}")
        # SCC cycles: inductive -> constructor -> type -> inductive propagates axioms and sorries
        b = os.path.join(tmp, "cyc")
        compile_mods({"Proof.Cyc": SELFTEST_CYC_SRC}, b)
        r = subprocess.run([*tcb_cmd, "--local=Proof", "Proof.Cyc"],
                           cwd=ROOT, env=env, capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"tcb selftest: etc/tcb-report.lean (cyc): {r.stderr}")
        cyc_objs = proof_roots._names([json.loads(x) for x in r.stdout.splitlines()
                                       if x.startswith("{")])
        cyc_roots = {short(o["name"]): o for o in cyc_objs if o["t"] == "root"}
        for rn in ("t1_1", "t2_1", "t1_2", "t2_2", "t1_3", "t2_3", "tm2"):
            got_ax = {short(x) for x in cyc_roots.get(rn, {}).get("axioms", [])}
            if "cycAx" not in got_ax:
                fails.append(f"SCC cycle {rn}: missing cycAx (got {sorted(got_ax)})")
        for rn in ("ts2_1", "ts2_2"):
            got_sr = {short(x) for x in cyc_roots.get(rn, {}).get("sorries", [])}
            if "cycSorryD" not in got_sr:
                fails.append(f"SCC cycle {rn}: missing sorry cycSorryD (got {sorted(got_sr)})")
    finally:
        shutil.rmtree(tmp)
    for x in fails:
        print(f"tcb selftest: FAIL {x}")
    print(f"tcb selftest: {'FAILED' if fails else 'ok'} ({len(SELFTEST_WANT)} roots, "
          "--check's opaque lines, the criterion lines, the axioms' deep fingerprints)")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("-o", "--out")
    ap.add_argument("--defs", action="store_true")
    ap.add_argument("--json", default=os.path.join(ROOT, ".lake", "tcb.json"))
    ap.add_argument("--reuse", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--update", action="store_true")
    ap.add_argument("--roots", nargs="+", metavar="PATTERN")
    ap.add_argument("--collection", metavar="FILE", nargs="+")
    ap.add_argument("--per-root", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    # the given collections' criterion names, for etc/tcb-report.lean (the ones of
    # etc/tcb-collections/ are always passed: etc/proof_roots.py's `watch_args`)
    proof_roots.EXTRA_COLLECTIONS[:] = [os.path.abspath(c) for c in args.collection or []]

    # Roots are keyed by (module, name): the same name is linked in several module roots
    # (the raft proof's `Link`, `EtcdDeps`'s and `Raft37`'s all stated
    # `confchange.Changer.wp_apply`), each its tree's own result. Axioms, `sorry`s and
    # definitions are keyed by name: a name declared in two trees (the trust-boundary axiom
    # `raftpb.ConfChangeType.String.wp_proof`, the spec `raft.Step.spec`) keeps one record
    # per module, and `at_(...)` picks the one of a root's own module, else of its part
    # (a part's root, the plain `Proof.*`), never across parts. The baseline's
    # `axiom X` lines are by (short) name, so such an axiom is one line.
    roots, axioms, sorries, defs, opaques = {}, {}, {}, {}, {}
    skip_types = ("dh", "def", "errorf", "body") if (args.check and not args.collection and not args.roots) else ("dh", "errorf", "body")
    tables = {"axiom": axioms, "sorry": sorries, "def": defs, "opaque": opaques}
    for o in proof_roots.load(args.json, "tcb", args.reuse, skip_types=skip_types):
        t = o["t"]
        if t == "root":
            roots[(o["module"], o["name"])] = o
        else:
            # one record per declaring module (a module Lean ran in several groups
            # reports its declarations once per group)
            recs = tables[t].setdefault(o["name"], [])
            if all(x["module"] != o["module"] for x in recs):
                recs.append(o)
    if args.check and args.update:
        # write no baseline from a broken or partial build, nor from a JSON of another build
        # (etc/proof_roots.py's `check_update`; etcd-grove#91, 2026-12-16)
        proof_roots.check_update("tcb", args.json, what=(
            "the collections" if args.collection else "the roots' baseline" if args.roots
            else os.path.relpath(BASELINE, ROOT)))
    roots_by_name = collections.defaultdict(list)
    for r in roots.values():
        roots_by_name[r["name"]].append(r)

    def part(m):
        top = m.partition(".")[0]
        return "" if top in ("Proof", "Spec") else top

    def at_(table, module, name):
        """The record of `name` in `table` as seen from `module`: the one of that module,
        else of its part, else any (a Perennial axiom has one record)."""
        recs = table.get(name)
        if not recs:
            return None
        for o in recs:
            if o["module"] == module:
                return o
        pm = part(module)
        for o in recs:
            if part(o["module"]) == pm:
                return o
        return recs[0]

    def used_by(r, u):
        """The root `u` (a name in `r["uses"]`) as `r` sees it: in `r`'s own module, else
        in a module of the same part."""
        rm = r["module"]
        hit = roots.get((rm, u))
        if hit is not None:
            return hit
        pm = part(rm)
        for o in roots_by_name.get(u, ()):
            if part(o["module"]) == pm:
                return o
        return None

    used = {(o["module"], o["name"])
            for r in roots.values() for u in r["uses"] for o in [used_by(r, u)] if o}
    exported = sorted(
        (r for k, r in roots.items() if k not in used),
        key=lambda r: (r["module"] not in LINKS, r["module"], short(r["name"])),
    )

    proj_ax = sorted(n for n, os_ in axioms.items()
                     if all(o["module"].startswith(PROJECT_MODS) for o in os_))
    proj_ax_set = frozenset(proj_ax)
    is_project = proj_ax_set.__contains__
    lean_ax = [n for n in LEAN_AX if n in axioms]
    fw_ax = sorted(
        n for n in axioms if n not in proj_ax_set and n not in LEAN_AX and n != "sorryAx"
    )
    fw_ax_set = frozenset(fw_ax)

    users = collections.defaultdict(list)  # axiom/sorry -> the (module, name) of its roots
    op_users = collections.defaultdict(list)  # opaque -> the (module, name) of its roots
    if not args.check:
        for k, r in roots.items():
            for a in r["axioms"]:
                users[a].append(k)
            for s in r["sorries"]:
                users[s].append(k)
            for o in r["opaques"]:
                op_users[o].append(k)
    # the trust base's opaques: the exported results' (their statements' and their axioms':
    # an internal result's statement is checked by the proof using it)
    proj_op = sorted({o for r in exported for o in r["opaques"]})

    explain = fp_explainer(axioms, args.json, proof_roots.prev_path(args.json))

    def entries(axs, srs, ops=()):
        return sorted([f"axiom {short(n)} {fingerprint(axioms, n)}" for n in axs]
                      + [f"sorry {short(n)}" for n in srs] + [f"opaque {short(n)}" for n in ops])

    root_keys = None
    if args.collection or args.roots:
        root_keys = [
            (k, r, short(r["name"]), mod_path(r["module"]),
             spec_file(r, defs, at_) if r["module"] in LINKS else "")
            for k, r in roots.items()
        ]

    # --roots/--collection: what a collection of roots rests on
    def selection(pats, coll_file, coll, ax_pats=None):
        sel = []
        seen_k = set()
        for p in pats:
            search = re.compile(p).search
            found = False
            for k, r, k0, k1, k2 in root_keys:
                if search(k0) or search(k1) or (k2 and search(k2)):
                    found = True
                    if k not in seen_k:
                        seen_k.add(k)
                        sel.append(r)
            if not found:
                sys.exit(f"tcb: no root matches {p!r}")
        sel.sort(key=lambda r: short(r["name"]))
        sel_ax = sorted({a for r in sel for a in r["axioms"] if is_project(a)})
        sel_sr = sorted({x for r in sel for x in r["sorries"]})
        sel_op = sorted({o for r in sel for o in r["opaques"]})
        if ax_pats:  # the collection's `axioms PATTERN` lines: only the matching declarations
            ax_rxs = [re.compile(p) for p in ax_pats]
            def wanted(n, table):
                keys = [short(n)] + [mod_path(o["module"]) for o in table.get(n, [])]
                return any(rx.search(k) for rx in ax_rxs for k in keys)
            sel_ax = [n for n in sel_ax if wanted(n, axioms)]
            sel_sr = [n for n in sel_sr if wanted(n, sorries)]
            sel_op = [n for n in sel_op if wanted(n, opaques)]
        current = entries(sel_ax, sel_sr, sel_op)
        crit, met, mentions = criterion(coll or [], sel, axioms)
        if args.check:
            kept = [x for x in coll if not x.startswith(ENTRY_KINDS)]
            return check(coll_file, sorted(current + crit), kept, sel_sr, sorries, args.update,
                         explain)
        text = selection_report(sel, pats, len(roots), sel_ax, sel_sr, axioms, sorries,
                                users, fw_ax, defs, at_, args.per_root, ax_pats,
                                sel_op, opaques, op_users)
        crit_text = criterion_report(coll or [], met, mentions)
        if crit_text:
            text += "\n" + crit_text + "\n"
        if args.out:
            with open(args.out, "w") as f:
                f.write(text)
            print(f"tcb: wrote {args.out}", file=sys.stderr)
        else:
            print(text, end="")
        return 0

    if args.collection:
        if args.roots:
            sys.exit("tcb: give --roots or --collection, not both")
        if len(args.collection) > 1 and not args.check:
            sys.exit("tcb: several collections only with --check")
        # several collections (with --check): each checked as if on its own, the data loaded once
        # (etc/gates.sh: one run for every collection instead of one per collection)
        status = 0
        for cf in args.collection:
            coll = read(cf).splitlines()
            pats = [x.split(None, 1)[1].strip() for x in coll if x.startswith("roots ")]
            if not pats:
                sys.exit(f"tcb: {cf} has no `roots PATTERN` line")
            ax_pats = [x.split(None, 1)[1].strip() for x in coll if x.startswith("axioms ")]
            try:
                st = selection(pats, cf, coll, ax_pats)
            except SystemExit as e:  # a pattern no root matches: this collection fails
                print(e.code)
                st = 1
            if st != 0:
                print(f"tcb: collection {cf}: FAILED")
                status = 1
        return status
    if args.roots:
        return selection(args.roots, None, None)

    # --check: the project's part of the trust base against the baseline
    if args.check:
        kept = ["# This repository's part of the proofs' trust base "
                "(etc/tcb-report.py --check --update)."]
        return check(BASELINE, entries(proj_ax, sorries, proj_op), kept, sorries, sorries,
                     args.update, explain)

    # a definition as the exported root naming it sees it
    trusted_defs = {}
    for r in exported:
        rm = r["module"]
        for d in r["defs"]:
            if d not in trusted_defs and d in defs:
                trusted_defs[d] = at_(defs, rm, d)
    trusted_defs = dict(sorted(trusted_defs.items()))

    def nlines(d):
        o = trusted_defs[d]
        return o["endLine"] - o["line"] + 1

    out = []
    w = out.append
    head = git("rev-parse", "--short", "HEAD")
    dirty = (
        " (with uncommitted changes)"
        if git("status", "--porcelain", "--", *PROJECT_DIRS)
        else ""
    )
    man = json.loads(read(os.path.join(ROOT, "lake-manifest.json")))
    pin = next((p["rev"][:9] for p in man["packages"] if p["name"] == "perennial"), "?")
    toolchain = read(os.path.join(ROOT, "lean-toolchain")).strip()

    w("# Trusted computing base\n")
    w(
        f"Generated by `etc/tcb-report.py` at `{head}`{dirty}; Perennial `{pin}`, `{toolchain}`. "
        "Do not edit by hand.\n"
    )
    w(
        f"Roots: the {len(roots)} theorems of "
        + ", ".join(f"`{mod_path(m)}`" for m in proof_roots.root_modules())
        + " (each `Link.lean` holds a package's linked results: every Go function's spec "
        "instantiated with its callees' results; each `Results.lean` its exported results).\n"
    )

    w("## Summary\n")
    n_sorry = sum(1 for r in roots.values() if r["sorries"])
    w(
        f"- Unfinished proofs (`sorry`): **{len(sorries)}**, reached by {n_sorry} of "
        f"{len(roots)} roots."
    )
    w(f"- This repository's axioms (trust boundary): **{len(proj_ax)}**.")
    w(f"- This repository's trusted `opaque`s (in the results' statements and the axioms): "
      f"**{len(proj_op)}**.")
    w(f"- Perennial's axioms (its hand-written ones: Goose's untranslated declarations are `opaque`): {len(fw_ax)}.")
    w(f"- Lean's axioms: {', '.join(f'`{a}`' for a in lean_ax)}.")
    w(
        f"- Results (exported statements): **{len(exported)}**, written in terms of "
        f"**{len(trusted_defs)}** of this repository's definitions "
        f"(~{sum(nlines(d) for d in trusted_defs)} lines). The other "
        f"{len(roots) - len(exported)} linked results are internal."
    )
    risky = scan_sources()
    w(
        f"- Constructs that bypass or weaken kernel checking in `Spec/` and `Proof/`: "
        f"{len(risky) if risky else 'none'}.\n"
    )

    w("## Results\n")
    w(
        "What the proof exports: the linked results no other proof uses, and the "
        "protocol lemmas of `Results.lean`. Reading these statements, and the "
        "definitions below, is what believing the proof takes.\n"
    )
    w(
        "| result | statement | `sorry` | this repo's axioms | Perennial axioms | definitions |"
    )
    w("|---|---|---|---:|---:|---:|")
    for r in exported:
        sr = ", ".join(f"`{short(x)}`" for x in r["sorries"]) or "none"
        pa = sum(1 for a in r["axioms"] if is_project(a))
        fa = sum(1 for a in r["axioms"] if a in fw_ax_set)
        where = (
            f"`{spec_file(r, defs, at_)}`"
            if r["module"] in LINKS
            else f"`{mod_path(r['module'])}:{r['line']}`"
        )
        w(f"| `{short(r['name'])}` | {where} | {sr} | {pa} | {fa} | {len(r['defs'])} |")
    clean = sum(
        1
        for r in roots.values()
        if not r["sorries"]
        and not any(is_project(a) or a in fw_ax_set for a in r["axioms"])
    )
    w(
        f"\nOf all {len(roots)} roots (internal ones included), {clean} depend on Lean's "
        f"axioms only, and {len(roots) - n_sorry} on no `sorry`.\n"
    )

    w("## Definitions the results rest on\n")
    w(
        "This repository's definitions the exported statements are written in terms of, "
        "transitively (through definition bodies, not proofs), by file. "
        "`--defs` lists them.\n"
    )
    by_file = collections.defaultdict(list)
    for d, o in trusted_defs.items():
        by_file[mod_path(o["module"])].append(d)
    w("| file | definitions | lines |")
    w("|---|---:|---:|")
    for f in sorted(by_file, key=lambda f: -sum(nlines(d) for d in by_file[f])):
        w(f"| `{f}` | {len(by_file[f])} | {sum(nlines(d) for d in by_file[f])} |")
    w("")
    if args.defs:
        for f in sorted(by_file):
            w(
                f"- `{f}`: "
                + ", ".join(f"`{short(d)}` ({trusted_defs[d]['line']})" for d in by_file[f])
            )
        w("")

    w("## Unfinished proofs\n")
    if not sorries:
        w("None.\n")
    for n, os_ in sorted(sorries.items()):
        kind = " (**elaboration error**)" if any(o["synthetic"] for o in os_) else ""
        w(
            f"- `{short(n)}`{kind}, {', '.join(loc(o) for o in os_)}: reached by "
            f"{len(users[n])} roots, "
            f"including {', '.join(f'`{short(u)}`' for _, u in sorted(users[n])[:6])}"
            f"{', …' if len(users[n]) > 6 else ''}."
        )
    w("")

    w("## This repository's axioms\n")
    w(
        "The trust boundary: abstract predicates for state the proof does not model, and "
        "the specs of Go functions outside the proof's scope (each mirrors a Rocq `Axiom`). "
        "Each must be justified by its doc comment.\n"
    )
    w("| axiom | where | used by | why (doc comment) |")
    w("|---|---|---:|---|")
    for n in proj_ax:
        os_ = axioms[n]
        doc = first_para(os_[0]["doc"]).replace("|", "\\|") or "(no doc comment)"
        if len(doc) > 300:
            doc = doc[:297] + "…"
        w(f"| `{short(n)}` | {', '.join(loc(o) for o in os_)} | {len(users[n])} | {doc} |")
    w("")

    w("## This repository's trusted opaques\n")
    w(
        "The `opaque` constants (outside the Goose translations) the exported statements and "
        "the axioms are written in terms of: not axioms, but what the reader must take each to "
        "be is trusted as a definition is. Each must be justified by its doc comment.\n"
    )
    w("| opaque | where | used by | why (doc comment) |")
    w("|---|---|---:|---|")
    for n in proj_op:
        os_ = opaques[n]
        doc = first_para(os_[0]["doc"]).replace("|", "\\|") or "(no doc comment)"
        if len(doc) > 300:
            doc = doc[:297] + "…"
        w(f"| `{short(n)}` | {', '.join(loc(o) for o in os_)} | {len(op_users[n])} | {doc} |")
    w("")

    w("## Perennial's axioms\n")
    w(
        "Goose declares, without translating them, the Go types its translation mentions "
        "but does not model (`T`, `T.underlying`, `T.zero_val`). They are reached through "
        "the translated package's declarations, not used by a proof step.\n"
    )
    by_mod = collections.defaultdict(list)
    for n in fw_ax:
        for o in axioms[n]:
            by_mod[o["module"]].append(n)
    w("| module | axioms |")
    w("|---|---|")
    for m in sorted(by_mod):
        w(f"| `{m}` | {', '.join(f'`{a}`' for a in by_mod[m])} |")
    w("")

    w("## Not checked by Lean\n")
    w(
        f"- **Lean** (`{toolchain}`): the kernel, and the elaborator only in that a "
        "`theorem`'s *statement* is what it elaborates to."
    )
    w(
        f"- **Perennial** (`{pin}`): the Goose translations (`Code/`"
        + "".join(f", `{r}/Code/`" for r in proof_roots.PART_ROOTS)
        + ") are trusted to mean what the Go code means, and Perennial's Go semantics "
        "to be Go's."
    )
    w(
        "- **The trusted models** (`TrustedCode/`): goose's `trusted` declarations, "
        "hand-written models of Go code goose does not translate, are trusted to mean what "
        "that code means (each docstring says why)."
    )
    gm = go_models()
    if gm:
        w(
            "- **The Go models** (Go model overlays, perennial#692: a goose config's `[model]` "
            "table, whose files goose splices into the real package before translating it): each "
            "replaced declaration is trusted to have at least the behaviours of the real one "
            "(its `MODEL:` doc comment says why; `gomodel.Choose`/`Stuck` are its choice and "
            "stuck points); additions are translated and verified, but a primitive stub (an "
            "addition the config trusts, with a `TrustedCode` model). `dir` `.lake/gomodel/...` is "
            "Perennial's `internal/gomodel` at the pin (`etc/gomodels.py`)."
        )
        w("")
        w("  | config | dir | replaces | added methods | Go lines | primitive stubs |")
        w("  |---|---|---|---|---:|---|")
        for cfgp, mdir, reps, added, lines, stubs in gm:
            rs = "every file" if reps == ["*"] else (", ".join(f"`{r}`" for r in reps) or "(additions only)")
            w(f"  | `{cfgp}` | `{mdir}` | {rs} | {', '.join(f'`{a}`' for a in added) or '-'} | "
              f"{lines} | {', '.join(f'`{x}`' for x in stubs) or '-'} |")
        w("")
    w(
        "- **The library models' generators** (`models/`, `models/README.md`): a program whose "
        "statement runs over a generated codec in place of a real library trusts the generator, "
        "not each output (`notes/decisions.md`, \"Trusted generated code: the generator is the "
        "trusted artifact\"): `models/protobuf/pbgen_core.py` (protobuf-go v1.36.12's "
        "Marshal/Unmarshal, for the schemas it accepts; its doc gives the subset, the encoding "
        "per field kind and the deviations) and `models/json/jsongen.py` (encoding/json, for its "
        "listed types). No closed result runs over one yet."
    )
    w(
        "- **The statements**: a proved theorem says only what its statement says. The "
        "results and the definitions they rest on, listed above, are what must be read."
    )
    if risky:
        w("- **Constructs that weaken kernel checking** in `Spec/` and `Proof/`:")
        for what, p, i in risky:
            w(f"  - {what} at `{p}:{i}`")
    w("")

    text = "\n".join(out)
    if args.out:
        with open(args.out, "w") as f:
            f.write(text)
        print(f"tcb: wrote {args.out}", file=sys.stderr)
    else:
        print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
