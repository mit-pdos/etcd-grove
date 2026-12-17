#!/usr/bin/env python3
"""The pin gate (etcd-grove#94): every function-table entry an axiom's statement depends on is
pinned by a class the axiom takes.

Runs `etc/PinCheck.lean` (see its header for the walk and its keys) over every axiom of
`.lake/tcb.json` (`etc/tcb-report.py`'s output: this repository's axioms and Perennial's that some
result reaches), on each group of root modules `etc/proof_roots.py` imports together. For each axiom
it lists the Go functions and methods whose table entry (`functions f targs`, `methods t m`) the
statement depends on, and calls a dependency

- `unpinned`: no instance argument of the axiom (a package's `Assumptions`, a `TypeAssumptions`,
  `go.Semantics`, a `FuncUnfold`/`MethodUnfold`) contains `FuncUnfold f targs body` /
  `MethodUnfold t m body` for it, and the statement's conclusion names it: an instance binding the
  entry to another body refutes the axiom (vasnesterov/etcd-grove `Audit/NoGoSemantics.lean`);
- `hyp`: unpinned, named only in an explicit hypothesis of the axiom (a callee's spec): the same
  flaw one level up (coordinator-E, #94 7740193200), listed apart;
- `dyn`: a method called through an interface (or a receiver type the axiom quantifies over): no
  table entry of a fixed type; listed apart, by method name. A type fact in force where the call
  occurs (`⌜c.ty = T⌝`, `c = interface.mk T v`, a disjunction of them case by case; see
  `etc/PinCheck.lean`, "Type facts") makes it the ordinary entry `methods T m`: pinned by a class
  the axiom takes, it is no finding (coordinator-E #94 7745505443, 7746664961); unpinned, it stays
  its `dyn` line (`-v` lists it with its type, `dyn-typed`), so the rewrite only clears findings;
- `dyn-cb`: the same, claimed only through a flip pair: inside a precondition's own hypothesis (the
  argument spec of a callback the caller supplies, a package fact's hypothesis) or a fact that holds
  both ways (an equation, an invariant), never directly by the conclusion (`etc/PinCheck.lean`,
  "Direct claims");
- `closure` (**the translate-closure rule**, coordinator-E #94 7757960341 item 2): an entry that a
  body the axiom's classes pin a claimed entry to calls, when that body is translated (not
  `TrustedCode`, not an `opaque`), and that no class of the axiom pins: an instance binding it to
  another body changes the pinned function, so the pin does not fix it. Followed through pinned
  translated bodies, transitively (`etc/PinCheck.lean`, "The translate-closure rule"); `via` names the
  pinned function whose body calls it. Gating since 2026-12-16 (coordinator-E #94 7758430221: the rule
  became gating after the Perennial batch that pinned the high-volume internals, with what was left as
  `closure AXIOM KEY` baseline lines, the baseline only shrinking from there); `CLOSURE_GATING = False`
  makes it a report section again; `--no-closure` leaves it out;
- `trunc`: the walk ran out of fuel (`--fuel`), so the axiom's list may be incomplete; `closure-trunc`, the
  same of the translate-closure walk (while the rule gates).

Not a finding, a report only (no baseline line, not in `--check`): `dyn-closure`, a call through an
interface (the statement walk's `dyn` recognition, the named-interface rule included) inside a translated
body the translate-closure rule follows, with `via`, the pinned function whose body makes it
(coordinator-E #94 7780689502 item 2: measured first, gating decided later). Counted by axiom, by method,
distinct; `-v` lists the rows.

`MethodResolve t m` with `t` a named type that a class of the axiom gives an interface underlying type
(`go.UnderlyingDirectedEq t (InterfaceType …)`, a goose `TypeAssumptions`' `underlying`) is a call
through an interface (`go.InterfaceSemantics.method_interface_ok`): a `dyn` dependency, as for an
interface type written out (coordinator-E #94 7757960341 item 4; `etc/PinCheck.lean`, "Named interface
types"); `--no-uly-iface` turns that off.

Two rules decide more interface methods (coordinator-E, #94 7753516603; `etc/PinCheck.lean`): **G-1**,
a fact `err = interface.mkOk T v` on a `GoInterface` (an error, a stream) is substituted in its scope,
so that it reaches the `GoInterfaceOk` a predicate binds inside (`∃ ei, ⌜err = ok ei⌝ ∗ …`, `∀ ei,
⌜err = ok ei⌝ → …`, a `match`); **G-2**, a method under a method-set guard (`if methodSet T !! m =
some sig then … else …`, `⌜methodSet T !! m = some sig⌝ → …`) is not claimed when a `go.MethodSetIs`
fact of a class the axiom takes says `T`'s method set has no `m`. **G-5** (#94 batch S): an extension's
`ExtSemantics` instance (declared in a `GooseLang.Ext` module: trusted semantics) is not unfolded, as
an abstract semantics binder is not. **G-7** (#94 7777268758, family 2): a hypothesis `S (ok ii)` under
a fact `errors.TreeTypes S Ts` in force on the path (as a type fact must be: not from one disjunct for
another, nor from a sibling wand's left side), `Ts` a list literal, is walked once per `T ∈ Ts` with the
type fact `ii.ty = T`, so G-2/G-3 decide `Is`/`Unwrap` per type. **G-8** (same comment, families 3 and
4b): an interface method inside `Perennial.callerSupplied P` (a value or fact the caller supplies, including
one an axiom's own hypothesis gives and the axiom passes through or uses, #94 7793765791, 7795475032) is
a `cs` finding instead of `dyn`/`dyn-cb`, its baseline line `cs AXIOM .M via PREDICATE` naming the
innermost definition enclosing the marker (`-`: the statement itself), so the tag cannot hide a
producer-side claim; `cs` lines are judged as `dyn` lines (the baseline only shrinks) and listed apart
(`--md`: under `(caller-supplied)`). `--no-treetypes`, `--no-cs` turn them off, for comparison.
`--selftest` runs the gate's own
tests (`etc/pin-tests/PinCheckTests.lean`: rows these rules clear, and the negative cases that must
stay flagged).

A dependency named only negatively in the conclusion (a precondition, typically a package fact inside
`isPkgInit`: `where: "pre"` in the raw output) is assumed by the axiom, not claimed, and not gated.

An axiom with a valid **witness** has no `dyn`/`dyn-cb` finding: a theorem, found whatever its name,
that is the axiom's statement with its `opaque` function bodies (type `val`: `X.impl`, `X.init`; any
other opaque, a predicate, stays as it is) replaced by closed terms, resting only on
Lean's three axioms, whose hypotheses are the axiom's own binders, classes the translation generates,
the framework classes of `witnessFrameworkClasses` (only `go.Semantics`) and specs over translated
bodies, all checked mechanically (`etc/PinCheck.lean`, "Witnesses";
coordinator-E #94 7746664961). Such a witness holds in every instance, so no table choice refutes
the axiom.

**G-6, shared interpretations of sealed opaques** (coordinator-E #94 7761141087, 7763783123): a
witness may also read a non-`val` opaque `c` (a sealed predicate, a registry) as its interpretation, a
definition `c.interp` of `c`'s type (the constant itself; any other replacement is rejected), accepted
only as a unit: in each Lean run, every axiom of the run whose statement names `c` must have a valid
witness (reading `c` as `c.interp`, or keeping `c`), or every witness of the run reading `c` as
`c.interp` is rejected, to a fixpoint (`etc/PinCheck.lean`, "Witnesses"). So a witness can be valid
in one run and not in another (another run has another axiom naming `c`, or not the witness module):
an axiom's witness counts only if it is valid in **every** run that walked the axiom (`findings`
keeps a walk without a valid witness when there is one). The runs' `interpUnit` records (per
interpreted opaque: the axioms naming it with their witnesses, and, informationally, `interpReach`:
those reaching it only through definitions) and `interpBad` (a `c.interp` ignored: not of `c`'s
type) are listed; `--no-unit` (the unit rule off) is for comparison. An interpretation may name only
opaques that are themselves read as interpretations forming units, acyclically (ruling 3 of #94
7776002453; `etc/PinCheck.lean`, `interpDeps`). And (ruling 1) an axiom that reaches an interpreted
opaque `c` only through definitions, in a run where `c`'s interpretation is a unit, must have a valid
witness there (which proves it for every reading of `c`): otherwise it is an `interp-reach AXIOM c`
finding, gated through the baseline like the others (shrink-only).

and classifies the Go function by the pins of the whole environment: `translated` (some package's
`Assumptions` pins it to a translated body), `trusted` (to a `TrustedCode` definition),
`trusted-opaque` (to an `opaque`) or `names-only` (pinned nowhere). For each axiom it also prints
which top-level results reach it (the roots of `.lake/tcb.json` named in `HEADLINE`, and the
collections of `etc/tcb-collections/` whose baseline lists it).

    etc/pin-check.py [--check [--update]] [--json TCB.json] [--raw OUT.jsonl] [--reuse-raw OUT.jsonl]
                     [--md FILE] [--fuel N] [--no-tyeq] [--no-msguard] [--no-witness] [--no-uly-iface]
                     [--no-closure] [--no-extstep] [--witness-any-opaque] [--no-unit] [--no-treetypes]
                     [--no-cs] [-v]
    etc/pin-check.py --selftest

`--seed-interp-reach` adds the current `interp-reach` findings to the baseline and changes nothing else
(for G-6 ruling 1's introduction only; the same guards as `--update`).
`--check` exits 1 when a finding is not in `etc/pin-baseline.txt` or a baseline line is stale (its
finding is gone); `--check --update` removes the stale lines (the baseline only shrinks: a new
finding still fails), and renames a line `unpinned AX T.M` that the named-interface rule turned into
`dyn AX .M` (the same finding, reclassified; listed as `RECLASSIFIED` by `--check`). `--init` writes the baseline from scratch (for the gate's introduction only).
`--md FILE` writes the full list grouped by package. `--raw` keeps the Lean runs' output,
`--reuse-raw` judges a kept output without running Lean. `--no-tyeq` (the walk without type facts)
`--no-msguard` (method-set guards not decided), `--no-witness` (witnesses ignored), `--no-uly-iface`
and `--no-closure` (also with `--reuse-raw`: the kept closure findings dropped), `--no-extstep` (G-5
off: extensions' `ExtSemantics` unfolded) and `--witness-any-opaque` (a witness may replace any opaque,
not only `val` bodies), `--no-unit` (G-6's unit rule off), `--no-treetypes` (G-7 off) and `--no-cs` (G-8
off) show what those rules
change; never with `--check --update`. A valid witness that takes a class its axiom does not is
listed (informational: "a witness takes no class its axiom lacks", #94).

Never builds: the `.olean`s must be up to date (`lake build --no-build` is checked). `$LAKE_OPTS`
is passed to `lake`. `--update` and `--init` write nothing (exit 1) unless `.lake/tcb.json` was
computed on the current, complete build (etc/proof_roots.py's `check_update`), every Lean run
finished, the build did not change under them, a `--reuse-raw` output records that same build (`--raw`
writes a `pinmeta` line), and, when some axiom of the JSON no run walked, the update removes at most
`mass_removal` lines (etcd-grove#91: a run after a failed `lake build` emptied the baseline).
"""
import argparse
import collections
import glob
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402

PROG = "pin-check"
BASELINE = os.path.join(ROOT, "etc", "pin-baseline.txt")
# G-6 labels of interpretations (coordinator-E #94 7776616491 item 3: an interpretation that shows only that its
# unit's axioms are jointly satisfiable, not what the code does, is labelled so in the gate's output):
# `OPAQUE LABEL: REASON` lines, OPAQUE the full name; printed beside the opaque in the G-6 report.
INTERP_LABELS = os.path.join(ROOT, "etc", "pin-interp-labels.txt")
LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound", "sorryAx", "Lean.ofReduceBool",
               "Lean.trustCompiler", "Lean.ofReduceNat"}
# the headline results whose reach the report shows first (by the last component of the root name)
HEADLINE = ["etcd_safe", "etcd_safe_nocrash", "k8s_robust", "k8s_safe_nocrash"]
KINDS = ("unpinned", "hyp", "dyn", "dyn-cb", "cs", "closure", "trunc", "closure-trunc", "interp-reach")
# the interface-method kinds of a dependency the Lean run emits (`cs`: inside `callerSupplied`, G-8)
IFACE = ("dyn", "cs")
# whether the translate-closure rule's findings gate (`closure` lines of the baseline) or are only
# reported (an informational section); see the docstring
CLOSURE_GATING = True


def lean_env():
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    return env


def lean_proc(argv):
    """One group's Lean run, its output streamed to `.lake/pin-runs/<hash>.jsonl` (so that a long
    run's progress can be watched), returned as `subprocess.run` would."""
    d = os.path.join(ROOT, ".lake", "pin-runs")
    os.makedirs(d, exist_ok=True)
    out = os.path.join(d, f"{abs(hash(tuple(argv))) % (1 << 40):x}.jsonl")
    with open(out, "w", encoding="utf-8") as f:
        r = subprocess.run(proof_roots.lake("env", *proof_roots.lean_script("etc/PinCheck.lean"), *argv),
                           cwd=ROOT, env=lean_env(), stdout=f, stderr=subprocess.PIPE,
                           text=True, check=False)
    r.stdout = open(out, encoding="utf-8").read()
    return r


def short(n):
    for p in ("Perennial.EtcdGrove.", "Perennial."):
        if n.startswith(p):
            return n[len(p):]
    return n


def read_tcb(path):
    """The axioms of `.lake/tcb.json`, in order, each once."""
    names, seen = [], set()
    with open(path, encoding="utf-8") as f:
        for line in f:
            if '"t":"axiom"' not in line[:20]:
                continue
            n = json.loads(line)["name"]
            if n not in seen:
                seen.add(n)
                names.append(n)
    return names


def read_tcb_reach(path):
    """Per axiom, the headline roots reaching it (the root lines' `axioms` are indices of their
    group's axiom lines, which may follow them)."""
    reach = collections.defaultdict(set)
    group = []

    def flush():
        ax = {o.get("i"): o["name"] for o in group if o.get("t") == "axiom"}
        for o in group:
            if o.get("t") == "root" and o["name"].rsplit(".", 1)[-1] in HEADLINE:
                for a in o.get("axioms", []):
                    reach[ax.get(a, a) if isinstance(a, int) else a].add(o["name"].rsplit(".", 1)[-1])
        group.clear()
    with open(path, encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            o = json.loads(line)
            if o.get("t") == "group":
                flush()
            elif o.get("t") in ("root", "axiom"):
                group.append(o)
    flush()
    return reach


def collections_reach():
    """Per axiom (short name, as the collections write it), the collections listing it."""
    out = collections.defaultdict(set)
    for p in sorted(glob.glob(os.path.join(ROOT, "etc", "tcb-collections", "*.txt"))):
        c = os.path.basename(p)[:-4]
        for line in open(p, encoding="utf-8"):
            w = line.split()
            if len(w) >= 2 and w[0] == "axiom":
                out[w[1]].add(c)
    return out


def package_of(kind, key):
    """The Go package of a dependency key (`pkg/path.Name[...]`, `*pkg/path.T.M`, `.M`)."""
    if kind == "cs":
        return "(caller-supplied)"
    if kind.startswith("dyn"):
        return "(interface)"
    k = key.lstrip("*").split("[", 1)[0]
    slash = k.rfind("/")
    dot = k.find(".", slash + 1)
    return k[:dot] if dot > 0 else k


USE_WITNESS = True


def category(d, o=None):
    """The finding a dependency of the axiom `o` is (`None`: pinned, or not gated)."""
    if d["pinned"] or d["kind"] in ("dyn-typed", "cs-typed"):
        return None  # `dyn-typed`: a method a type fact fixed (informational; unpinned, it is a `dyn` line)
    w = d.get("where", "concl")
    if w == "concl":
        if d["kind"] not in IFACE:
            return "unpinned"
        if USE_WITNESS and o is not None and o.get("witness"):
            return None  # a valid witness: no table choice refutes the axiom
        if d["kind"] == "cs":
            return "cs"  # G-8: inside `callerSupplied`, judged as a `dyn` row
        return "dyn" if d.get("direct", True) else "dyn-cb"
    if w == "hyp" and d["kind"] not in IFACE:
        return "hyp"
    return None  # a precondition (`pre`), or an interface method named in a hypothesis


def dep_key(d):
    """A dependency's key on its baseline line: a `cs` row's (G-8) names the caller-supplied predicate
    it passes through, `.M via D` (`D`: the innermost definition enclosing the `callerSupplied`
    occurrence; `-`, the statement itself)."""
    if d["kind"] in ("cs", "cs-typed"):
        v = d.get("csVia") or "-"
        return f"{d['key']} via {short(v) if v != '-' else '-'}"
    return d["key"]


def findings(objs):
    """Per axiom name: its `ax` object (the first group's walk that found it), but a walk without a
    valid witness when some group's has none: a witness counts only if it is valid in every run that
    walked the axiom (G-6: a witness reading a sealed opaque as its interpretation is valid only where
    that interpretation is a unit, which depends on the run's axioms)."""
    axs = {}
    for o in objs:
        if o.get("t") != "ax":
            continue
        p = axs.get(o["name"])
        if p is None or (p.get("witness") and not o.get("witness")):
            axs[o["name"]] = o
    return axs


def interp_reach_pairs(objs):
    """G-6's `interp-reach` findings (coordinator-E #94 7776002453 ruling 1): `(axiom, c)` for each
    axiom that, in some run where `c`'s interpretation is a unit (some witness reads `c` as `c.interp`),
    reaches `c` only through definitions and has no valid witness there. Its statement constrains `c`
    without naming it, so the unit is a model only if it holds under the one reading; a valid witness
    of it (found as for any axiom: `c` does not occur in its statement, so the witness keeps it) proves
    it for every reading of `c`."""
    out = set()
    for o in objs:
        if o.get("t") == "interpUnit" and o.get("unit"):
            for x in o.get("interpReach") or []:
                if not x.get("witness"):
                    out.add((x["axiom"], o["opaque"]))
    return out


def interp_records(objs):
    """G-6's records: per interpreted opaque, its `interpUnit` records (one per run that had one),
    and the `interpBad` ones."""
    units, bad = collections.defaultdict(list), {}
    for o in objs:
        if o.get("t") == "interpUnit":
            units[o["opaque"]].append(o)
        elif o.get("t") == "interpBad":
            bad[o["opaque"]] = o["why"]
    return units, bad


def interp_labels():
    """The labels of interpretations (`INTERP_LABELS`): full opaque name -> label text."""
    out = {}
    if os.path.exists(INTERP_LABELS):
        for line in open(INTERP_LABELS):
            line = line.strip()
            if line and not line.startswith("#"):
                c, _, label = line.partition(" ")
                out[c] = label.strip()
    return out


def report_interps(objs, verbose):
    """G-6's report (informational): the interpreted opaques (with their labels, `INTERP_LABELS`),
    whether each is a unit in every run, the axioms reaching one only through definitions, and the
    ignored `c.interp`s."""
    units, bad = interp_records(objs)
    labels = interp_labels()
    if units:
        print(f"\n{PROG}: G-6: {len(units)} sealed opaques read as their interpretation by some witness:")
        for c in sorted(units):
            rs = units[c]
            ok = all(r["unit"] for r in rs)
            lab = f" [{labels[c]}]" if c in labels else ""
            print(f"    {short(c)}{lab}: " + ("a unit in every run" if ok else
                  "NOT a unit: " + "; ".join(sorted({r['why'] for r in rs if not r['unit']}))))
            naming = {(n["axiom"], n["witness"]) for r in rs for n in r["naming"]}
            reach = {(n["axiom"], n["witness"]) for r in rs for n in r["interpReach"]}
            if verbose:
                for a, w in sorted(naming):
                    print(f"        names it: {short(a)}  ({'by ' + short(w) if w else 'no witness'})")
            vc = sorted({(v, tuple(ts)) for r in rs for v, ts in r.get("valConflicts") or []})
            if vc:
                print(f"        `val` opaques its witnesses replace by different terms (not gated): "
                      + "; ".join(f"{short(v)} := {' | '.join(ts)}" for v, ts in vc))
            if reach:
                print(f"        reach it only through definitions ({len(reach)}; without a witness: `interp-reach` findings): "
                      + ", ".join(f"{short(a)} ({'by ' + short(w) if w else 'no witness'})"
                                  for a, w in sorted(reach)[:None if verbose else 10]))
    if bad:
        print(f"\n{PROG}: G-6: {len(bad)} `c.interp` definitions ignored (not an interpretation of `c`):")
        for c in sorted(bad):
            print(f"    {short(c)}: {bad[c]}")


def closure_findings(o):
    """The translate-closure rule's findings of an axiom: the entries its pinned translated bodies
    call that no class of the axiom pins, but those already a finding of the statement itself."""
    direct = {d["key"] for d in o["deps"] if category(d, o)}
    return [c for c in o.get("closure") or [] if c["key"] not in direct]


def finding_lines(axs, closure=None, objs=()):
    """The baseline lines of the findings (the `closure` ones only when they gate; the `interp-reach`
    ones from the runs' `interpUnit` records, `objs`)."""
    closure = CLOSURE_GATING if closure is None else closure
    lines = {f"interp-reach {short(a)} {short(c)}" for a, c in interp_reach_pairs(objs)}
    for n, o in axs.items():
        for d in o["deps"]:
            kind = category(d, o)
            if kind:
                lines.add(f"{kind} {short(n)} {dep_key(d)}")
        if closure:
            for c in closure_findings(o):
                lines.add(f"closure {short(n)} {c['key']}")
            if o.get("closureTrunc"):
                lines.add(f"closure-trunc {short(n)} -")
        if o.get("trunc"):
            lines.add(f"trunc {short(n)} -")
    return lines


def read_baseline(path):
    if not os.path.exists(path):
        return None
    out = set()
    for line in open(path, encoding="utf-8"):
        line = line.split("#", 1)[0].strip()
        if line:
            w = line.split(None, 2)
            out.add(" ".join(w) if len(w) == 3 else line)
    return out


def write_baseline(path, lines):
    head = ("# The pin gate's known findings (etc/pin-check.py --check; etcd-grove#94). One line per\n"
            "# unpinned table entry an axiom depends on: `unpinned|hyp|dyn|dyn-cb|closure AXIOM KEY`, `cs AXIOM .M via PREDICATE`,\n"
            "# or `trunc|closure-trunc AXIOM -`;\n"
            "# `interp-reach AXIOM OPAQUE`: an axiom reaching an interpreted opaque only through definitions, without a witness (G-6).\n"
            "# It only shrinks: `etc/pin-check.py --check --update` removes the lines whose finding is gone.\n")
    order = {k: i for i, k in enumerate(KINDS)}
    with open(path, "w", encoding="utf-8") as f:
        f.write(head)
        for l in sorted(lines, key=lambda l: (l.split()[1], order.get(l.split()[0], 9), l)):
            f.write(l + "\n")


def mass_removal(nbase):
    """How many baseline lines one `--update` may remove when some axiom of the JSON was walked by
    no Lean run (`absent`): more needs every axiom walked (etcd-grove#91). A real proof change has
    removed 430 of 726 lines at once (a pin bump), so the bound is only for that case."""
    return max(50, nbase // 10)


def reach_of(n, reach, colls):
    return sorted(reach.get(n, ())), sorted(colls.get(short(n), ()))


def report(axs, reach, colls, verbose):
    bad = {n: o for n, o in axs.items()
           if any(category(d, o) for d in o["deps"]) or o.get("trunc")}
    print(f"{PROG}: {len(axs)} axioms walked; {len(bad)} with an unpinned dependency\n")
    print("axiom | unpinned (kind impl key) | headline results | collections")
    for n in sorted(bad, key=lambda n: (-len(reach.get(n, ())), short(n))):
        o = bad[n]
        h, c = reach_of(n, reach, colls)
        ds = [d for d in o["deps"] if category(d, o)]
        print(f"{short(n)} | " + "; ".join(
            f"{category(d, o)} {d['impl']} {dep_key(d)}" + (f" (via {short(d['via'])})" if verbose else "")
            for d in ds) + (" ; TRUNC" if o.get("trunc") else "")
              + f" | {','.join(h) or '-'} | {len(c)}" + (f" ({','.join(c)})" if verbose else ""))
    wit = sorted(n for n, o in axs.items() if o.get("witness")
                 and any(d["kind"] in IFACE and not d["pinned"] and d.get("where") == "concl"
                         for d in o["deps"]))
    if wit:
        print(f"\n{PROG}: {len(wit)} axioms whose interface-method findings a valid witness clears:")
        for n in wit:
            print(f"    {short(n)}  by {short(axs[n]['witness'])}"
                  + (f"  ({', '.join(f'{short(c)} := {v}' for c, v in axs[n].get('witnessSubst') or [])})"
                     if verbose else ""))
    extra = sorted(n for n, o in axs.items() if o.get("witness") and o.get("witnessExtraClasses"))
    if extra:
        print(f"\n{PROG}: {len(extra)} valid witnesses take a class their axiom does not (informational):")
        for n in extra:
            print(f"    {short(n)}  by {short(axs[n]['witness'])}: "
                  + ", ".join(short(c) for c in axs[n]["witnessExtraClasses"]))
    nowit = sorted(n for n, o in axs.items() if o.get("opaqueVals") and not o.get("witness"))
    if nowit:
        print(f"\n{PROG}: {len(nowit)} axioms name an `opaque` body but have no valid witness "
              "(informational):")
        for n in nowit:
            print(f"    {short(n)}  ({', '.join(short(x) for x in axs[n]['opaqueVals'])})")
    report_closure(axs, verbose)
    report_dyn_closure(axs, verbose)
    if verbose:
        typed = [(n, d) for n, o in sorted(axs.items()) for d in o["deps"]
                 if d["kind"] in ("dyn-typed", "cs-typed") and not d["pinned"] and d.get("where") == "concl"]
        if typed:
            print(f"\n{PROG}: interface methods a type fact fixes, unpinned (their `dyn`/`cs` lines):")
            for n, d in typed:
                print(f"    {short(n)}: {dep_key(d)} ({d['impl']}{'' if d.get('direct') else ', through a callback'})")
        rej = [(n, w, why) for n, o in sorted(axs.items()) if not o.get("witness")
               for w, why in o.get("witnessRejected") or []]
        if rej:
            print(f"\n{PROG}: witness candidates rejected:")
            for n, w, why in rej:
                print(f"    {short(n)}: {short(w)}: {why}")


def report_closure(axs, verbose):
    """The translate-closure rule's findings: gating (`closure` lines) or informational."""
    rows = [(n, c) for n, o in sorted(axs.items()) for c in closure_findings(o)]
    tr = sorted(short(n) for n, o in axs.items() if o.get("closureTrunc"))
    if not rows and not tr:
        return
    per_ax = collections.Counter(short(n) for n, _ in rows)
    per_key = collections.Counter(c["key"] for _, c in rows)
    per_impl = collections.Counter(c["impl"] for _, c in rows)
    print(f"\n{PROG}: translate-closure rule ({'gating' if CLOSURE_GATING else 'informational'}): "
          f"{len(rows)} entries on {len(per_ax)} axioms that a translated body pinned by the axiom's "
          f"classes calls, pinned by none of them ({', '.join(f'{k} {i}' for i, k in per_impl.most_common())}; "
          f"{len(per_key)} distinct entries)")
    lim = None if verbose else 15
    print("  by axiom:")
    for a, k in per_ax.most_common(lim):
        print(f"    {k:5d}  {a}")
    print("  by entry (axioms):")
    for e, k in per_key.most_common(lim):
        print(f"    {k:5d}  {e}")
    if verbose:
        print("  rows (axiom: entry, impl, via):")
        for n, c in rows:
            print(f"    {short(n)}: {c['key']} ({c['impl']}, via {c['via']})")
    if tr:
        print(f"  truncated (--fuel, or more than the body limit): {', '.join(tr)}")


def report_dyn_closure(axs, verbose):
    """Interface calls inside the pinned translated bodies the translate-closure rule follows
    (`dynClosure`): a report, not a finding (coordinator-E #94 7780689502 item 2)."""
    rows = [(short(n), d["key"], d["via"]) for n, o in sorted(axs.items()) for d in o.get("dynClosure") or []]
    if not rows:
        return
    per_ax = collections.Counter(a for a, _, _ in rows)
    per_m = collections.Counter(m for _, m, _ in rows)
    pairs = {(m, v) for _, m, v in rows}
    print(f"\n{PROG}: dyn-closure (informational, not gating): {len(rows)} interface calls (method, via) on "
          f"{len(per_ax)} axioms inside the translated bodies their classes pin; {len(per_m)} distinct methods, "
          f"{len(pairs)} distinct (method, via)")
    lim = None if verbose else 15
    print("  by axiom:")
    for a, k in per_ax.most_common(lim):
        print(f"    {k:5d}  {a}")
    print("  by method (axioms x callers):")
    for m, k in per_m.most_common(lim):
        print(f"    {k:5d}  {m}")
    if verbose:
        print("  rows (axiom: method, via):")
        for a, m, v in rows:
            print(f"    {a}: {m} (via {v})")


def write_md(path, axs, reach, colls):
    """The full list, grouped by the package of the unpinned function."""
    by_pkg = collections.defaultdict(lambda: collections.defaultdict(set))
    impls = {}
    for n, o in axs.items():
        for d in o["deps"]:
            kind = category(d, o)
            if not kind:
                continue
            p = package_of(d["kind"], d["key"])
            by_pkg[p][n].add((kind, dep_key(d), d["impl"]))
            impls[(d["kind"], d["key"])] = d["impl"]

    def pkg_reach(p):
        h = set()
        for n in by_pkg[p]:
            h |= reach.get(n, set())
        return h
    order = sorted(by_pkg, key=lambda p: (-len(pkg_reach(p)), "etcd_safe" not in pkg_reach(p),
                                          "k8s_robust" not in pkg_reach(p), p))
    with open(path, "w", encoding="utf-8") as f:
        tot_ax = len({n for p in by_pkg for n in by_pkg[p]})
        cnt = collections.Counter(k for p in by_pkg for n in by_pkg[p] for (k, _, _) in by_pkg[p][n])
        f.write(f"# Unpinned table entries of the trust base (etc/pin-check.py, etcd-grove#94)\n\n"
                f"{len(axs)} axioms walked; {tot_ax} with an unpinned dependency; "
                f"{len(by_pkg)} packages; findings: "
                + ", ".join(f"{cnt[k]} {k}" for k in KINDS if cnt[k]) + ".\n\n"
                "Kinds: `unpinned` (named in the conclusion, no `FuncUnfold`/`MethodUnfold` in a class "
                "the axiom takes), `hyp` (only in an explicit hypothesis), `dyn` (an interface method "
                "the conclusion claims directly), `dyn-cb` (one claimed only through a callback's or "
                "a precondition's own hypothesis), `cs` (an interface method of a value the caller "
                "supplied, inside `callerSupplied`: listed apart, under `(caller-supplied)`, with the "
                "predicate it passes through). "
                "Impl: how the function is translated anywhere in the environment.\n\n")
        f.write("| package | axioms | entries | impl | headline results |\n|---|---|---|---|---|\n")
        for p in order:
            ents = {(k, key, i) for n in by_pkg[p] for (k, key, i) in by_pkg[p][n]}
            iset = sorted({i for (_, _, i) in ents})
            f.write(f"| `{p}` | {len(by_pkg[p])} | {len({key for (_, key, _) in ents})} | "
                    f"{', '.join(iset)} | {', '.join(sorted(pkg_reach(p))) or '-'} |\n")
        for p in order:
            f.write(f"\n## `{p}`\n\nheadline: {', '.join(sorted(pkg_reach(p))) or '-'}\n\n")
            f.write("| axiom | kind | entry | impl | headline | collections |\n|---|---|---|---|---|---|\n")
            for n in sorted(by_pkg[p], key=short):
                h, c = reach_of(n, reach, colls)
                for (k, key, i) in sorted(by_pkg[p][n]):
                    f.write(f"| `{short(n)}` | {k} | `{key}` | {i} | {', '.join(h) or '-'} | {len(c)} |\n")
        tr = sorted(short(n) for n, o in axs.items() if o.get("trunc"))
        if tr:
            f.write("\n## Truncated walks\n\n" + "".join(f"- `{n}`\n" for n in tr))
        nowit = sorted(n for n, o in axs.items() if o.get("opaqueVals") and not o.get("witness"))
        if nowit:
            f.write("\n## Axioms over an `opaque` body without a valid witness\n\n"
                    + "".join(f"- `{short(n)}` ({', '.join(short(x) for x in axs[n]['opaqueVals'])})\n"
                              for n in nowit))


TESTS = os.path.join("etc", "pin-tests", "PinCheckTests.lean")
# G-6's selftest expectations: the reason a test's witness is rejected for (a substring); per
# interpreted opaque, whether it is a unit and the axioms reaching it only through definitions; the
# opaques whose `c.interp` is ignored
G6_WANT_REJECT = {
    "flag_Error_g6u_a": "g6Q's interpretation is not a unit: ",
    "flag_Error_g6_other": "replaced by a term other than its interpretation",
    "flag_Error_g6_badty": "is no interpretation of it",
    "flag_Error_g6_none": "replaces opaques that are not function bodies",
    "flag_Error_g6u_fix1": "g6U's interpretation is not a unit: ",
    "flag_Error_g6u_fix2": "g6V's interpretation is not a unit: ",
    "flag_Error_g6u_dep": "g6W.interp names the opaque Perennial.PinTest.g6X, which has no accepted interpretation",
    "flag_Error_g6u_depdef": "g6W2.interp names the opaque Perennial.PinTest.g6X, which has no accepted interpretation",
    # (one of the cycle is banned as cyclic, the other then for naming a banned opaque)
    "flag_Error_g6u_cyc1": "g6C",
    "flag_Error_g6u_cyc2": "g6C",
}
G6_WANT_CYCLIC = ["flag_Error_g6u_cyc1", "flag_Error_g6u_cyc2"]
G6_WANT_UNIT = {
    "g6P": (True, ["clear_g6_reachw", "ireach_g6_hide", "ireach_g6_reach"]),
    "g6Q": (False, []),
    "g6U": (False, []),
    "g6V": (False, []),
    "g6Y": (True, []),
    "g6Z": (True, []),
    "g6Reg": (True, []),
}
G6_WANT_BAD = ["g6S"]
# G-8's selftest expectations: the predicate a `cs_*` test's row names (its baseline key's `via` part)
CS_WANT_VIA = {
    "cs_Error_g8_untyped": "PinTest.passOn",
    "cs_Error_g8_stmt": "-",
    "cs_Error_g8_nested": "PinTest.passOn",
    "cs_Error_g8_typedunpinned": "PinTest.passOn",
}


def selftest():
    """The gate's own tests: every axiom of `etc/pin-tests/PinCheckTests.lean` named `clear_*` has no
    finding, every `flag_<M>_*` a `dyn`/`dyn-cb` finding for `.M`, every `unpin_*` an `unpinned` one
    and no `dyn`, every `closure_*` a `closure` one (the translate-closure rule's findings count here,
    gating or not), every `dyncl_<M>_*` no finding and a `dyn-closure` entry for `.M` (none for a
    `clear_cl_*` or `closure_*`). And the controls, which show the tests are not vacuous: with the rule off
    (`clear_g1_*`: `--no-tyeq`; `clear_g2_*`, `clear_g3_*`: `--no-msguard`) each has a `dyn`/`dyn-cb` finding, and
    `clear_g1_*` also with `--no-subst` (G-1's substitution alone off: the type-fact rule before it
    does not clear them); `flag_<M>_ul_*` with `--no-uly-iface` an `unpinned` finding and no `dyn`;
    `closure_*` with `--no-closure` no finding; `clear_g5_*` with `--no-extstep` an `unpinned` finding;
    `clear_w3_*` a `dyn`/`dyn-cb` finding when witnesses are ignored; `flag_*_w3_*` with
    `--witness-any-opaque` no finding (its witness, which replaces an opaque predicate, is what the
    val-only restriction rejects); `flag_*_g6u_*` with `--no-unit` no finding (G-6: rejected by the
    unit rule alone); `clear_g7_*` with `--no-treetypes` a `dyn`/`dyn-cb` finding; every `cs_<M>_*` a
    `cs` finding for `.M` and no `dyn`, its line naming the predicate of `CS_WANT_VIA`, and with `--no-cs`
    a `dyn`/`dyn-cb` finding for `.M` and no `cs`. And `G6_WANT`: the reasons G-6's negative tests are rejected for, and its
    `interpUnit`/`interpBad` records."""
    def run(*flags):
        r = subprocess.run(proof_roots.lake("env", *proof_roots.lean_script("etc/PinCheck.lean"),
                                            f"--test={TESTS}", *flags),
                           cwd=ROOT, env=lean_env(), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           text=True, check=False)
        if r.returncode != 0:
            sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
            sys.exit(f"{PROG}: selftest: etc/PinCheck.lean exited {r.returncode}")
        objs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
        axs = findings(objs)
        out, nowit, dyncl = {}, {}, {}
        run.objs, run.axs, run.dyncl = objs, axs, dyncl
        for name, o in axs.items():
            rows = [(category(d, o), d["key"]) for d in o["deps"] if category(d, o)]
            rows += [("cs-line", dep_key(d)) for d in o["deps"] if category(d, o) == "cs"]
            rows += [("closure", c["key"]) for c in closure_findings(o)]
            dyncl[name.rsplit(".", 1)[-1]] = [d["key"] for d in o.get("dynClosure") or []]
            if o.get("trunc") or o.get("closureTrunc"):
                rows.append(("trunc", "-"))
            out[name.rsplit(".", 1)[-1]] = rows
            nowit[name.rsplit(".", 1)[-1]] = [(category(d), d["key"]) for d in o["deps"] if category(d)]
        for a, c in interp_reach_pairs(objs):
            out.setdefault(a.rsplit(".", 1)[-1], []).append(("interp-reach", c.rsplit(".", 1)[-1]))
        return out, nowit
    res, nowit = run()
    dyncl0 = run.dyncl
    bad, n = [], 0
    # G-6: the rejection reasons, and the unit records
    last_ax = {k.rsplit(".", 1)[-1]: o for k, o in run.axs.items()}
    for last, want in G6_WANT_REJECT.items():
        n += 1
        o = last_ax.get(last)
        whys = [w for _, w in (o or {}).get("witnessRejected") or []]
        if o is None or not any(want in w for w in whys):
            bad.append(f"{last}: expected its witness rejected for '{want}', got {whys}")
    n += 1
    cyc = [w for t in G6_WANT_CYCLIC for _, w in (last_ax.get(t) or {}).get("witnessRejected") or []]
    if not any("reading is cyclic" in w for w in cyc):
        bad.append(f"{G6_WANT_CYCLIC}: expected one rejected as cyclic, got {cyc}")
    units, ibad = interp_records(run.objs)
    units = {c.rsplit(".", 1)[-1]: rs for c, rs in units.items()}
    ibad = {c.rsplit(".", 1)[-1] for c in ibad}
    for c, (unit, reach) in G6_WANT_UNIT.items():
        n += 1
        rs = units.get(c)
        got = None if not rs else (rs[0]["unit"], sorted(x["axiom"].rsplit(".", 1)[-1] for x in rs[0]["interpReach"]))
        if got != (unit, reach):
            bad.append(f"interpUnit {c}: expected (unit, interpReach) {(unit, reach)}, got {got}")
    for c in G6_WANT_BAD:
        n += 1
        if c not in ibad:
            bad.append(f"interpBad {c}: expected, got {sorted(ibad)}")
    for last, rows in sorted(res.items()):
        if last.startswith("clear_"):
            n += 1
            if rows:
                bad.append(f"{last}: expected no finding, got {rows}")
        elif last.startswith("flag_"):
            n += 1
            m = "." + last.split("_")[1]
            if not any(k in ("dyn", "dyn-cb") and key == m for k, key in rows):
                bad.append(f"{last}: expected a dyn finding {m}, got {rows}")
        elif last.startswith("unpin_"):
            n += 1
            if not any(k == "unpinned" for k, _ in rows) or any(k.startswith("dyn") for k, _ in rows):
                bad.append(f"{last}: expected an unpinned finding and no dyn, got {rows}")
        elif last.startswith("closure_"):
            n += 1
            if not any(k == "closure" for k, _ in rows):
                bad.append(f"{last}: expected a closure finding, got {rows}")
        elif last.startswith("dyncl_"):
            n += 1
            m = "." + last.split("_")[1]
            dc = dyncl0.get(last, [])
            if rows or not any(k.endswith(m) for k in dc):
                bad.append(f"{last}: expected no finding and a dyn-closure entry {m}, got {rows}, dyn-closure {dc}")
        if last.startswith(("clear_cl_", "closure_")):
            n += 1
            if dyncl0.get(last):
                bad.append(f"{last}: expected no dyn-closure entry, got {dyncl0[last]}")
        elif last.startswith("ireach_"):
            n += 1
            if not any(k == "interp-reach" for k, _ in rows):
                bad.append(f"{last}: expected an interp-reach finding, got {rows}")
        elif last.startswith("cs_"):
            n += 1
            m = "." + last.split("_")[1]
            if not any(k == "cs" and key == m for k, key in rows) or any(k in ("dyn", "dyn-cb") for k, _ in rows):
                bad.append(f"{last}: expected a cs finding {m} and no dyn, got {rows}")
            if last in CS_WANT_VIA:
                n += 1
                want = f"{m} via {CS_WANT_VIA[last]}"
                if not any(k == "cs-line" and key == want for k, key in rows):
                    bad.append(f"{last}: expected the cs line key '{want}', got {rows}")
    for last in CS_WANT_VIA:
        if last not in res:
            n += 1
            bad.append(f"{last}: missing from {TESTS}")
    for last, rows in sorted(nowit.items()):
        if last.startswith("clear_w3_"):
            n += 1
            if not any(k in ("dyn", "dyn-cb") for k, _ in rows):
                bad.append(f"{last} without its witness (control): expected a dyn finding, got {rows}")
    for rule, flag in (("g1", "--no-tyeq"), ("g1", "--no-subst"), ("g2", "--no-msguard"), ("g3", "--no-msguard"),
                       ("g5", "--no-extstep"), ("g7", "--no-treetypes")):
        ctl, _ = run(flag)
        want = ("unpinned",) if rule == "g5" else ("dyn", "dyn-cb")
        for last, rows in sorted(ctl.items()):
            if last.startswith(f"clear_{rule}_"):
                n += 1
                if not any(k in want for k, _ in rows):
                    bad.append(f"{last} with {flag} (control): expected a {'/'.join(want)} finding, got {rows}")
    ctl, _ = run("--witness-any-opaque")
    for last, rows in sorted(ctl.items()):
        if last.startswith("flag_") and "_w3_" in last:
            n += 1
            if rows:
                bad.append(f"{last} with --witness-any-opaque (control): expected no finding, got {rows}")
    ctl, _ = run("--no-unit")
    for last, rows in sorted(ctl.items()):
        if last.startswith("flag_") and "_g6u_" in last:
            n += 1
            if rows:
                bad.append(f"{last} with --no-unit (control): expected no finding, got {rows}")
    ctl, _ = run("--no-uly-iface")
    for last, rows in sorted(ctl.items()):
        if last.startswith("flag_") and "_ul_" in last:
            n += 1
            if not any(k == "unpinned" for k, _ in rows) or any(k.startswith("dyn") for k, _ in rows):
                bad.append(f"{last} with --no-uly-iface (control): expected an unpinned finding and no dyn, got {rows}")
    ctl, _ = run("--no-closure")
    for last, rows in sorted(ctl.items()):
        if last.startswith("closure_"):
            n += 1
            if rows:
                bad.append(f"{last} with --no-closure (control): expected no finding, got {rows}")
    ctl, _ = run("--no-cs")
    for last, rows in sorted(ctl.items()):
        if last.startswith("cs_"):
            n += 1
            m = "." + last.split("_")[1]
            if not any(k in ("dyn", "dyn-cb") and key == m for k, key in rows) or any(k == "cs" for k, _ in rows):
                bad.append(f"{last} with --no-cs (control): expected a dyn finding {m} and no cs, got {rows}")
    if n == 0:
        sys.exit(f"{PROG}: selftest: no tests found in {TESTS}")
    for b in bad:
        print(f"    FAIL {b}")
    print(f"{PROG}: selftest: {n - len(bad)}/{n} passed")
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", default=os.path.join(ROOT, ".lake", "tcb.json"))
    ap.add_argument("--raw")
    ap.add_argument("--reuse-raw")
    ap.add_argument("--baseline", default=BASELINE)
    ap.add_argument("--fuel", type=int)
    ap.add_argument("--md")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--update", action="store_true")
    ap.add_argument("--init", action="store_true")
    ap.add_argument("--seed-interp-reach", action="store_true")
    ap.add_argument("--no-tyeq", action="store_true")
    ap.add_argument("--no-witness", action="store_true")
    ap.add_argument("--no-msguard", action="store_true")
    ap.add_argument("--no-uly-iface", action="store_true")
    ap.add_argument("--no-closure", action="store_true")
    ap.add_argument("--no-extstep", action="store_true")
    ap.add_argument("--witness-any-opaque", action="store_true")
    ap.add_argument("--no-unit", action="store_true")
    ap.add_argument("--no-treetypes", action="store_true")
    ap.add_argument("--no-cs", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    global USE_WITNESS
    USE_WITNESS = not a.no_witness
    if (a.no_tyeq or a.no_witness or a.no_msguard or a.no_uly_iface or a.no_closure or a.no_extstep
            or a.witness_any_opaque or a.no_unit or a.no_treetypes or a.no_cs) and (a.update or a.init):
        sys.exit(f"{PROG}: --no-tyeq/--no-msguard/--no-witness/--no-uly-iface/--no-closure/--no-extstep/"
                 "--witness-any-opaque/--no-unit/--no-treetypes/--no-cs are for "
                 "comparison, not for writing the baseline")
    if not os.path.exists(a.json):
        sys.exit(f"{PROG}: no {os.path.relpath(a.json)}: run etc/tcb-report.py first")
    writes = a.update or a.init or a.seed_interp_reach
    if writes:
        # no baseline from a broken or partial build, nor from a `.lake/tcb.json` of another build
        # (etc/proof_roots.py's `check_update`; etcd-grove#91, 2026-12-16: a run after a failed
        # `lake build` emptied the baseline)
        proof_roots.check_update(PROG, a.json, lean_env(), what=os.path.relpath(a.baseline))
    names = read_tcb(a.json)
    names = [n for n in names if n not in LEAN_AXIOMS]
    reach = read_tcb_reach(a.json)
    colls = collections_reach()
    nruns = None  # the Lean runs (groups of root modules) the output must have finished
    if a.reuse_raw:
        objs = [json.loads(l) for l in open(a.reuse_raw, encoding="utf-8") if l.startswith("{")]
        pm = next((o for o in objs if o.get("t") == "pinmeta"), None)
        if writes:
            build = proof_roots.json_meta(a.json)["build"]
            if pm is None or pm.get("build") != build:
                sys.exit(f"{PROG}: refusing to write {os.path.relpath(a.baseline)}: {a.reuse_raw} "
                         + ("records no build" if pm is None else "is of another build than "
                            f"{os.path.relpath(a.json)}") + "; rerun without --reuse-raw")
            nruns = pm.get("runs")
    else:
        proof_roots.check_built_once(PROG, lean_env())
        build = proof_roots.build_fingerprint()
        extra = ([f"--fuel={a.fuel}"] if a.fuel is not None else []) + (["--no-tyeq"] if a.no_tyeq else []) \
            + (["--no-msguard"] if a.no_msguard else []) + (["--no-uly-iface"] if a.no_uly_iface else []) \
            + (["--no-closure"] if a.no_closure else []) + (["--no-extstep"] if a.no_extstep else []) \
            + (["--witness-any-opaque"] if a.witness_any_opaque else []) + (["--no-unit"] if a.no_unit else []) \
            + (["--no-treetypes"] if a.no_treetypes else []) + (["--no-cs"] if a.no_cs else [])
        with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False,
                                         dir=os.environ.get("TMPDIR")) as nf:
            nf.write("\n".join(names) + "\n")
            nfile = nf.name
        objs = []
        raw = open(a.raw, "w", encoding="utf-8") if a.raw else None
        try:
            argvs = [[f"--axioms={nfile}", *extra, *mods] for mods in proof_roots.lean_runs()]
            nruns = len(argvs)
            if raw:  # the build it was computed on, for `--reuse-raw` with `--update`
                raw.write(json.dumps({"t": "pinmeta", "build": build, "runs": nruns}) + "\n")
            for argv, r in zip(argvs, proof_roots.run_groups(lean_proc, argvs)):
                if raw:
                    raw.write(r.stdout)
                if r.returncode != 0:
                    sys.stderr.write(r.stderr[-4000:])
                    sys.exit(f"{PROG}: etc/PinCheck.lean exited {r.returncode}")
                objs += [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
        finally:
            os.unlink(nfile)
            if raw:
                raw.close()
        if writes and proof_roots.build_fingerprint() != build:
            sys.exit(f"{PROG}: refusing to write {os.path.relpath(a.baseline)}: the build changed "
                     "during the Lean runs; rerun")
    if writes:
        # every Lean run finished (its `done` line): a run cut short lists fewer axioms
        done = sum(1 for o in objs if o.get("t") == "done")
        if nruns is None or done != nruns:
            sys.exit(f"{PROG}: refusing to write {os.path.relpath(a.baseline)}: {done} of "
                     f"{nruns if nruns is not None else '?'} Lean runs finished")
    if a.no_closure:
        for o in objs:
            o.pop("closure", None)
            o.pop("closureTrunc", None)
            o.pop("dynClosure", None)
    axs = findings(objs)
    absent = [n for n in names if n not in axs]
    report(axs, reach, colls, a.v)
    report_interps(objs, a.v)
    if absent:
        print(f"\n{PROG}: {len(absent)} axioms of {os.path.relpath(a.json)} absent from the imported "
              "environments: " + ", ".join(short(n) for n in absent[:20]))
    if a.md:
        write_md(a.md, axs, reach, colls)
        print(f"{PROG}: wrote {a.md}")
    cur = finding_lines(axs, objs=objs)
    if a.seed_interp_reach:
        # G-6 ruling 1's introduction: the known `interp-reach` findings added, nothing else changed
        base = read_baseline(a.baseline) or set()
        add = sorted(l for l in cur if l.startswith("interp-reach ") and l not in base)
        write_baseline(a.baseline, base | set(add))
        for l in add:
            print(f"    ADDED {l}")
        print(f"{PROG}: added {len(add)} interp-reach line(s) to {os.path.relpath(a.baseline)}")
        return 0
    if a.init:
        write_baseline(a.baseline, cur)
        print(f"{PROG}: wrote {len(cur)} lines to {os.path.relpath(a.baseline)}")
        return 0
    if not a.check:
        return 0
    base = read_baseline(a.baseline) or set()
    new, stale = sorted(cur - base), sorted(base - cur)
    if absent:
        # an absent axiom's baseline lines are neither confirmed nor stale
        ab = {short(n) for n in absent}
        stale = [l for l in stale if l.split()[1] not in ab]
    # a row the named-interface rule reclassified: `unpinned AX T.M` is now `dyn AX .M` (the dep's
    # `ulyType` T); `--update` renames the line (the same finding, a new kind: no new row)
    renames = []
    for n, o in axs.items():
        for d in o["deps"]:
            if d.get("ulyType") and category(d, o) in ("dyn", "dyn-cb"):
                old = f"unpinned {short(n)} {d['ulyType']}{d['key']}"
                newl = f"{category(d, o)} {short(n)} {d['key']}"
                if old in stale and newl in new:
                    renames.append((old, newl))
    if a.update and stale and len(stale) > mass_removal(len(base)) and absent:
        # many rows at once, with axioms of the JSON no run walked: refuse (etcd-grove#91)
        sys.exit(f"{PROG}: refusing to remove {len(stale)} of {len(base)} baseline lines while "
                 f"{len(absent)} axioms of {os.path.relpath(a.json)} were walked by no run; "
                 "rebuild, rerun etc/tcb-report.py, then the update")
    if a.update and renames:
        base = (base - {o for o, _ in renames}) | {l for _, l in renames}
        write_baseline(a.baseline, base)
        for o, l in renames:
            print(f"    RENAMED {o} -> {l}")
        print(f"{PROG}: renamed {len(renames)} baseline line(s) the named-interface rule reclassified")
        new = [l for l in new if l not in {l for _, l in renames}]
        stale = [l for l in stale if l not in {o for o, _ in renames}]
    elif renames:
        for o, l in renames:
            print(f"    RECLASSIFIED {o} -> {l} (rerun with --check --update)")
    if a.update and stale:
        write_baseline(a.baseline, base - set(stale))
        print(f"{PROG}: removed {len(stale)} stale lines from {os.path.relpath(a.baseline)}")
        stale = []
    for l in new:
        print(f"    NEW {l}")
    for l in stale:
        print(f"    STALE {l}")
    if new or stale:
        print(f"\n{PROG}: FAILED: {len(new)} new finding(s)"
              + (f", {len(stale)} stale baseline line(s) (rerun with --check --update)" if stale else ""))
        return 1
    print(f"\n{PROG}: ok ({len(cur)} known findings, {len(axs)} axioms walked)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
