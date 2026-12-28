#!/usr/bin/env python3
"""Which axioms mention a definition, and at which sign (the claim-side review of a change to a definition's text).

    etc/polwalk.py TARGET...                 every axiom of the repository
    etc/polwalk.py --ax NAME [--ax NAME] TARGET...     these axioms only
    etc/polwalk.py --selftest                the toys of etc/polwalk-selftest/Selftest.lean

A target or axiom is a name or its last components (`kvInv`, `Tracer.Start.implOk`); each must exist. For every axiom that
reaches a target, prints the target with its signs:

    +       the axiom claims it (a postcondition): a stronger text claims more
    -       the axiom receives it (a precondition): a weaker text claims more
    ±inv-   it is in the body of an invariant (or lock) the axiom receives: opening it gives the body and owes it, so both
            directions matter. The question for the reviewer: does the axiom open it, and restore it?
    ±inv+   the same, of an invariant the axiom provides

and a shortest path (`-v`: also what mentions the target directly). The last section lists the axioms with a `±inv` sign, the
ones that need the question. A sign says how the statement uses the definition, not that the axiom is wrong.
`etc/PolWalk.lean` has the rules and what the walk does not see.

Imports the root modules (`Link`, `Results`), as `etc/tcb-report.py` does, one Lean run per group of parts, so it sees the
axioms the results rest on. It never builds: run `lake build` first. `-o FILE` keeps the raw JSON lines; `--no-inv` turns the
invariant rule off (a mutation check of the self-test, which must then fail). `$TCB_JOBS` runs at once (default 2).

It replaces the walk `PolReach.lean` (deleted 2026-12-28), which counted an invariant's body at the invariant's sign and gave the
hypothesis `H` of an `iprop(∀ (_ : H), P)` the sign of the place instead of flipping it.
"""
import argparse, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402

PROG = "polwalk"
SELFTEST = "etc/polwalk-selftest/Selftest.lean"
SELFTEST_MODULES = ["Perennial.Proof.sync.RWMutexGuard", "Perennial.Proof.ProofPrelude",
                    "Iris.Instances.Lib.CInvariants", "Iris.Instances.Lib.NaInvariants"]
ORDER = ["+", "-", "±inv-", "±inv+"]


def lean(argv):
    import subprocess
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", ""))
    r = subprocess.run(proof_roots.lake("env", *proof_roots.lean_script("etc/PolWalk.lean", env), *argv), cwd=ROOT, env=env,
                       capture_output=True, text=True, check=False)
    out = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    if r.returncode or not out or out[-1]["t"] != "done":
        sys.exit(f"{PROG}: etc/PolWalk.lean exited {r.returncode} without finishing\n{(r.stdout if not out else '')[-3000:]}{r.stderr[-3000:]}")
    return out


def short(n):
    return n.replace("Perennial.EtcdGrove.", "").replace("Perennial.", "")


def signs(hits):
    return sorted({h["sign"] for h in hits}, key=ORDER.index)


def selftest(extra):
    objs = lean([f"--selftest={SELFTEST}", "--tg=PolwalkSelftest.stT", *extra, *SELFTEST_MODULES])
    fails = 0
    for o in objs:
        if o["t"] == "elab-error":
            print(f"  FAIL elaboration: {o['msg'][:400]}"); fails += 1
    got = {o["name"].split(".")[-1]: signs(o["hits"]) for o in objs if o["t"] == "ax"}
    with open(os.path.join(ROOT, SELFTEST), encoding="utf-8") as f:
        src = f.read()
    want = {m[1]: sorted(m[2].split(), key=ORDER.index) for m in re.finditer(r"^-- expect: (\S+) (.*)$", src, re.M)}
    for n in sorted(set(re.findall(r"^axiom (st_\w+)", src, re.M)) | want.keys()):
        ok = n in want and got.get(n) == want[n]
        fails += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} {n:18} {' '.join(got.get(n, ['not walked']))}"
              + ("" if ok else f"   (expected {' '.join(want.get(n, ['an expect line']))})"))
    print(f"{PROG} selftest: {len(want)} cases, {fails} failure(s)")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("targets", nargs="*")
    ap.add_argument("--ax", action="append", default=[])
    ap.add_argument("-v", action="store_true")
    ap.add_argument("-o")
    ap.add_argument("--no-inv", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    extra = ["--no-inv"] if a.no_inv else []
    if a.selftest:
        return selftest(extra)
    if not a.targets:
        ap.error("no target")
    proof_roots.check_built(PROG, dict(os.environ))
    args = [f"--ax={x}" for x in a.ax] + [f"--tg={x}" for x in a.targets] + extra
    runs = proof_roots.run_groups(lambda ms: lean([*args, *ms]), proof_roots.lean_runs())
    if a.o:
        with open(a.o, "w", encoding="utf-8") as f:
            f.writelines(json.dumps(o, ensure_ascii=False) + "\n" for r in runs for o in r)
    axs, found = {}, set()
    for r in runs:
        for o in r:
            if o["t"] == "names":
                found |= set(o["targets"])
            elif o["t"] == "ax":            # an axiom several groups import: the same statement, over each group's parts
                hs = axs.setdefault(o["name"], [])
                hs += [h for h in o["hits"] if (h["tg"], h["sign"]) not in {(k["tg"], k["sign"]) for k in hs}]
    ends = lambda n, x: ("." + n).endswith("." + x)
    missing = [x for x in a.targets if not any(ends(n, x) for n in found)] + \
              [x for x in a.ax if not any(ends(n, x) for n in axs)]
    if missing:
        sys.exit(f"{PROG}: no such definition or axiom in the imported modules: {', '.join(missing)}")
    print(f"targets: {', '.join(short(t) for t in sorted(found))}")
    inside = []
    for n in sorted(axs):
        hs = axs[n]
        if not hs:
            continue
        print(f"\n{short(n)}")
        for t in sorted({h["tg"] for h in hs}):
            th = [h for h in hs if h["tg"] == t]
            print(f"  {short(t)}: {'  '.join(signs(th))}")
            for h in sorted(th, key=lambda h: ORDER.index(h["sign"])):
                print(f"      {h['sign']:5} {' ← '.join(short(p) for p in h['path'])}")
                if a.v:
                    print(f"            mentioned by: {', '.join(short(p) for p in h['from'])}")
            if any("inv" in s for s in signs(th)):
                inside.append((n, t, [s for s in signs(th) if "inv" in s]))
    print(f"\n± inside an invariant (does the axiom restore it?): {len({n for n, _, _ in inside})} axiom(s)")
    for n, t, s in inside:
        print(f"  {short(n)}: {short(t)} {' '.join(s)}")
    print(f"\n{PROG}: {len(axs)} axioms walked, {sum(1 for h in axs.values() if h)} reach a target")
    return 0


if __name__ == "__main__":
    sys.exit(main())
