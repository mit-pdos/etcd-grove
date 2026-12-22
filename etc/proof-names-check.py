#!/usr/bin/env python3
"""Check that every proof of a Go function has a name the verified-code counters credit.

The convention (CLAUDE.md, "Proof names"): a theorem that steps into a Go function's body as that
function's proof is `[Pkg.][T.]F.wp_proof`, or a variant `[Pkg.][T.]F.wp_proof<Variant>`
(`authStore.UserDelete.wp_proofBatch`), wherever it is declared. The scripts that count how much of
etcd is verified go from a top-level theorem to the theorems so named and credit each one's function;
a body stepped into under another name (`authStore.UserDelete.wp_batch`, `keeper_run`) is credited to
nobody, or to the function whose proof used it. Until 2026-12-22 about 8,500 Go lines were lost so.

`etc/tcb-report.lean` lists (rows `body` of `.lake/tcb.json`) every theorem of this repository's
specs and proofs that some root depends on, whose term uses a body (`X.impl`; not a hand-written
model's, in `TrustedCode`) and whose name is not such a name. This script refuses one that

    misnamed    is named after the function in another form: `F.wp_x`, `wp_F`, `T.wp_F`, `F_wp`,
                `F_proof`, `F.spec_holds`, ...; or
    uncredited  is reached by a root without passing any counted name, so that no script counts the
                body (whatever its name)

unless `etc/proof-names-baseline.txt` lists it: the misnamed ones left when the check was added
(2026-12-22, a list to shrink), and the exceptions, theorems about several small functions at once (a
sorter's `Len`/`Less`/`Swap`), about a call that never happens, or about a fact of a value whose method
is a one-line body. What is left is not refused: a caller's proof that steps into its callee's body
in place, which is counted "inline" (GitHub issue #86).

usage: etc/proof-names-check.py [--reuse] [--json PATH] [--check] [--update] [-v]
  --reuse    read the existing .lake/tcb.json (as etc/tcb-report.py --reuse); else recompute it
  --update   drop the baseline's entries that are gone (it only shrinks: a new theorem is named by
             the convention; an exception is added by hand, with its reason)
  -v         also list the bodies stepped into in place (#86)
(exit 1 on a theorem the baseline does not list)
"""
import argparse
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402

BASELINE = os.path.join(ROOT, "etc", "proof-names-baseline.txt")


def comps(name):
    """A name's components, `«»` dropped and a private name's module prefix with it."""
    name = re.sub(r"^_private\..*?\.0\.", "", name).replace("«", "").replace("»", "")
    return [c for c in name.split(".") if c]


def suggestion(thm, impl):
    """The name the convention gives a theorem named after the function of `impl` in another form
    (without its namespace), or None if its name does not name the function."""
    t, f = comps(thm), comps(impl)[:-1]
    if len(t) < 2 or not f:
        return None
    last, m = t[-1], f[-1]
    if t[-2] == m or t[-2].startswith(m + "_"):
        if last.startswith("wp") or re.search(r"(_proof|_holds)'*$", last):
            v = re.sub(r"^wp_?|_?(wp_)?proof|_?spec|_holds", "", last)
            return f"{m}.wp_proof{v[:1].upper()}{v[1:]}"
        return None
    if re.fullmatch(rf"(?:\w+_)?wp_(?:\w+_)?{re.escape(m)}(?:_\w+)?'*", last) or \
            re.fullmatch(rf"(?:\w+_)?{re.escape(m)}_(?:wp|proof|spec)'*", last):
        return f"{m}.wp_proof<Variant>"
    return None


def read_baseline():
    out = {}
    if os.path.exists(BASELINE):
        with open(BASELINE) as f:
            for line in f:
                b = line.split("#", 1)[0].strip()
                if b:
                    out[b] = line.rstrip("\n")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--reuse", action="store_true")
    ap.add_argument("--json", default=os.path.join(ROOT, ".lake", "tcb.json"))
    ap.add_argument("--check", action="store_true", help="(the default)")
    ap.add_argument("--update", action="store_true")
    ap.add_argument("-v", action="store_true")
    args = ap.parse_args()
    objs = proof_roots.load(args.json, "proof-names-check", args.reuse,
                            skip_types=("dh", "def", "errorf", "root", "axiom", "opaque", "sorry"))
    rows = {}  # declaration -> (module, line, bodies, exposed)
    n = 0
    for o in objs:
        if o["t"] != "body":
            continue
        n += 1
        r = rows.setdefault(o["user"], [o["module"], o["line"], set(), False])
        r[2] |= set(o["impls"])
        r[3] = r[3] or o["exposed"]
    if not n:
        sys.exit("proof-names-check: " + args.json + " has no `body` rows (an older "
                 "etc/tcb-report.lean?); rerun etc/tcb-report.py without --reuse")
    base, bad, inline, used = read_baseline(), [], 0, set()
    for thm in sorted(rows):
        mod, line, impls, exposed = rows[thm]
        names = [(i, suggestion(thm, i)) for i in sorted(impls)]
        sug = next((s for _, s in names if s), None)
        if not sug and not exposed:
            inline += 1
            if args.v:
                print(f"proof-names: in place {thm} ({mod}, line {line}): "
                      + ", ".join(i[:-5] for i, _ in names))
            continue
        if thm in base:
            used.add(thm)
            continue
        bad.append(f"  {'misnamed' if sug else 'uncredited'}{', uncredited' if sug and exposed else ''}  {thm} ({mod}, line {line}) steps into "
                   + ", ".join(i[:-5] for i, _ in names) + (f"; name it ...{sug}" if sug else ""))
    gone = sorted(set(base) - used)
    if bad:
        print(f"proof-names: FAILED: {len(bad)} theorem(s) step into a Go function's body under a name "
              "the verified-code counters do not credit; name each `[T.]F.wp_proof<Variant>` "
              "(CLAUDE.md, \"Proof names\"):")
        print("\n".join(bad))
        return 1
    if args.update and gone:
        with open(BASELINE) as f:
            lines = f.readlines()
        with open(BASELINE, "w") as f:
            f.writelines(x for x in lines if x.split("#", 1)[0].strip() not in gone)
        print(f"proof-names: baseline shrunk by {len(gone)}")
        gone = []
    print(f"proof-names: ok, {len(used)} known exception(s), {inline} theorems step into a body in "
          "place (#86)" + (f"; {len(gone)} listed one(s) gone: run etc/proof-names-check.py --reuse "
                           "--update" if gone else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
