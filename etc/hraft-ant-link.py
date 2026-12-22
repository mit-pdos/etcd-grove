#!/usr/bin/env python3
"""The `Link.lean` of the traced hraft deployment (`examples/antithesis` and its packages `tracer`,
`collector`; #68 H2): every `<F>.wp_proof` under `Hraft/Proof/github_com/hashicorp/raft/examples/antithesis/`
but the checker's (`check/`, linked in `check/Link.lean`) applied to its callees' results, in dependency
order, in one file.

As the kit's (`hraftnet-link.py`, whose resolution it reuses): a hypothesis `(name : <G>.spec ...)`
names its callee relatively, resolved as Lean would (enclosing namespaces, then opened ones, then the
root). A callee is:

* a proof of the deployment: its result in this Link (`antithesis.tracer.wp_Name`);
* a function of the kit (`examples/hraftnet`): its result in the kit's Link (`hraftnet.wp_ServerID`);
* a function of the checker: its result in the checker's Link (`HraftCheck.wp_NewChecker`);
* a function of raft or snapstore, or a spec of Perennial or of the main tree: as the kit's tool
  resolves it; a variant (`(name : <G>.spec_<v> ...)`, `net.rpc.NewServer.spec_owned`) only among the
  kit tool's `EXT`.

A hypothesis that is a law (`(step_within : StepWithin)`) is passed the checker's proof of it (`LAWS`).
A callee with no result is an error.

usage: etc/hraft-ant-link.py            print the Link (what `etc/gen-link.py --hraft-ant` runs)
"""
import importlib.util
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tier_defs import is_tier_defs  # noqa: E402

sys.dont_write_bytecode = True
_here = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("hraft_kit_link", os.path.join(_here, "hraftnet-link.py"))
kl = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(kl)
hl = kl.hl
ROOT = kl.ROOT

EX = os.path.join(ROOT, "Hraft", "Proof", "github_com", "hashicorp", "raft", "examples")
DIR = os.path.join(EX, "antithesis")
NS = "github_com.hashicorp.raft.examples.antithesis"
SKIP_DIRS = {os.path.join(DIR, "check")}
SKIP_FILES = {"Link.lean", "Results.lean"}
OTHER_LINKS = [os.path.join(EX, "hraftnet", "Link.lean"),
               os.path.join(EX, "antithesis", "check", "Link.lean")] + kl.RAFT_LINKS

# laws a proof takes (`(name : <Law>)`): law -> (module, result)
_W = "Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within."
LAWS = {
    "StepWithin": (_W + "Track", "_root_.Perennial.EtcdGrove.HraftCheck.State.step_within"),
    "GCWithin": (_W + "Bind", "_root_.Perennial.EtcdGrove.HraftCheck.State.gc_within"),
    "Init0Within": (_W + "Bind", "_root_.Perennial.EtcdGrove.HraftCheck.State.init0_within"),
}

NAME = hl.NAME
PROOF_DECL = re.compile(r"^[ \t]*theorem\s+(" + NAME + r")\.wp_proof\b", re.M)
BINDER = re.compile(r"\(\s*(" + NAME + r")\s*:\s*(" + NAME + r")")
errors = []


def own_result(full):
    r = hl.result_name(full)
    return "antithesis." + r[len(NS) + 1:] if r.startswith(NS + ".") else r


def files():
    for path in sorted(hl.lean_files(DIR)):
        if any(path.startswith(d + os.sep) for d in SKIP_DIRS) or os.path.basename(path) in SKIP_FILES:
            continue
        yield path


def generate():
    proofs = {}  # full name -> (module, hyps, variables, path)
    for path in files():
        # (a lemma module's `wp_proof`s are its importers' to apply, not linked)
        if is_tier_defs(path):
            continue
        text = open(path, encoding="utf-8").read()
        for d in PROOF_DECL.finditer(text):
            ns, opens = kl.scopes(text, d.start())
            name = d.group(1)
            full = name if name.startswith("github_com.") else ".".join(ns + [name])
            sig = hl.proof_signature(text, d.start())
            hyps = []
            for m in BINDER.finditer(sig):
                hname, ty = m.group(1), m.group(2)
                if ty in LAWS:
                    hyps.append((hname, ty, None, None))
                elif re.search(r"\.spec(_[A-Za-z0-9_']+)?$", ty):
                    callee, variant = re.match(r"^(.*)\.spec([A-Za-z0-9_']*)$", ty).groups()
                    hyps.append((hname, callee, variant, kl.candidates(callee, ns, opens)))
                else:
                    errors.append(f"{hl.rel(path)}: hypothesis `{hname} : {ty}` is neither a spec nor a law")
            variables = [kl.qualify(l, ns) for l in re.findall(r"^variable .*$", text, re.M)]
            proofs[full] = (hl.module_of(path), hyps, variables, path)
    other = {}  # spec full name (below `Perennial`) -> (module, result)
    for lk in OTHER_LINKS:
        t = open(lk, encoding="utf-8").read()
        mod = hl.module_of(lk)
        ens = "EtcdGrove." if re.search(r"^namespace EtcdGrove\b", t, re.M) else ""
        for m in re.finditer(r"^theorem\s+(\S+)(?:\s*\[[^\]]*\])*\s*:\s*(\S+)\.spec\b", t, re.M):
            spec = m.group(2)
            r = (mod, "_root_.Perennial." + ens + m.group(1))
            if spec.startswith("_root_.Perennial."):
                other.setdefault(spec[len("_root_.Perennial."):], r)
            else:  # relative to the Link's namespace, or to `Perennial` (Lean's resolution)
                other.setdefault(ens + spec, r)
                other.setdefault(spec, r)
    ext = hl.ext_specs()

    def resolve(path, hname, callee, variant, cands):
        if cands is None:
            return ("ext",) + LAWS[callee]
        for c in cands:
            if variant == "" and c in proofs:
                return ("own", c)
            if variant == "" and c in other:
                return ("ext",) + other[c]
            if (c, variant) in kl.EXT:
                return ("ext",) + kl.EXT[(c, variant)]
            if variant == "" and c in ext and ext[c][1]:
                return ("perennial", ext[c][1], ext[c][2])
        errors.append(f"{hl.rel(path)}: hypothesis `{hname}`: `{callee}.spec{variant}` has no result")
        return None

    res = {n: [resolve(p[3], *h) for h in p[1]] for n, p in proofs.items()}
    order, state = [], {}

    def visit(n, stack):
        if state.get(n) == "done":
            return
        if state.get(n) == "active":
            errors.append("circular: " + " -> ".join(stack + [n]))
            return
        state[n] = "active"
        for r in res[n]:
            if r and r[0] == "own":
                visit(r[1], stack + [n])
        state[n] = "done"
        order.append(n)

    for n in sorted(proofs):
        visit(n, [])
    imports, args_of = set(), {}
    for n in order:
        imports.add(proofs[n][0])
        args = []
        for r in res[n]:
            if r is None:
                args.append("sorry")
            elif r[0] == "own":
                args.append(own_result(r[1]))
            elif r[0] == "ext":
                imports.add(r[1]); args.append(r[2])
            else:
                imports.update(r[1]); args.append(r[2])
        args_of[n] = args
    lines = ["/-",
             "The results of the traced hraft deployment's proofs (`examples/antithesis`, `tracer`, `collector`;",
             "#68 H2): every `<F>.wp_proof` of `Hraft/Proof/github_com/hashicorp/raft/examples/antithesis/` but",
             "the checker's applied to its callees' results (its own, the kit's, the checker's, raft's Links,",
             "Perennial's; the checker's laws), in dependency order. Generated by",
             "`etc/hraft-ant-link.py` (`etc/gen-link.py --hraft-ant`); do not edit by hand.",
             "",
             "`#print axioms` on a result is its trust base.",
             "-/", "module", ""]
    lines += [f"public import {m}" for m in sorted(imports)]
    lines += ["", "@[expose] public section", "", "set_option linter.unusedSectionVars false", "",
              "namespace Perennial", "", "open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode", "",
              "namespace EtcdGrove", ""]
    cur = None
    for n in order:
        vs = list(proofs[n][2])
        if vs != cur:
            if cur is not None:
                lines += ["", "end link"]
            lines += ["", "section link"] + vs
            cur = vs
        args = "".join(" " + a for a in args_of[n])
        lines += ["", f"theorem {own_result(n)} : _root_.Perennial.{n}.spec (GF := GF) (hG := hG) :=",
                  f"  _root_.Perennial.{n}.wp_proof{args}"]
    if cur is not None:
        lines += ["", "end link"]
    lines += ["", "end EtcdGrove", "", "end Perennial", ""]
    return "\n".join(lines)


def main():
    out = generate()
    if errors:
        for e in errors:
            print(e, file=sys.stderr)
        sys.exit(1)
    # the extensions the applied results need (`etc/link_exts.py`: the clock's, through raft's timers)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import link_exts  # noqa: E402
    import proof_roots  # noqa: E402
    sys.stdout.write(link_exts.add_ext_binders(out, ROOT, proof_roots.PERENNIAL))


if __name__ == "__main__":
    main()
