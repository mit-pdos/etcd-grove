#!/usr/bin/env python3
"""Mutually recursive functions: one proof module per recursive group (#37 S4.3 batch E,
2026-12-03; `notes/decisions.md`, "Mutually recursive functions: one proof module per recursive
group").

The layout is one function per proof module (`Proof/<pkg>/<F>.lean` declares `<F>.wp_proof`, its
callees' specs as hypotheses), and a `Link` applies each proof to its callees' results. Functions
that call each other (`RequestOp.PbModelSize` calls `TxnRequest.PbModelSize` on its `request_txn`
member, which calls `RequestOp.PbModelSize` on each element of `success`/`failure`) cannot take
each other's specs as hypotheses: the `Link` would be circular. Such a group is proved in **one**
module, by induction (on the content, or the decoder's depth), and that module declares the
`wp_proof` of every member, each taking the group's callees outside the group.

`etc/recursive-groups.txt` lists the groups, one per line:

    <the group's proof file>: <member> <member> ...

The proof file is the proof file of the group's first member (`Proof/<pkg>/<F1>.lean`, or below
a part's root); the members named after it are the others, by their files' stems in the same
package (`TxnRequest__PbModelSize`). Each member keeps its spec file (`Spec/<pkg>/<F>.lean`, one
`<F>.spec`); only the first has a proof file. This is the only exception to "a proof file proves
its one function" that `etc/gen-interface.py --layout` and `etc/gen-link.py` accept.

`--check` (in `etc/gates.sh`, reads the sources only): every listed group's proof file and every
member's spec file exist, no member but the first has a proof file of its own, and the group's
proof file declares, as public theorems named `….wp_proof`, exactly its members' (a joint lemma
the members' proofs project from is `private`).

usage: etc/recursive_groups.py --check
"""
import os
import re
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
LIST = os.path.join(ROOT, "etc", "recursive-groups.txt")


def load():
    """The groups: a list of (proof file relative to the root, [member stems], first included)."""
    groups = []
    if not os.path.exists(LIST):
        return groups
    with open(LIST) as f:
        for n, line in enumerate(f, 1):
            line = line.split("#")[0].strip()
            if not line:
                continue
            path, sep, rest = line.partition(":")
            path = path.strip()
            if not sep or not path.endswith(".lean") or "/Proof/" not in "/" + path:
                raise SystemExit(f"{LIST}:{n}: expected `<Proof/...lean>: <member> ...`")
            first = os.path.basename(path)[:-len(".lean")]
            groups.append((path, [first] + rest.split()))
    return groups


def spec_path(proof_path, stem):
    """A member's spec file: the proof file's directory with its (last) `Proof` component `Spec`."""
    d = os.path.dirname(proof_path).split("/")
    i = len(d) - 1 - d[::-1].index("Proof")
    return "/".join(d[:i] + ["Spec"] + d[i + 1:] + [stem + ".lean"])


def member_proof_path(proof_path, stem):
    return os.path.join(os.path.dirname(proof_path), stem + ".lean")


def proof_module_of():
    """Each member's spec module (`Spec.go_etcd_io.etcd....TxnRequest__PbModelSize`, or below a part's
    root) -> its group's proof module (`Proof.go_etcd_io.etcd....RequestOp__PbModelSize`)."""
    out = {}
    for path, members in load():
        for m in members:
            out[spec_path(path, m)[:-len(".lean")].replace("/", ".")] = path[:-len(".lean")].replace("/", ".")
    return out


def wp_name(stem):
    """`TxnRequest__PbModelSize` -> `TxnRequest.PbModelSize.wp_proof`."""
    return stem.replace("__", ".") + ".wp_proof"


THM = re.compile(r"^(private\s+)?theorem\s+([\w.«»']+\.wp_proof)\b", re.M)


def check():
    errs = []
    for path, members in load():
        full = os.path.join(ROOT, path)
        if not os.path.exists(full):
            errs.append(f"{path}: the group's proof file does not exist")
            continue
        for m in members:
            if not os.path.exists(os.path.join(ROOT, spec_path(path, m))):
                errs.append(f"{path}: member {m} has no spec file {spec_path(path, m)}")
        for m in members[1:]:
            if os.path.exists(os.path.join(ROOT, member_proof_path(path, m))):
                errs.append(f"{path}: member {m} has a proof file of its own")
        src = open(full).read()
        public = [n for p, n in THM.findall(src) if not p]
        want = [wp_name(m) for m in members]
        for w in want:
            if not any(n == w or n.endswith("." + w) for n in public):
                errs.append(f"{path}: declares no `theorem {w}`")
        for n in public:
            if not any(n == w or n.endswith("." + w) for w in want):
                errs.append(f"{path}: declares `theorem {n}`, of no member of its group")
    return errs


if __name__ == "__main__":
    if sys.argv[1:] != ["--check"]:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        sys.exit(2)
    errs = check()
    for e in errs:
        print(e)
    print(f"recursive-groups: {len(load())} group(s), {len(errs)} error(s)")
    sys.exit(1 if errs else 0)
