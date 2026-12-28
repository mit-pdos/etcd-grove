#!/usr/bin/env python3
"""Every message an `InternalRaftRequest` can hold has its unknown fields in the premises of
`InternalRaftStringer.String.spec` (an axiom until 2026-12-28; and of every other user of `apply.irrUfIs`).

Formatting a message panics on malformed unknown fields at any level, so the two predicates must cover
every level the protobuf descriptors have: `EtcdPb.irrUfRo` (`PbIrrUf.lean`: each level's bytes, in
memory) and `EtcdPb.irrUfValid` (`PbInternalRaftRequestWire.lean`: each level's bytes parse). A field
that a new etcd version adds would otherwise make the axiom false silently. From the descriptors
(`etc/gen-pbschema.py --print-dump --target etcd`, a `go run` of about a second) it checks, reading the
Lean text:

  * the request's message fields are exactly those `irrUfRo` and `irrUfValid` list;
  * for each message field `F` of a message `M` reached below, `irrUfRo`'s definitions read the field
    (`[M, go!"F"]`; a oneof member: its wrapper's) and own the unknown fields of its type (`pbUfRo T`);
  * the `...Levels` definitions that have `M`'s schema reach the schema of `F`'s type.

    etc/irr-levels-check.py [--dump F]   (F: a saved `--print-dump`)
    etc/irr-levels-check.py --selftest   removes each of these in turn: each must be reported
"""
import importlib.util
import json
import os
import re
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
API = "Proof/go_etcd_io/etcd/api/v3/"
RO = API + "etcdserverpb/PbIrrUf.lean"
WIRE = API + "etcdserverpb/PbInternalRaftRequestWire.lean"
LEVELS = [API + "etcdserverpb/" + f for f in (
    "PbTxnRequestWire.lean", "PbLeaseCheckpointRequest.lean", "PbAuthUserAddRequest.lean",
    "PbAuthRoleGrantPermissionRequest.lean")] + [API + "membershippb/PbClusterMemberAttrSetRequest.lean"]
IRR = "etcdserverpb.InternalRaftRequest"


def decomment(s):
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    return re.sub(r"--.*", "", s)


def read(texts, path):
    if path in texts:
        return texts[path]
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def defs(s):
    """name -> text of each `def` of `s` (comments removed)."""
    parts = re.split(r"(?m)^(?=(?:def|theorem|instance|abbrev|mutual|end|section|variable)\b)", decomment(s))
    return {m[1]: p for p in parts if (m := re.match(r"def (\w+)", p))}


def schema_names():
    spec = importlib.util.spec_from_file_location("gp", os.path.join(ROOT, "etc/gen-pbschema.py"))
    gp = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gp)
    return {pb: lean.split(".")[-1] for pb, _, lean in gp.TYPES_ETCD}


def check(dump, texts, schemas):
    """The problems, and how many message fields were checked."""
    bad, n = [], 0
    msgs = {m["full_name"]: m for m in dump["etcd"]["messages"]}
    subs = lambda m: [f for f in msgs[m]["fields"] if f["kind"] in ("message", "group")]
    ro, wire = defs(read(texts, RO)), defs(read(texts, WIRE))
    want = {f["go_field"] for f in subs(IRR)}
    if not want or "irrUfRo" not in ro or "irrUfValid" not in wire:
        return ["the request's fields, irrUfRo or irrUfValid not found"], 0
    n += len(want)
    got = set(re.findall(r'irrUfField l go!"(\w+)"', ro["irrUfRo"]))
    val = {x.lower() for x in re.findall(r"\bc\.(\w+) = some", wire["irrUfValid"])}
    for name, w, g in (("irrUfRo", want, got), ("irrUfValid", {x.lower() for x in want}, val)):
        bad += [f"{name}: no conjunct for the request's field {x}" for x in sorted(w - g)]
        bad += [f"{name}: a conjunct for {x}, which is not a message field of the request" for x in sorted(g - w)]
    rotext = " ".join(ro.values())
    owned = set(re.findall(r"pbUfRo (\w+\.\w+)", rotext))
    lv = {}
    for p in LEVELS:
        lv.update({k: v for k, v in defs(read(texts, p)).items() if k.endswith("Levels")})

    def reach(m):
        out, todo, seen = set(), [k for k, v in lv.items() if re.search(rf"\b{schemas.get(m)}\b", v)], set()
        while todo:
            k = todo.pop()
            if k not in seen:
                seen.add(k)
                out |= set(re.findall(r"\b\w+Schema\b", lv[k]))
                todo += [x for x in lv if re.search(rf"\b{x}\b", lv[k])]
        return out

    seen, todo = set(), [IRR]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        if m not in msgs:
            bad.append(f"{m}: not in the dump")
            continue
        go = f'{msgs[m]["go"]["pkg_name"]}.{msgs[m]["go"]["name"]}'
        if go not in owned:
            bad.append(f"irrUfRo: no unknown fields (pbUfRo {go}) of the message {m}")
        for f in subs(m):
            t = f["message"]
            todo.append(t)
            if m == IRR:
                continue
            n += 1
            o = f"{go}_{f['go_field']}" if f["oneof"] and not f["synthetic_oneof"] else go
            if f'[{o}, go!"{f["go_field"]}"]' not in rotext:
                bad.append(f"irrUfRo: does not read {go}.{f['go_field']} (a {t})")
            if schemas.get(t) not in reach(m):
                bad.append(f"irrUfValid: the levels of {m} do not have those of its field {f['go_field']} (a {t})")
    return bad, n


def selftest(dump, schemas):
    fails = 0

    def expect(what, needle, d=dump, texts={}):
        nonlocal fails
        bad, _ = check(d, texts, schemas)
        if not any(needle in b for b in bad):
            fails += 1
            print(f"irr-levels-check: selftest FAILED: {what}: not reported ({bad})")

    def edit(path, a, b):
        s = read({}, path)
        assert s.count(a) >= 1, (path, a)
        return {path: s.replace(a, b)}

    expect("a field removed from irrUfRo", "irrUfRo: no conjunct for the request's field Txn",
           texts=edit(RO, 'irrUfField l go!"Txn"', 'irrUfFieldX l go!"Txn"'))
    expect("a field removed from irrUfValid", "irrUfValid: no conjunct for the request's field put",
           texts=edit(WIRE, "(∀ x, c.put = some x → lvOk (irrWPut.levels x)) ∧", ""))
    expect("a nested field removed from irrUfRo", "does not read etcdserverpb.TxnRequest.Failure",
           texts=edit(RO, '[etcdserverpb.TxnRequest, go!"Failure"]', '[etcdserverpb.TxnRequest, go!"Success"]'))
    expect("a nested level removed from irrUfRo", "(pbUfRo etcdserverpb.LeaseCheckpoint)",
           texts=edit(RO, "pbUfRo etcdserverpb.LeaseCheckpoint q", "emp q"))
    expect("a nested level removed from the levels", "do not have those of its field Compare",
           texts=edit(LEVELS[0], "(cmpSchema, c.uf)", "(txnReqSchema, c.uf)"))
    for m, name in ((IRR, "NewField"), ("authpb.Permission", "NewNested")):
        d = json.loads(json.dumps(dump))
        ms = {x["full_name"]: x for x in d["etcd"]["messages"]}
        f = json.loads(json.dumps(next(x for x in ms[IRR]["fields"] if x["kind"] == "message")))
        f.update(name=name, go_field=name, number=9999)
        ms[m]["fields"].append(f)
        expect(f"a message field added to {m}", name, d=d)
    return fails


def main():
    a = sys.argv[1:]
    if "--dump" in a:
        dump = json.load(open(a[a.index("--dump") + 1]))
    else:
        r = subprocess.run([sys.executable, os.path.join(ROOT, "etc/gen-pbschema.py"), "--print-dump",
                            "--target", "etcd"], stdout=subprocess.PIPE, text=True)
        if r.returncode:
            sys.exit("irr-levels-check: FAILED: no descriptors (etc/gen-pbschema.py --print-dump)")
        dump = json.loads(r.stdout)
    schemas = schema_names()
    if "--selftest" in a and (k := selftest(dump, schemas)):
        sys.exit(f"irr-levels-check: selftest: {k} FAILED")
    bad, n = check(dump, {}, schemas)
    for b in bad:
        print("irr-levels-check:", b)
    if bad:
        sys.exit(f"irr-levels-check: FAILED ({len(bad)})")
    print(f"irr-levels-check: ok ({n} message fields, at every level, in irrUfRo and irrUfValid"
          + ("; selftest ok)" if "--selftest" in a else ")"))


if __name__ == "__main__":
    main()
