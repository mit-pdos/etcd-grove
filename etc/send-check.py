#!/usr/bin/env python3
"""The sender's-cells gate: every registered gRPC message model's `send` holds a cell of the message.

grpc's `Marshal` reads a message after its sender gave it up; a `send` that holds none of the message's
memory lets the sender keep writing it, which panics in Go and makes `Server.Serve`'s axiom false
(`notes/axiom-review/send-weak.md`: five admin replies, until 2026-12-22). Runs `etc/SendCheck.lean` (its
header says what counts as holding a cell; a shape it cannot read is a failure, not a pass) on the modules
declaring a registration, with its negative tests.

**The hidden cells.** A message a `send` holds field by field must also name its `state`, `sizeCache` and
`unknownFields`. The registrations that do not are in `etc/send-hidden-known.txt`, which only shrinks: a gap
not listed fails, and so does a line with no gap (remove it).

**Not a full check.** It shows that each `send` holds at least one cell of the message, not that it holds all
of them: a declared field left out passes, and so does a nested message that `send` names no field of. The cases
known on 2026-12-22 are in the note.

    etc/send-check.py [-v]

No model is registered now, and `etc/model-param-check.py` refuses a registration axiom; so does this check, whose
negative tests still run (on `SELFTEST_MODULES`), so that it is in order should registrations ever come back.

Fails when there is a registration, when a model's `send` holds no cell, when the hidden-cell gaps are not the known
ones, or when a negative test passes. There is no list of
exceptions to the first. Never builds: the `.olean`s must be up to date. `$LAKE_OPTS` is passed to `lake`.
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
# what the negative tests are written over (grpc's vocabulary and etcd's messages): imported with or without a registration
SELFTEST_MODULES = ("Proof.go_etcd_io.etcd.client.v3.PerTypeKV",)
KNOWN = os.path.join(ROOT, "etc", "send-hidden-known.txt")
REG = re.compile(r"^axiom (?:(?!^\S)[\s\S])*?(?:grpcReqModelOf|grpcRepModelOf|streamReqModelOf|streamRepModelOf)\s+GF\s+\S+\s*=\s*some", re.M)


def main():
    verbose = "-v" in sys.argv[1:]
    groups = {"": list(SELFTEST_MODULES)}  # a part's modules are imported apart (they declare the main tree's names)
    for top in sorted(os.listdir(ROOT)):
        part = "" if top in ("Proof", "Spec") else top
        dirs = [top] if not part else [os.path.join(top, "Proof"), os.path.join(top, "Spec")]
        for d in dirs:
            if top.startswith(".") or not os.path.isdir(os.path.join(ROOT, d)):
                continue
            for dp, _, fs in os.walk(os.path.join(ROOT, d)):
                for f in fs:
                    if f.endswith(".lean"):
                        p = os.path.join(dp, f)
                        with open(p, encoding="utf-8") as h:
                            if REG.search(h.read()):
                                groups.setdefault(part, []).append(
                                    os.path.relpath(p, ROOT)[:-5].replace(os.sep, "."))
    objs = []
    for part, mods in sorted(groups.items()):
        r = subprocess.run(["lake", *os.environ.get("LAKE_OPTS", "").split(), "env", "lean", "--run",
                            os.path.join("etc", "SendCheck.lean"), *([] if part else ["--selftest"]),
                            *sorted(set(mods))], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=False)
        if r.returncode != 0:
            print(f"send: FAILED (etc/SendCheck.lean exited {r.returncode} on {len(mods)} modules of "
                  f"{part or 'the main tree'})")
            return 1
        objs += [json.loads(x) for x in r.stdout.splitlines() if x.startswith("{")]
    regs = [o for o in objs if o["t"] == "reg"]
    tests = [o for o in objs if o["t"] == "selftest"]
    fails = [f"{o['name']}: the `send` of {o['model']} holds no cell of the message"
             + (f" ({o['why'][:200]})" if "why" in o else "") for o in regs if not o["ok"]]
    fails += [f"selftest {o['name']} {o.get('why', '')[:300]}" for o in tests if not o["ok"]]
    gaps = {f"{o['name'].removeprefix('Perennial.EtcdGrove.')} {g}" for o in regs for g in o.get("gaps", [])}
    with open(KNOWN, encoding="utf-8") as h:
        known = {x.strip() for x in h if x.strip() and not x.startswith("#")}
    fails += [f"{x}: hidden cells its `send` does not name (hold them; the known list only shrinks)" for x in gaps - known]
    fails += [f"{x}: no such gap now: remove the line from etc/send-hidden-known.txt" for x in known - gaps]
    fails += [f"{o['name']}: a registration axiom; none is allowed (etc/model-param-check.py)" for o in regs]
    if not tests:
        fails.append("no selftest ran")
    if verbose:
        for o in sorted(regs, key=lambda o: o["name"]):
            print(f"  {'ok ' if o['ok'] else 'NO '} {o['name']}")
    if fails:
        print(f"send: FAILED ({len(fails)})")
        for f in sorted(fails):
            print("  " + f)
        return 1
    print(f"send: ok (no registered model; {len(tests)} selftests)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
