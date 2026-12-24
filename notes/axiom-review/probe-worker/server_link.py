"""Print a Lean check of the server links with three explicit probe contracts.

Run from the repository root. The output is a scratch module. Neither the
generated link nor its generator is changed. Use --baseline for the same
axiom queries on a checkout with the original unconditional proof.
"""
import argparse
import re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--baseline", action="store_true")
baseline = parser.parse_args().baseline

package = "Proof.go_etcd_io.etcd.server.v3.etcdserver"
directory = Path(package.replace(".", "/"))
probe = Path(__file__).with_name("ProbeCheck.lean").read_text()
root = "rafthttp.wp_addPeerToProber"

# Take the exact binders of the checked registration theorem.
start = probe.index("theorem rafthttp.addPeerToProber.direct\n")
args = probe[probe.index("\n", start):probe.index(" :\n    rafthttp.addPeerToProber.directSpec", start)]
if re.findall(r"^    \((\w+) :", args, re.M) != ["hMake", "hTrip", "htime"]:
    raise ValueError("registration contract changed")

# Both files list theorems in dependency order. Match the name, instance
# binders, then the rest of the declaration including indented lines.
theorem = re.compile(r"^theorem (\S+)((?: \[[^\]\n]+\])*)(.*(?:\n +.*)*)", re.M)
affected = set()


def apply_contracts(match):
    name = match[0]
    return f"({name} hMake hTrip htime)" if name in affected else name


def specialize(match):
    name, instances, decl = match.groups()
    if name == root:
        if not decl.endswith("\n  rafthttp.addPeerToProber.wp_proof") or instances:
            raise ValueError("the generated registration link changed")
        instances = " [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]"
        decl = decl.replace("addPeerToProber.spec", "addPeerToProber.directSpec")
        decl = decl.replace("addPeerToProber.wp_proof", "addPeerToProber.direct hMake hTrip htime")
    else:
        # Preserve projections on results such as wp_applyEntries.2.
        updated = re.sub(r"[\w']+(?:\.[A-Za-z_][\w']*)*", apply_contracts, decl)
        if updated == decl:
            return match[0]
        decl = updated
    affected.add(name)
    return f"theorem {name}{instances}{args}{decl}"


imports, worker = probe.split("noncomputable section\n", 1)
modules = []
deps = imports.splitlines()
for stem in ["Link", "StartLentLinked"]:
    header, body = (directory / (stem + ".lean")).read_text().split("@[expose] public section\n", 1)
    deps.extend(re.findall(r"^public (import .*)$", header, re.M))
    modules.append(theorem.sub(specialize, body))

for required in [root, "rafthttp.Transport.wp_AddPeer", "EtcdServer.wp_applySnapshot",
                 "EtcdServer.wp_applyConfChange", "EtcdServer.wp_Start",
                 "EtcdServer.wp_StartPool", "EtcdServer.wp_StartL"]:
    if required not in affected:
        raise ValueError(f"no link through {required}")

if baseline:
    print(f"import {package}.StartLentLinked")
else:
    print("module")
    for dep in dict.fromkeys(deps):
        if dep and dep != f"import {package}.Link":
            print("public " + dep)
    print("@[expose] public section")
    print("set_option linter.unusedSectionVars false")
    print("noncomputable section")
    print(worker)
    print("end")
    print("open scoped Perennial.EtcdGrove.http")
    for body in modules:
        print(body)
        print("end")

for name in sorted(affected):
    print(f"#print axioms Perennial.EtcdGrove.{name}")
