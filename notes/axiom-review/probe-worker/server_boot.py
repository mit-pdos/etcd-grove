"""Print an independent Lean check of the empty JSON registry at server startup.

Run from the root. Reuse gen-init's actual startup proofs and the server's
package table. Only the scratch proof uses the stronger table. Never edit
InitLinked.lean or PkgTable.lean here. Lean checks all the extracted terms.
"""
import argparse
import re
from pathlib import Path

examples = "github_com.mit_pdos.etcd_grove.examples."
api = "go_etcd_io.etcd.server.v3.etcdserver.api."
roots = {
    "etcd.dist.server": [],
    "etcd.all": ["etcd.restartN"],
    "k8s.all": ["lib.cluster3"],
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("root", nargs="?", choices=roots, default="etcd.dist.server")
root = parser.parse_args().root
server = examples + root
path = ["encoding.json", api + "membership", api + "v3rpc", examples + "lib.etcdstart"]
path.extend(examples + pkg for pkg in roots[root])
path.append(server)


def source(package, stem):
    return (Path("Proof") / package.replace(".", "/") / (stem + ".lean")).read_text()


# Each hN in the generated table proves the table is correct at one
# package, using earlier hN's for its imports. Keep that order.
deps, names, proofs = {}, {}, {}
pattern = r"  have (h\d+) : GetIsPkgInitProp pkg_id\.(\S+) .*?\n    exact ⟨?(.*?)True\.intro⟩?"
for node in re.finditer(pattern, source(server, "PkgTable"), re.S):
    name, pkg, imports = node.groups()
    names[name] = pkg
    deps[pkg] = [names[h] for h in re.findall(r"h\d+", imports)]
    proofs[pkg] = (name, node[0])

# Before the designated import, each earlier import must avoid the entire
# path. After it, we can use the regular package table. gen-init numbers
# the imports in reverse execution order.
early = {}
for i, pkg in enumerate(path):
    start = deps[pkg].index(path[i - 1]) + 1 if i else 0
    for dep in deps[pkg][start:]:
        early[dep] = "early" + proofs[dep][0]

needed = set()


def require(dep):
    if dep in path:
        raise ValueError(f"earlier initializer already reaches {dep}")
    if dep not in needed:
        needed.add(dep)
        for child in deps[dep]:
            require(child)


for dep in early:
    require(dep)

tag = "encoding.json.tagged jsonPath get_is_pkg_init"
direct = "encoding.json.codecDirect (GF := GF)"
premises = "".join(
    f"    ({h} : GetIsPkgInitProp pkg_id.{dep} ({tag}))\n" for dep, h in early.items()
)
arguments = " ".join(early.values())


def table_entry(pkg, name, proof):
    return f"""  have {name} : {tag} pkg_id.{pkg} =
      iprop(isPkgInit (PROP := IProp GF) pkg_id.{pkg} ∗ {direct}) := by
    rw [encoding.json.tagged, ite_eq_left (by unfold jsonPath; mem_tac), {proof}.1]
"""


def specialize(pkg, child, src):
    b = src[src.index("section init"):src.index("/-- Perennial's form")]
    b = b.replace("theorem wp_initialize'_res", "theorem wp_direct")
    b = b.replace("    (Hinit :", premises + "    (Hinit :")
    b = b.replace("ownInitResL get_is_pkg_init", f"ownInitResL ({tag})")
    end = "pkg_id." + pkg + " }} := by"
    b = b.replace(end, "pkg_id." + pkg + " ∗ " + direct + " }} := by")
    start = "  wp_start as Hown"
    b = b.replace(start, table_entry(pkg, "htag", "Hinit") + start)
    b = b.replace("(heq := Hinit.1)", "(heq := htag)")

    pos = deps[pkg].index(child) + 1
    for k, q in enumerate(deps[pkg], 1):
        if k > pos:
            b = b.replace("Hinit" + ".2" * k + ".1", early[q])
    key = "Hinit" + ".2" * pos + ".1"
    left = b.rindex("  wp_apply (EtcdGrove.initResL_", 0, b.index(key))
    right = b.index("\n", b.index("$$ Hown as", b.index(key)))
    call = b[left:right]
    if child == "encoding.json":
        args = " ".join(early[q] for q in ["io", "sync", "reflect"])
        call = table_entry(child, "hj", key)
        call += f"  wp_apply encoding.json.boot_tagged _ _ hj {args} $$ Hown as ⟨Hown, #Hd{pos}, #Hdirect⟩"
    else:
        call = call.replace(".wp_initialize'_res ", ".wp_direct ")
        call = call.replace(" _ " + key, f" get_is_pkg_init {arguments} {key}")
        call = call.replace("⟩", ", #Hdirect⟩")
    b = b[:left] + call + "\n  ihave Hown := encoding.json.untag jsonPath get_is_pkg_init _ $$ Hown" + b[right:]
    last = b.rindex("  iframe Hown")
    return b[:last] + "  ihave Hown := encoding.json.retag jsonPath get_is_pkg_init _ $$ [$Hdirect $Hown]\n" + b[last:]


def instantiate(b):
    table = "(encoding.json.tagged jsonPath (getIsPkgInit (GF := GF)))"
    header = b[b.index("theorem wp_direct"):b.index("    (get_is_pkg_init")]
    print(header.replace("wp_direct", "wp_server_direct").rstrip() + " :")
    print("    {{ ownInitializing " + table + " ∗ EtcdGrove.prometheus.regsFree (GF := GF) regQs }}")
    print("      (App (Val initialize') (Val #()))")
    print("    {{ RET #(); ownInitializing " + table + " ∗")
    print("        isPkgInit (PROP := IProp GF) pkg_id." + server + " ∗ " + direct + " }} := by")
    for dep, (_, proof) in proofs.items():
        if dep in needed:
            print(proof.replace("(getIsPkgInit (GF := GF))", table))
    facts = " ".join(proofs[dep][0] for dep in early)
    print("  exact EtcdGrove.wp_init_of_regResL _ _ _ _ (wp_direct hfips hbinlog _")
    print("    " + facts + " getIsPkgInit_wf)")
    # Match the resources available at each run in ThmA. No registry
    # assumption or package table has to survive a crash.
    print(header.replace("wp_direct", "wp_server_fresh").rstrip() + " :")
    print("    {{ ownGoState (∅ : GMap GoString Bool) ∗ EtcdGrove.prometheus.regsFree (GF := GF) regQs }}")
    print("      (App (Val initialize') (Val #()))")
    print("    {{ RET #(); isPkgInit (PROP := IProp GF) pkg_id." + server + " ∗ " + direct + " }} := by")
    print("  iintro %Φ ⟨Hgs, Hregs⟩ HΦ")
    print("  ihave Hown := EtcdGrove.ownInitializing_of_empty " + table + " $$ Hgs")
    print("  iapply wp_server_direct hfips hbinlog $$ [Hown Hregs]")
    print("  · iframe Hown Hregs")
    print("  iintro !> ⟨-, Hpkg, Hcodec⟩")
    print("  iapply HΦ")
    print("  iframe Hpkg Hcodec")
    print("#print axioms wp_server_direct")
    print("#print axioms wp_server_fresh")
    print("#print axioms wp_initialize'")


base = Path(__file__).with_name("RegistryBoot.lean").read_text()
inits = {p: source(p, "InitLinked") for p in path[1:]}
print("import Proof.runtime.InitEmpty")
print(f"import Proof.{server}.InitLinked")
print(f"import Proof.{server}.PkgTable")
for line in dict.fromkeys(re.findall(r"^public (import .*)$", "\n".join(inits.values()), re.M)):
    print(line)
print(base)
print("""end
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
""")
print("def jsonPath : List GoString := [" + ", ".join("pkg_id." + p for p in path) + "]")
for i, (pkg, src) in enumerate(inits.items()):
    proof = specialize(pkg, path[i], src)
    print(proof.replace("List.Sublist.cons₂", "List.Sublist.cons_cons"))
    if pkg == server:
        instantiate(proof)
    print(f"end {pkg}\nend init")
print("end Perennial\nend")
