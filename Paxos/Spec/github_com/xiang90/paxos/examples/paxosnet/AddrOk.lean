/- Lean-first (no Rocq counterpart).

`paxosnet.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; hraftnet's and etcd/dist's code).
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeployRepr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

open github_com.xiang90.paxos.examples.paxosnet paxos_dist

/-- See the file header. -/
abbrev github_com.xiang90.paxos.examples.paxosnet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.paxos.examples.paxosnet }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
