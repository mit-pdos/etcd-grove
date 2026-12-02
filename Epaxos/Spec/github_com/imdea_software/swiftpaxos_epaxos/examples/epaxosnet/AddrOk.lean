/- Lean-first (no Rocq counterpart).

`epaxosnet.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; hraftnet's, vsrnet's and
etcd/dist's code).
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.DeployRepr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Assumptions]

open github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet epaxos_dist

/-- See the file header. -/
abbrev github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
