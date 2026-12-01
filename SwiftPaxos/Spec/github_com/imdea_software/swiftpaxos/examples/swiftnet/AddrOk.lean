/- Lean-first (no Rocq counterpart).

`swiftnet.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; hraftnet's, vsrnet's and
etcd/dist's code).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.DeployRepr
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
variable [package_sem : github_com.imdea_software.swiftpaxos.examples.swiftnet.Assumptions]

open github_com.imdea_software.swiftpaxos.examples.swiftnet swiftpaxos_dist

/-- See the file header. -/
abbrev github_com.imdea_software.swiftpaxos.examples.swiftnet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos.examples.swiftnet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
