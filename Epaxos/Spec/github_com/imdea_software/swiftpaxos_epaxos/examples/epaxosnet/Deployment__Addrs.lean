/- Lean-first (no Rocq counterpart).

`epaxosnet.Deployment.Addrs`'s spec: a new slice of the deployment's addresses (`D.addrs`).
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.DeployRepr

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

/-- Of a Go value `v` holding `D`, `v.Addrs()` returns a new slice of `D`'s addresses. -/
abbrev github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Deployment.Addrs.spec : Prop :=
  ∀ (v : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Deployment) (D : epaxos_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet ∗ deployRepr v D }}
    (App (Val #(methods github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Deployment.ty go!"Addrs" #v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.addrs ∗ ownSliceCap GoString sl (DFrac.own 1) }}

end spec

end Perennial
