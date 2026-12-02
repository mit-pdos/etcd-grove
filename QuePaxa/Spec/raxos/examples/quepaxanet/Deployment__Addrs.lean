/- Lean-first (no Rocq counterpart).

`swiftnet.Deployment.Addrs`'s spec: a new slice of the deployment's addresses (`D.addrs`).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

open raxos.examples.quepaxanet quepaxa_dist

/-- Of a Go value `v` holding `D`, `v.Addrs()` returns a new slice of `D`'s addresses. -/
abbrev raxos.examples.quepaxanet.Deployment.Addrs.spec : Prop :=
  ∀ (v : raxos.examples.quepaxanet.Deployment) (D : quepaxa_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet ∗ deployRepr v D }}
    (App (Val #(methods raxos.examples.quepaxanet.Deployment.ty go!"Addrs" #v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.addrs ∗ ownSliceCap GoString sl (DFrac.own 1) }}

end spec

end Perennial
