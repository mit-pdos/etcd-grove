/- Lean-first (no Rocq counterpart).

`rabianet.Deployment.Addrs`'s spec: a new slice of the deployment's addresses (`D.addrs`).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

open rabia.examples.rabianet rabia_dist

/-- Of a Go value `v` holding `D`, `v.Addrs()` returns a new slice of `D`'s addresses. -/
abbrev rabia.examples.rabianet.Deployment.Addrs.spec : Prop :=
  ∀ (v : rabia.examples.rabianet.Deployment) (D : rabia_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗ deployRepr v D }}
    (App (Val #(methods rabia.examples.rabianet.Deployment.ty go!"Addrs" #v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.addrs }}

end spec

end Perennial
