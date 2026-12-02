/- Lean-first (no Rocq counterpart).

`gryffnet.Deployment.Addrs`'s spec: a new slice of the deployment's addresses (`D.addrs`).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : gryff.examples.gryffnet.Assumptions]

open gryff.examples.gryffnet gryff_dist

/-- Of a Go value `v` holding `D`, `v.Addrs()` returns a new slice of `D`'s addresses. -/
abbrev gryff.examples.gryffnet.Deployment.Addrs.spec : Prop :=
  ∀ (v : gryff.examples.gryffnet.Deployment) (D : gryff_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.examples.gryffnet ∗ deployRepr v D }}
    (App (Val #(methods gryff.examples.gryffnet.Deployment.ty go!"Addrs" #v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.addrs ∗ ownSliceCap GoString sl (DFrac.own 1) }}

end spec

end Perennial
