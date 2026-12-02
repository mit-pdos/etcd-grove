/- Lean-first (no Rocq counterpart).

`gryffnet.itoa`'s spec: a fresh slice of `n`'s decimal digits (`itoaB`).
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

/-- `itoa(n)` returns a fresh slice of `n`'s decimal digits. -/
abbrev gryff.examples.gryffnet.itoa.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.examples.gryffnet }}
    (App (Val (@! gryff.examples.gryffnet.itoa)) (Val #n))
  {{ (sl : GoSlice), RET #sl; sl ↦* itoaB (uint.nat n) }}

end spec

end Perennial
