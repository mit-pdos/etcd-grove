/- Lean-first (no Rocq counterpart).

`gryffnet.atoi`'s spec: on a string of at most five digits, its decimal value.
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.AtoiDefs
public import Gryff.GeneratedProof.gryff.examples.gryffnet
public import Gryff.Proof.gryff.examples.gryffnet.Init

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

open gryff.examples.gryffnet

/-- `atoi(s)` on a string of at most five digits: its decimal value. -/
abbrev gryff.examples.gryffnet.atoi.spec : Prop :=
  ∀ (s : GoString), (∀ c ∈ s, isDigit c) → s.length ≤ 5 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.examples.gryffnet }}
    (App (Val (@! gryff.examples.gryffnet.atoi)) (Val #s))
  {{ RET #(W64 (decVal s)); True }}

end spec

end Perennial
