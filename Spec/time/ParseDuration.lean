/-
`time.ParseDuration(s)` (`time/format.go:1621`, go1.27.3) of the text `d.String()` of a duration `d` that is not
negative: `d`. `time.durationText` (Perennial's `Perennial/Proof/time/DurationText.lean`) is that text (`Duration.format`,
`time/time.go:957`). (real start-up, 2026-12-24)

A case of Perennial's `time.ParseDuration.spec`, which is of any string (`Proof/time/ParseDuration.lean`). Lean-first.
-/
module

public import Perennial.Proof.time.DurationText
public import Perennial.Proof.ProofPrelude

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- **`time.ParseDuration(s)`** of the text of a duration `d ≥ 0`: `d`, and no error. -/
abbrev time.ParseDuration.specText : Prop :=
  ∀ (d : w64), 0 ≤ sint.Z d →
  {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
    (App (Val (@! time.ParseDuration)) (Val #(time.durationText (sint.nat d))))
  {{ RET (PairV #d #GoInterface.nil); True }}

end spec

end Perennial
