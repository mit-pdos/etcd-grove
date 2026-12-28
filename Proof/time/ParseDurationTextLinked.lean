/-
**`time.ParseDuration.specText` (`Spec/time/ParseDuration.lean`) linked** (p2-mainlibs, 2026-12-28): `time.ParseDuration.wp_proofText`
(`Proof/time/ParseDuration.lean`) at Perennial's proof of `time.ParseDuration` (`time.wp_ParseDuration`, `Perennial/Proof/time/Link.lean`).
The text is `time.durationText`, which Perennial's `Duration.String` returns since mit-pdos/perennial#778 (in the pin). Linking tier (it
applies a `Link`'s result).
-/
module

public import Proof.time.ParseDuration
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.ParseDuration.specText_holds : time.ParseDuration.specText (GF := GF) (hG := hG) :=
  time.ParseDuration.wp_proofText time.wp_ParseDuration

end linked

end Perennial
