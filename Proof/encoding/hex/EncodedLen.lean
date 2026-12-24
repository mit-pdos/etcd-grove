module

public import Spec.encoding.hex.EncodedLen

@[expose] public section

noncomputable section

namespace Perennial.encoding.hex

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.hex.Assumptions]

theorem EncodedLen.wp_proof : EncodedLen.spec (GF := GF) := by
  intro n
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end Perennial.encoding.hex
