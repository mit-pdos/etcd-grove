/- The proof of `Spec/net/ParseIP.lean`: `parseIP`'s bytes, as a slice. -/
module

public import Spec.net.ParseIP
public import Net.Spec.net.parseIP

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem ParseIP.wp_proof (wp_parseIP : parseIP.spec (GF := GF) (hG := hG)) : ParseIP.spec (GF := GF) (hG := hG) := by
  intro s hs
  wp_start as -
  wp_auto
  wp_apply wp_parseIP s hs as %x -
  try wp_auto
  iapply HΦ
  ipureintro
  intro h
  have h2 : W64 16 - W64 0 = (0 : w64) := ((slice_mk_eq_nil _ _ _).1 h).2.1
  exact absurd h2 (by decide)

end proof

end net
end Perennial
