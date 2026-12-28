/- The proof of `Spec/net/ParseIP.lean`: `parseIP`'s bytes, as a slice. -/
module

public import Spec.net.ParseIP
public import Net.Spec.net.parseIP
public import Proof.net.netip.V4Defs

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
  wp_apply wp_parseIP s hs as %b %hb
  try wp_auto
  rw [show W64 16 - W64 0 = W64 16 by decide, show sint.Z (W64 0) = 0 by decide, go.arrayIndexRef_0]
  ihave Hs := net.netip.slice_of_array addr_ptr (W64 16) (W64 16) b.in6 (by decide) $$ [addr]
  · iexact addr
  iapply HΦ
  iframe Hs
  ipureintro
  refine ⟨fun h => ?_, hb⟩
  have h2 : W64 16 = (0 : w64) := ((slice_mk_eq_nil _ _ _).1 h).2.1
  exact absurd h2 (by decide)

end proof

end net
end Perennial
