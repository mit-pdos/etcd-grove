/-
The proof of `isNull` (`Spec/encoding/json/Codec/isNull.lean`): `skipSpace`, then the byte there.
-/
module

public import Spec.encoding.json.Codec.isNull
public import Spec.encoding.json.Codec.skipSpace

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

theorem isNull.wp_proof (wp_skipSpace : skipSpace.spec (GF := GF) (hG := hG)) :
    isNull.spec (GF := GF) (hG := hG) := by
  intro data dq bs hlt
  wp_start as Hs
  wp_auto
  ihave %Hs_len := ownSlice_len _ _ _ $$ Hs
  wp_apply wp_skipSpace $$ Hs as Hs
  have hZ : sint.Z (W64 (leadSpace bs : Int)) = (leadSpace bs : Int) := by
    have : bs.length = sint.nat data.len := Hs_len.1
    have := Hs_len.2
    simp only [sint.nat] at *
    word
  obtain ⟨x, Hx⟩ : ∃ x, bs[(sint.Z (W64 (leadSpace bs : Int))).toNat]? = some x := by
    rw [hZ]; exact ⟨_, List.getElem?_eq_getElem (by simpa using hlt)⟩
  have hin : 0 ≤ sint.Z (W64 (leadSpace bs : Int)) ∧ sint.Z (W64 (leadSpace bs : Int)) < sint.Z data.len := by
    rw [hZ]; have h1 : bs.length = sint.nat data.len := Hs_len.1
    have h2 := Hs_len.2
    simp only [sint.nat] at *
    constructor
    · omega
    · word
  rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
  wp_apply wp_load_slice_index _ _ _ _ x (by rw [hZ]; omega) $$ [Hs] with Hs
  · iframe; ipureintro; exact Hx
  have hnull : isNullB bs = decide (x = W8 110) := by
    rw [hZ] at Hx
    simp only [Int.toNat_natCast] at Hx
    simp only [isNullB, Hx, Option.some.injEq]
  rw [hnull]
  try wp_auto
  iapply HΦ $$ Hs

end proof

end encoding.json
end Perennial
