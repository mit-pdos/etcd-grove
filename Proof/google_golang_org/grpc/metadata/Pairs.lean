/-
The proof of `Spec/google_golang_org/grpc/metadata/Pairs.lean` over grpc's translated body
(`metadata.go:82`): one pass of the loop, `md[k] = append(md[k], v)` over an empty map, the key unchanged
by `strings.ToLower` (`metadata.lowerKey`).
-/
module

public import Spec.google_golang_org.grpc.metadata.Pairs
public import Spec.strings.ToLower
public import Proof.google_golang_org.grpc.metadata.OutView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

set_option maxHeartbeats 1000000 in
theorem metadata.Pairs.wp_proof
    (wp_ToLower : strings.ToLower.spec (GF := GF) (hG := hG)) :
    metadata.Pairs.spec (GF := GF) (hG := hG) := by
  intro sl dq k v hk
  wp_start as Hsl
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  have hlen : sl.len = W64 2 := by obtain ⟨h1, h2⟩ := Hsll; simp at h1; word
  wp_auto
  (try rw [hlen])
  wp_auto
  wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) _ go.string (go.GoType.SliceType go.string))
    as %mdl Hmd
  ihave IH : (∃ (iv : w64) (m : GMap GoString GoSlice),
      "i" ∷ i_ptr ↦ iv ∗ "Hmd" ∷ mdl ↦$ m ∗ "Hsl" ∷ sl ↦*{dq} [k, v] ∗
      "Hm" ∷ ((⌜iv = W64 0 ∧ m = ∅⌝) ∨ (⌜iv = W64 2⌝ ∗ ∃ s : GoSlice, ⌜m = <[k := s]> ∅⌝ ∗
        s ↦* [v] ∗ ownSliceCap GoString s (DFrac.own 1))) : IProp GF)
      $$ [i Hmd Hsl]
  · iexists W64 0, ∅
    iframe
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  wp_for IH
  wp_if_destruct
  · icases Hm with (%Hm | ⟨%Hi, -⟩)
    rotate_left
    · subst Hi; rw [hlen] at Hif; exact absurd Hif (by decide)
    obtain ⟨rfl, rfl⟩ := Hm
    have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by rw [hlen]; decide
    (try rw [ite_eq_left hb0])
    wp_apply (wp_load_slice_index sl (sint.Z (W64 0)) [k, v] dq k (by decide)) $$ [$Hsl] as Hsl
    · ipureintro; rfl
    wp_apply (wp_ToLower k) as %k' %hk'
    have hkk : k' = k := (hk' k hk).2 (metadata.lowersTo_self k)
    subst hkk
    try wp_auto
    wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mdl ∅ k' (DFrac.own 1))
      $$ [$Hmd] as Hmd
    have hb1 : 0 ≤ sint.Z (W64 0 + W64 1) ∧ sint.Z (W64 0 + W64 1) < sint.Z sl.len := by
      rw [hlen]; decide
    (try rw [ite_eq_left hb1])
    wp_apply (wp_load_slice_index sl (sint.Z (W64 0 + W64 1)) [k', v] dq v (by decide)) $$ [$Hsl]
      as Hsl
    · ipureintro; rfl
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [v]
    isplitr
    · ipureintro; rfl
    iintro %vsl ⟨Hvsl, -⟩
    try wp_auto
    rw [show zero_val GoSlice = slice.nil from rfl]
    ihave Hnil : (slice.nil : GoSlice) ↦* ([] : List GoString) $$ []
    · iapply ownSlice_nil
    ihave Hnilc : ownSliceCap GoString slice.nil (DFrac.own 1) $$ []
    · iapply ownSliceCap_nil
    wp_apply wp_slice_append $$ [$Hnil $Hnilc $Hvsl] as %s1 ⟨Hs1, Hs1c, -⟩
    try wp_auto
    wp_apply (wp_mapInsert go.string mdl ∅ k' s1) $$ [$Hmd] as Hmd
    try wp_auto
    wp_for_post
    iframe
    iexists W64 0 + W64 2, _
    iframe
    iright
    isplitr
    · ipureintro; rfl
    iexists s1
    iframe
    ipureintro; rfl
  · icases Hm with (%Hm | ⟨%Hi, %s, %Hm, Hs, Hsc⟩)
    · obtain ⟨rfl, rfl⟩ := Hm; rw [hlen] at Hif; exact absurd (by decide) Hif
    subst Hi Hm
    try wp_auto
    iapply HΦ
    iexists s
    iframe

end proof

end EtcdGrove
end Perennial
