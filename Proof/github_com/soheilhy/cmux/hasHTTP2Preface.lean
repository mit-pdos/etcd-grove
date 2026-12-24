/-
The proof of `hasHTTP2Preface`: what was read so far is a prefix of the preface.
-/
module

public import Spec.github_com.soheilhy.cmux.hasHTTP2Preface

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.hasHTTP2Preface.wp_proof :
    cmux.hasHTTP2Preface.spec (GF := GF) (hG := hG) := by
  intro r N S
  wp_start as ⟨#HR, #HN, HS⟩
  wp_auto
  ihave Hb := slice_array b_ptr 24 _ (by show (24 : Nat) < 2 ^ 63; decide) $$ b
  ihave HI : (∃ (k : w64) (rest : List w8), "last" ∷ last_ptr ↦ k ∗
      "Hb" ∷ (slice.mk b_ptr (W64 24) (W64 24)) ↦* (cmux.preface.take (sint.nat k) ++ rest) ∗
      "HS" ∷ S .live (cmux.preface.take (sint.nat k)) ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k < 24⌝ : IProp GF) $$ [last Hb HS]
  · iexists W64 0, List.replicate 24 (0 : w8)
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.nil_append]
    iframe
    ipureintro; decide
  wp_for HI
  ihave %hlen := ownSlice_len $$ Hb
  have hpk : (cmux.preface.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, cmux.preface_length]; word
  have hrl : rest.length = 24 - sint.nat k := by
    have := hlen.1
    rw [List.length_append, hpk] at this
    simp only [show sint.nat (W64 24) = 24 from rfl] at this
    omega
  icases (ownSlice_split_all k _ _ _ ⟨Hk.1, by show sint.Z k ≤ sint.Z (W64 24); word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
  rw [List.take_left' hpk, List.drop_left' hpk]
  simp only
  have hb1 : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (W64 24) ∧ sint.Z (W64 24) ≤ 24 := by
    refine ⟨Hk.1, ?_, by decide⟩
    word
  have hsl2 : slice.slice (slice.mk b_ptr (W64 24) (W64 24)) w8 k (W64 24) =
      slice.mk (arrayIndexRef w8 (sint.Z k) b_ptr) (W64 24 - k) (W64 24 - k) := rfl
  rw [hsl2]
  rw [if_pos hb1]
  wp_auto
  wp_bind (App (Val #(methods r.ty go!"Read" r.v)) _)
  iunfold connReadOk at HR
  iapply HR $$ %0 %RdSt.live %(cmux.preface.take (sint.nat k)) %_ %rest [HS Hb2]
  · iframe HS HN
    isplitr
    · ipureintro; rw [hrl]; word
    · iexact Hb2
  iintro !> %n %err HQ
  iunfold connReadPost at HQ
  icases HQ with ⟨%ys, %e', %hn, Hb2, HS, HE⟩
  ihave HE : (⌜err = interface.nil ∧ ys ≠ [] ∧ e' = .live⌝ ∨ ⌜ys = []⌝ ∗ netErrOk err : IProp GF) $$ [HE]
  · icases HE with (⟨%he, -⟩ | ⟨%hy, #He⟩ | ⟨%hy, #He⟩)
    · ileft; ipureintro; exact ⟨he.1, he.2.1, he.2.2.2⟩
    · iright
      isplit
      · ipureintro; exact hy.1
      · iapply connErrOk_netErrOk $$ He
    · iright
      isplit
      · ipureintro; exact hy.1
      · iapply connEOF_netErrOk $$ He
  icases HE with (%he | ⟨%hy, #He⟩)
  · obtain ⟨rfl, hy, rfl⟩ := he
    have hyl : 0 < ys.length := List.length_pos_iff.mpr hy
    have hkn : sint.Z (k + n) = sint.Z k + ys.length := by
      have := hn.1; have := hn.2; rw [hrl] at this; word
    have hle : sint.Z k + ys.length ≤ 24 := by
      have := hn.2; rw [hrl] at this; word
    have hkn' : sint.nat (k + n) = sint.nat k + ys.length := by
      show (sint.Z (k + n)).toNat = (sint.Z k).toNat + ys.length
      rw [hkn]; omega
    rw [← hsl2]
    ihave Hb := ownSlice_combine k (slice.mk b_ptr (W64 24) (W64 24)) _ _ _ (W64 0) _
      ⟨by rw [hpk, show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero], by decide, Hk.1, hb1.2.1⟩ $$ Hb1 Hb2
    ihave Hb := (ownSlice_trivial_slice _ _ _).2 $$ Hb
    rw [← List.append_assoc]
    have hal : (cmux.preface.take (sint.nat k) ++ ys).length = sint.nat (k + n) := by
      rw [List.length_append, hpk, hkn']
    wp_auto
    icases (ownSlice_split_all (k + n) _ _ _ ⟨by omega, by show sint.Z (k + n) ≤ 24; omega⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
    rw [List.take_left' hal, List.drop_left' hal]
    have hsl1 : slice.slice (slice.mk b_ptr (W64 24) (W64 24)) w8 (W64 0) (k + n) =
        slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) b_ptr) (k + n - W64 0) (W64 24 - W64 0) := rfl
    rw [hsl1]
    have hc2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (k + n) ∧ sint.Z (k + n) ≤ 24 :=
      ⟨by decide, by show 0 ≤ sint.Z (k + n); omega, by omega⟩
    rw [if_pos hc2]
    wp_apply wp_bytes_to_string _ (cmux.preface.take (sint.nat k) ++ ys) _ $$ Hb1 with Hb1
    have hc3 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (k + n) ∧
        sint.Z (k + n) ≤ ((go!"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n" : GoString).length : Int) :=
      ⟨by decide, by show 0 ≤ sint.Z (k + n); omega, by show sint.Z (k + n) ≤ 24; omega⟩
    rw [if_pos hc3]
    have hp : List.take (sint.nat (k + n) - 0) (List.drop 0 (go!"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n" : GoString)) =
        cmux.preface.take (sint.nat (k + n)) := rfl
    rw [hp]
    -- the whole preface, once 24 bytes are in
    have hfull : cmux.preface.take (sint.nat k) ++ ys = cmux.preface → sint.Z (k + n) = 24 := by
      intro h
      rw [h, cmux.preface_length] at hal
      word
    wp_auto
    by_cases h24 : k + n = W64 24
    · have ht : cmux.preface.take (sint.nat (k + n)) = cmux.preface := by
        rw [h24]; rfl
      rw [ht]
      simp only [h24, _root_.decide_true]
      wp_auto
      wp_for_post
      iapply HΦ
      iexists _, _
      iframe HS
      ipureintro
      exact decide_eq_true_iff
    · have hne : sint.Z (k + n) ≠ 24 := by
        intro h; apply h24; word
      simp only [h24, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      by_cases heq : cmux.preface.take (sint.nat k) ++ ys = cmux.preface.take (sint.nat (k + n))
      · simp only [heq, _root_.decide_true, Bool.not_true]
        wp_auto
        wp_for_post
        ihave Hb1' : slice.slice (slice.mk b_ptr (W64 24) (W64 24)) w8 (W64 0) (k + n) ↦*
            (cmux.preface.take (sint.nat (k + n))) $$ [Hb1]
        · rw [hsl1]
          iexact Hb1
        ihave Hb := ownSlice_combine (k + n) (slice.mk b_ptr (W64 24) (W64 24)) _ _ _ (W64 0) _
          ⟨by rw [← heq, hal, show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero], by decide, by omega,
            by show sint.Z (k + n) ≤ 24; omega⟩ $$ Hb1' Hb2
        ihave Hb := (ownSlice_trivial_slice _ _ _).2 $$ Hb
        iframe
        iexists _, _
        iframe
        ipureintro; omega
      · simp only [heq, _root_.decide_false, Bool.not_false, ↓reduceIte]
        wp_auto
        wp_for_post
        iapply HΦ
        iexists _, _
        iframe HS
        ipureintro
        exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => absurd (hfull h) hne⟩
  · subst hy
    iunfold netErrOk at He
    icases He with ⟨%ei, %h, -⟩
    obtain ⟨rfl, -⟩ := h
    wp_auto
    wp_for_post
    iapply HΦ
    iexists _, _
    iframe HS
    ipureintro
    rw [List.append_nil]
    constructor
    · intro h; cases h
    · intro h
      have := congrArg List.length h
      rw [hpk, cmux.preface_length] at this
      word

end proof

end EtcdGrove
end Perennial
