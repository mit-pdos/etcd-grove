/-
The proof of `jsoncodec.unqStep` (`Net/Spec/models_lab/jsoncodec/unqStep.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.unqStep
public import Net.Spec.models_lab.jsoncodec.byteAt
public import Net.Spec.models_lab.jsoncodec.unqEsc
public import Net.Spec.models_lab.jsoncodec.seqLenBytes
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

theorem unqStep.wp_proof (wp_byteAt : byteAt.spec (GF := GF) (hG := hG))
    (wp_unqEsc : unqEsc.spec (GF := GF) (hG := hG))
    (wp_seqLenBytes : seqLenBytes.spec (GF := GF) (hG := hG)) :
    unqStep.spec (GF := GF) (hG := hG) := by
  intro out os b dq bs j hj
  wp_start as ⟨Ho, Hocap, Hs⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have hl63 := len_lt b bs Hlen
  try wp_auto
  wp_apply wp_byteAt $$ Hs as Hs
  try wp_auto
  wp_if_destruct
  · have hst : stepF bs (uint.nat j) = escF bs (uint.nat j) := by unfold stepF; rw [if_pos Hif]
    wp_apply wp_unqEsc out os b dq bs j hj $$ [$Ho $Hocap $Hs] as %o' ⟨Ho, Hocap, Hs⟩
    try wp_auto
    rw [hst]
    iapply HΦ
    iframe
  have nb := Hif
  wp_if_destruct
  · have hc := lt128_of_uintZ _ Hif
    have hst : stepF bs (uint.nat j) = ([bs.getD (uint.nat j) (W8 0)], uint.nat j + 1) := by
      unfold stepF; rw [if_neg nb, if_pos hc]
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hst, w64_succ j (by omega)]
    iapply HΦ
    iframe
  have na := Hif
  have hc : ¬ (bs.getD (uint.nat j) (W8 0)).toNat < 0x80 := by
    intro h; apply na; rw [uintZ_w8, uintZ_w8]; have : (W8 128 : w8).toNat = 128 := rfl; omega
  wp_apply wp_seqLenBytes b dq bs j hj $$ Hs as Hs
  try wp_auto
  have hk := seqLenAt_le bs (uint.nat j) hj
  have hk1 := seqLenAt_pos bs (uint.nat j)
  have hk4 : seqLenAt bs (uint.nat j) ≤ 4 := seqLenB_le4 _ _ _ _
  have k1 : W64 ((seqLenAt bs (uint.nat j) : Nat) : Int) = W64 1 ↔ seqLenAt bs (uint.nat j) = 1 := by
    constructor
    · intro h; word
    · intro h; rw [h]; rfl
  wp_if_destruct
  · have h1 := k1.1 Hif
    have hst : stepF bs (uint.nat j) = (fffd, uint.nat j + 1) := by
      unfold stepF; rw [if_neg nb, if_neg hc, if_pos h1]
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
    try wp_auto
    rw [hst, w64_succ j (by omega)]
    iapply HΦ
    iframe
  · have h1 : ¬ seqLenAt bs (uint.nat j) = 1 := fun h => Hif (k1.2 h)
    have hst : stepF bs (uint.nat j) =
        ((bs.drop (uint.nat j)).take (seqLenAt bs (uint.nat j)), uint.nat j + seqLenAt bs (uint.nat j)) := by
      unfold stepF; rw [if_neg nb, if_neg hc, if_neg h1]
    have hb1 : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z (j + W64 ((seqLenAt bs (uint.nat j) : Nat) : Int)) ∧
        sint.Z (j + W64 ((seqLenAt bs (uint.nat j) : Nat) : Int)) ≤ sint.Z b.cap := by word
    rw [if_pos hb1]
    have hb2 : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z (j + W64 ((seqLenAt bs (uint.nat j) : Nat) : Int)) ∧
        sint.Z (j + W64 ((seqLenAt bs (uint.nat j) : Nat) : Int)) ≤ sint.Z b.len := by word
    icases (ownSlice_slice j _ b dq bs hb2).1 $$ Hs with ⟨H1, H2, H3⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $H2] as %o' ⟨Ho, Hocap, H2⟩
    ihave Hs := (ownSlice_slice j _ b dq bs hb2).2 $$ [H1 H2 H3]
    · iframe
    try wp_auto
    have hsub : subslice (sint.nat j) (sint.nat (j + W64 ((seqLenAt bs (uint.nat j) : Nat) : Int))) bs =
        (bs.drop (uint.nat j)).take (seqLenAt bs (uint.nat j)) := by
      have s1 : sint.nat j = uint.nat j := by word
      have s2 : sint.nat (j + W64 ((seqLenAt bs (uint.nat j) : Nat) : Int)) =
          uint.nat j + seqLenAt bs (uint.nat j) := by word
      rw [s1, s2, subslice_def, List.drop_take, Nat.add_sub_cancel_left]
    rw [hsub, hst, w64_addn j _ (by omega) (by omega)]
    iapply HΦ
    iframe

end proof

end models_lab.jsoncodec
end Perennial
