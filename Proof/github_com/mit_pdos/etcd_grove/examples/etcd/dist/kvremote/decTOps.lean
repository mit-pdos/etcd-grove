/-
The proof of `decTOps` (`Spec/.../dist/kvremote/decTOps.lean`): the length, then the elements while the
flag holds.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decLen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTOp

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]

theorem decTOps.wp_proof (wp_decLen : decLen.spec (GF := GF) (hG := hG)) (wp_decTOp : decTOp.spec (GF := GF) (hG := hG)) :
    decTOps.spec (GF := GF) (hG := hG) := by
  intro d bs ok
  wp_start as Hd
  try wp_auto
  wp_apply wp_decLen d bs ok $$ [Hd] as %n Hd
  · iframe
  ihave Hd : (∃ (r : List w8) (ok' : Bool), ownDec d r ok' ∗ ⌜0 ≤ sint.Z n⌝ ∗
      ⌜ok' = true → ok = true ∧ bs = encU64 n ++ r⌝ : IProp GF) $$ [Hd]
  · icases Hd with (⟨%r, %h, Hd⟩ | ⟨%r, %h, Hd⟩)
    · iexists r, true
      iframe
      ipureintro; exact ⟨h.2.2.1, fun _ => ⟨h.1, h.2.1⟩⟩
    · iexists r, false
      iframe
      ipureintro; exact ⟨h, fun h' => by cases h'⟩
  icases Hd with ⟨%r0, %ok0, Hd, %Hn, %H0⟩
  try wp_auto
  wp_apply wp_slice_make3 (V := TOp) (W64 0) n ⟨by word, by word⟩ as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  unfold ownDec
  icases Hd with ⟨%s0, %dq0, Hd, Hs⟩
  try wp_auto
  ihave HI : (∃ (i : w64) (o : GoSlice) (ys : List TOp) (r : List w8) (ok' : Bool) (s : GoSlice) (dq : DFrac),
      "i" ∷ i_ptr ↦ i ∗ "out" ∷ out_ptr ↦ o ∗ "Ho" ∷ o ↦* ys ∗
      "Hocap" ∷ ownSliceCap TOp o (DFrac.own 1) ∗
      "Hd" ∷ d ↦ ({ B' := s, Ok' := ok' } : Dec) ∗ "Hs" ∷ s ↦*{dq} r ∗
      "%Hi" ∷ ⌜ys.length = sint.nat i ∧ 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z n ∧
        (ok' = true → ok = true ∧ bs = encU64 n ++ ys.flatMap tOpBytes ++ r)⌝ : IProp GF)
      $$ [i out Ho Hocap Hd Hs]
  · iexists W64 0, o0, [], r0, ok0, s0, dq0
    iframe
    ipureintro
    refine ⟨rfl, by word, by word, fun h => ?_⟩
    simpa using H0 h
  wp_for HI
  wp_if_destruct
  · wp_if_destruct
    case neg =>
      have hf : ok' = false := by
        cases ok'
        · rfl
        · exact absurd rfl Hif
      subst hf
      rw [if_pos (by simp)]
      wp_auto
      iapply HΦ
      iframe
      iapply decPost_intro _ _ r _ false _ _ (fun h => by cases h)
      unfold ownDec
      iexists s, dq
      iframe
    have hok : ok' = true := GoGlobalContext.intoVal_inj_bool Hif
    subst hok
    ihave Hd : ownDec d r true $$ [Hd Hs]
    · unfold ownDec
      iexists s, dq
      iframe
    wp_apply wp_decTOp d r true $$ [Hd] as %x Hd
    · iframe
    icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
    unfold ownDec
    icases Hd with ⟨%s2, %dq2, Hd, Hs⟩
    try wp_auto
    wp_apply wp_slice_literal (l := [x])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o2 ⟨Ho, Hocap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists i + W64 1, o2, ys ++ [x], r2, ok2, s2, dq2
    iframe
    ipureintro
    refine ⟨by simp [Hi.1]; word, by word, by word, fun h => ?_⟩
    obtain ⟨h2a, h2b⟩ := H2 h
    obtain ⟨h1a, h1b⟩ := Hi.2.2.2 h2a
    refine ⟨h1a, ?_⟩
    rw [h1b, h2b]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
  · have hpost : ok' = true → ok = true ∧ bs = tOpsBytes ys ++ r := by
      intro h
      obtain ⟨h1a, h1b⟩ := Hi.2.2.2 h
      refine ⟨h1a, ?_⟩
      have hn : n = W64 ys.length := by word
      rw [h1b, hn]
      simp only [tOpsBytes, List.append_assoc]
    iapply HΦ
    iframe
    iapply decPost_intro _ _ r _ ok' _ _ hpost
    unfold ownDec
    iexists s, dq
    iframe

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
