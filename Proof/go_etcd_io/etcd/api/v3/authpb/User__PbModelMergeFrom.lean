/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/User__PbModelMergeFrom.lean`: each field's statement joined
(`wp_join`) into the content merged so far: a non-empty byte field copied, the roles appended unless nil,
`Options` merged by its `PbModelMergeFrom` (allocated empty if nil), the unknown fields appended unless empty (a
nil slice stays nil).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]

theorem authUser_uaoDecSt_nn2 (p : Loc) (h : UserAddOptsC) :
    userAddOptsDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ userAddOptsDecSt p h := by
  unfold userAddOptsDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem User.PbModelMergeFrom.wp_proof
    (wp_UaoMerge : UserAddOptions.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    User.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  ihave ⟨%Hlnn, Hst⟩ : ⌜l ≠ null⌝ ∗ authUserDecSt (GF := GF) l c $$ [Hst]
  · iunfold authUserDecSt at Hst
    icases Hst with ⟨%v, Hl, Hr⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
    isplitr
    · ipureintro; exact Hn
    unfold authUserDecSt
    iexists v; iframe
  wp_auto
  simp only [decide_eq_false Hlnn]
  wp_auto
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    iexact Hst
  iunfold authUserRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold authUserSubs at Hsubs
  icases Hsubs with ⟨%r, #Hvis, #S1, #S2, #S3, #Hsh⟩
  iunfold authUserVis at Hvis
  icases Hvis with ⟨#HsN, #HsW, #HsR, #HsO⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %HL1 := ownSlice_len _ _ _ $$ S1
  ihave %HL2 := ownSlice_len _ _ _ $$ S2
  ihave %HL3 := ownSlice_len _ _ _ $$ S3
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- `Name`
  wp_join iprop("Hst" ∷ authUserDecSt (GF := GF) l ⟨(if cs.name = [] then c.name else cs.name), c.password, c.roles, c.options, c.uf⟩ ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src)
    at next with [Hst m src] as ⟨Hst, m, src⟩
  · iunfold authUserDecSt at Hst
    icases Hst with ⟨%v, Hl, B1, B2, B3, B3c, Hh, Hu, Hucap, %Hz⟩
    try wp_auto
    wp_if_destruct
    · have hne : ¬ cs.name = [] := by
        intro h; rw [h] at HL1; simp at HL1; word
      wp_apply (wp_slice_literal_nonnull (V := w8) [])
      isplitr
      · ipureintro; rfl
      iintro %pl %Hpl ⟨E, Ec⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$E $Ec $S1] as %n' ⟨E, Ec, -⟩
      try wp_auto
      wp_join_done
      unfold authUserDecSt
      iframe m src
      iexists _
      iframe Hl
      simp only [hne, ↓reduceIte, List.nil_append]
      iframe
      try (ipureintro; exact Hz)
    · have he : cs.name = [] := List.eq_nil_of_length_eq_zero (by word)
      try wp_auto
      wp_join_done
      unfold authUserDecSt
      iframe m src
      iexists _
      iframe Hl
      simp only [he, ↓reduceIte]
      iframe
      try (ipureintro; exact Hz)
  -- `Password`
  wp_join iprop("Hst" ∷ authUserDecSt (GF := GF) l ⟨(if cs.name = [] then c.name else cs.name), (if cs.password = [] then c.password else cs.password), c.roles, c.options, c.uf⟩ ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src)
    at next with [Hst m src] as ⟨Hst, m, src⟩
  · iunfold authUserDecSt at Hst
    icases Hst with ⟨%v, Hl, B1, B2, B3, B3c, Hh, Hu, Hucap, %Hz⟩
    try wp_auto
    wp_if_destruct
    · have hne : ¬ cs.password = [] := by
        intro h; rw [h] at HL2; simp at HL2; word
      wp_apply (wp_slice_literal_nonnull (V := w8) [])
      isplitr
      · ipureintro; rfl
      iintro %pl %Hpl ⟨E, Ec⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$E $Ec $S2] as %n' ⟨E, Ec, -⟩
      try wp_auto
      wp_join_done
      unfold authUserDecSt
      iframe m src
      iexists _
      iframe Hl
      simp only [hne, ↓reduceIte, List.nil_append]
      iframe
      try (ipureintro; exact Hz)
    · have he : cs.password = [] := List.eq_nil_of_length_eq_zero (by word)
      try wp_auto
      wp_join_done
      unfold authUserDecSt
      iframe m src
      iexists _
      iframe Hl
      simp only [he, ↓reduceIte]
      iframe
      try (ipureintro; exact Hz)
  -- `Roles`: appended unless nil
  wp_join iprop("Hst" ∷ authUserDecSt (GF := GF) l ⟨(if cs.name = [] then c.name else cs.name), (if cs.password = [] then c.password else cs.password), c.roles ++ cs.roles, c.options, c.uf⟩ ∗
      "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src)
    at next with [Hst m src] as ⟨Hst, m, src⟩
  · iunfold authUserDecSt at Hst
    icases Hst with ⟨%v, Hl, B1, B2, B3, B3c, Hh, Hu, Hucap, %Hz⟩
    try wp_auto
    by_cases hnil : r.roles = slice.nil
    · have he : cs.roles = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [HL3.1, hnil]; rfl
      simp only [hnil, _root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_join_done
      unfold authUserDecSt
      iframe m src
      iexists _
      iframe Hl
      simp only [he, List.append_nil]
      iframe
      try (ipureintro; exact Hz)
    · simp only [decide_eq_false hnil, Bool.not_false]
      try wp_auto
      wp_apply wp_slice_append $$ [$B3 $B3c $S3] as %n' ⟨B3, B3c, -⟩
      try wp_auto
      wp_join_done
      unfold authUserDecSt
      iframe m src
      iexists _
      iframe Hl
      iframe
      try (ipureintro; exact Hz)
  -- `Options`
  wp_join iprop("Hst" ∷ authUserDecSt (GF := GF) l ⟨(if cs.name = [] then c.name else cs.name), (if cs.password = [] then c.password else cs.password), c.roles ++ cs.roles,
      (match cs.options with
        | none => c.options | some so => some (userAddOptsMergeC (c.options.getD userAddOptsEmpty) so)), c.uf⟩ ∗
      "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src)
    at next with [Hst m src] as ⟨Hst, m, src⟩
  · iunfold authUserDecSt at Hst
    icases Hst with ⟨%v, Hl, B1, B2, B3, B3c, Hh, Hu, Hucap, %Hz⟩
    cases hcx : cs.options with
    | none =>
      ihave %Hsn0 : ⌜r.options = null⌝ $$ [Hsh]
      · try rw [hcx]
        iunfold optUao at Hsh; iexact Hsh
      try wp_auto
      rw [Hsn0]
      try wp_auto
      wp_join_done
      unfold authUserDecSt
      iframe m src
      iexists _
      iframe Hl
      iframe
      try (ipureintro; exact Hz)
    | some sh =>
      ihave #Hx : userAddOptsRoC r.options sh $$ [Hsh]
      · try rw [hcx]
        iunfold optUao at Hsh; iexact Hsh
      ihave %Hsnn0 : ⌜r.options ≠ null⌝ $$ [Hx]
      · iunfold userAddOptsRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      try simp only [decide_eq_false Hsnn0, Bool.not_false]
      try wp_auto
      cases hco : c.options with
      | none =>
        ihave %Hdn : ⌜v.Options' = null⌝ $$ [Hh]
        · try rw [hco]
          iunfold optUaoDec at Hh; iexact Hh
        try wp_auto
        rw [Hdn]
        try wp_auto
        ihave Hh : userAddOptsDecSt (GF := GF) «$r0_ptr» userAddOptsEmpty $$ [«$r0»]
        · unfold userAddOptsDecSt
          iexists _
          iframe «$r0»
          simp only [userAddOptsEmpty]
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply ownSlice_nil
          · iapply ownSliceCap_nil
        try wp_auto
        wp_apply (wp_UaoMerge «$r0_ptr» userAddOptsEmpty r.options _) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hx
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
        try wp_auto
        wp_join_done
        unfold authUserDecSt
        iframe m src
        iexists _
        iframe Hl
        simp only [optUaoDec, Option.getD_none]
        iframe
        try (ipureintro; exact Hz)
      | some h0 =>
        ihave Hh : userAddOptsDecSt (GF := GF) v.Options' h0 $$ [Hh]
        · try rw [hco]
          iunfold optUaoDec at Hh; iexact Hh
        ihave ⟨%Hdnn, Hh⟩ := authUser_uaoDecSt_nn2 _ _ $$ Hh
        try wp_auto
        try simp only [decide_eq_false Hdnn]
        try wp_auto
        wp_apply (wp_UaoMerge _ _ r.options _) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hx
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
        try wp_auto
        wp_join_done
        unfold authUserDecSt
        iframe m src
        iexists _
        iframe Hl
        simp only [optUaoDec, Option.getD_some]
        iframe
        try (ipureintro; exact Hz)
  -- the unknown fields: appended unless empty, so nil only if both are
  iunfold authUserDecSt at Hst
  icases Hst with ⟨%v, Hl, B1, B2, B3, B3c, Hh, Hu, Hucap, %Hz⟩
  simp only at Hz
  try wp_auto
  wp_if_destruct
  · have hne : ¬ cs.uf = [] := by
      intro h; rw [h] at Hul; simp at Hul; word
    wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩
    try wp_auto
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold authUserDecSt authUserMergeC
    iexists _
    iframe Hl
    iframe
    ipureintro; intro h; exact absurd (List.append_eq_nil_iff.1 h).2 hne
  · have he : cs.uf = [] := List.eq_nil_of_length_eq_zero (by word)
    try wp_auto
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold authUserDecSt authUserMergeC
    iexists _
    iframe Hl
    simp only [he, List.append_nil]
    iframe
    try (ipureintro; exact Hz)

end proof

end EtcdGrove
end Perennial
