/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddRequest__PbModelMergeFrom.lean`: a non-empty
`Name`/`Password` of the frozen `src` stored, its `Options` merged into the destination's (allocated empty if
nil) by `UserAddOptions`'s `PbModelMergeFrom`, a non-empty `HashedPassword` stored, `src`'s unknown fields
appended; `authUserAddReqMergeC`. Each field's statement is joined (`wp_join`) into the content merged so
far (`authUserAddReqMergeAt`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelMergeFrom
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-- `AuthUserAddRequest`'s merge after its first `k` fields (`Name`, `Password`, `Options`, `HashedPassword`):
the content the destination holds between `PbModelMergeFrom`'s statements (its `wp_join`s). -/
def authUserAddReqMergeAt (c cs : AuthUserAddReqC) (k : Nat) : AuthUserAddReqC :=
  ⟨if 1 ≤ k ∧ cs.name ≠ [] then cs.name else c.name,
   if 2 ≤ k ∧ cs.password ≠ [] then cs.password else c.password,
   if 3 ≤ k then
     (match cs.options with
      | none => c.options | some so => some (userAddOptsMergeC (c.options.getD userAddOptsEmpty) so))
   else c.options,
   if 4 ≤ k ∧ cs.hashedPassword ≠ [] then cs.hashedPassword else c.hashedPassword,
   c.uf⟩

theorem authUserAddReqMergeAt_1 (c cs : AuthUserAddReqC) :
    authUserAddReqMergeAt c cs 1 =
      ⟨if cs.name = [] then c.name else cs.name,
       c.password,
       c.options,
       c.hashedPassword,
       c.uf⟩ := by
  unfold authUserAddReqMergeAt
  by_cases h1 : cs.name = [] <;> by_cases h2 : cs.password = [] <;>
    by_cases h3 : cs.hashedPassword = [] <;> simp [h1, h2, h3]

theorem authUserAddReqMergeAt_2 (c cs : AuthUserAddReqC) :
    authUserAddReqMergeAt c cs 2 =
      ⟨if cs.name = [] then c.name else cs.name,
       if cs.password = [] then c.password else cs.password,
       c.options,
       c.hashedPassword,
       c.uf⟩ := by
  unfold authUserAddReqMergeAt
  by_cases h1 : cs.name = [] <;> by_cases h2 : cs.password = [] <;>
    by_cases h3 : cs.hashedPassword = [] <;> simp [h1, h2, h3]

theorem authUserAddReqMergeAt_3 (c cs : AuthUserAddReqC) :
    authUserAddReqMergeAt c cs 3 =
      ⟨if cs.name = [] then c.name else cs.name,
       if cs.password = [] then c.password else cs.password,
       (match cs.options with
        | none => c.options | some so => some (userAddOptsMergeC (c.options.getD userAddOptsEmpty) so)),
       c.hashedPassword,
       c.uf⟩ := by
  unfold authUserAddReqMergeAt
  by_cases h1 : cs.name = [] <;> by_cases h2 : cs.password = [] <;>
    by_cases h3 : cs.hashedPassword = [] <;> simp [h1, h2, h3]

theorem authUserAddReqMergeAt_4 (c cs : AuthUserAddReqC) :
    authUserAddReqMergeAt c cs 4 =
      ⟨if cs.name = [] then c.name else cs.name,
       if cs.password = [] then c.password else cs.password,
       (match cs.options with
        | none => c.options | some so => some (userAddOptsMergeC (c.options.getD userAddOptsEmpty) so)),
       if cs.hashedPassword = [] then c.hashedPassword else cs.hashedPassword,
       c.uf⟩ := by
  unfold authUserAddReqMergeAt
  by_cases h1 : cs.name = [] <;> by_cases h2 : cs.password = [] <;>
    by_cases h3 : cs.hashedPassword = [] <;> simp [h1, h2, h3]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]

theorem authUserAddReq_uaoDecSt_nn2 (p : Loc) (h : UserAddOptsC) :
    userAddOptsDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ userAddOptsDecSt p h := by
  unfold userAddOptsDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthUserAddRequest.PbModelMergeFrom.wp_proof
    (wp_UaoMerge : UserAddOptions.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold authUserAddReqDecSt at Hst
  icases Hst with ⟨%v, Hl, Hh, %Hd, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold authUserAddReqDecSt
    iexists v
    iframe
    ipureintro; exact Hd
  iunfold authUserAddReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold authUserAddReqSubs at Hsubs
  icases Hsubs with ⟨%sph, #HsN, #HsW, #HsH, #HsE, #Hsh⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- each field's statement joined (`wp_join`) into the content merged so far (`authUserAddReqMergeAt`)
  -- `Name`
  wp_join iprop("Hst" ∷ authUserAddReqDecSt (GF := GF) l (authUserAddReqMergeAt c cs 1) ∗ "m" ∷ m_ptr ↦ l ∗
      "src" ∷ src_ptr ↦ src)
    at next with [Hl Hh Hu Hucap m src] as ⟨Hst, m, src⟩
  · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    simp only [authUserAddReqMergeAt_1]
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iframe
      unfold authUserAddReqDecSt
      iexists _
      iframe Hl
      try (have hne : ¬ cs.name = [] := by
             have : cs.name.length ≠ 0 := by word
             intro h; rw [h] at this; exact this rfl
           simp only [hne, ↓reduceIte])
      try (have he : cs.name = [] := by
             have : cs.name.length = 0 := by word
             exact List.eq_nil_of_length_eq_zero this
           simp only [he, ↓reduceIte])
      iframe
      try (ipureintro; simp_all)
  iunfold authUserAddReqDecSt at Hst
  icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hu, Hucap⟩
  -- `Password`
  wp_join iprop("Hst" ∷ authUserAddReqDecSt (GF := GF) l (authUserAddReqMergeAt c cs 2) ∗ "m" ∷ m_ptr ↦ l ∗
      "src" ∷ src_ptr ↦ src)
    at next with [Hl Hh Hu Hucap m src] as ⟨Hst, m, src⟩
  · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    simp only [authUserAddReqMergeAt_1, authUserAddReqMergeAt_2] at Hd1 ⊢
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iframe
      unfold authUserAddReqDecSt
      iexists _
      iframe Hl
      try (have hne : ¬ cs.password = [] := by
             have : cs.password.length ≠ 0 := by word
             intro h; rw [h] at this; exact this rfl
           simp only [hne, ↓reduceIte])
      try (have he : cs.password = [] := by
             have : cs.password.length = 0 := by word
             exact List.eq_nil_of_length_eq_zero this
           simp only [he, ↓reduceIte])
      iframe
      try (ipureintro; simp_all)
  iunfold authUserAddReqDecSt at Hst
  icases Hst with ⟨%v2, Hl, Hh, %Hd2, Hu, Hucap⟩
  -- `Options`
  wp_join iprop("Hst" ∷ authUserAddReqDecSt (GF := GF) l (authUserAddReqMergeAt c cs 3) ∗ "m" ∷ m_ptr ↦ l ∗
      "src" ∷ src_ptr ↦ src)
    at next with [Hl Hh Hu Hucap m src] as ⟨Hst, m, src⟩
  · simp only [authUserAddReqMergeAt_2, authUserAddReqMergeAt_3] at Hd2 ⊢
    cases hcx : cs.options with
    | none =>
      ihave %Hsn0 : ⌜sph = null⌝ $$ [Hsh]
      · try rw [hcx]
        iunfold optUao at Hsh; iexact Hsh
      subst Hsn0
      try wp_auto
      wp_join_done
      iframe
      unfold authUserAddReqDecSt
      iexists _
      iframe Hl
      iframe
      try (ipureintro; simp_all)
    | some sh =>
      ihave #Hx : userAddOptsRoC sph sh $$ [Hsh]
      · try rw [hcx]
        iunfold optUao at Hsh; iexact Hsh
      ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hx]
      · iunfold userAddOptsRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      try simp only [decide_eq_false Hsnn0, Bool.not_false]
      try wp_auto
      cases hco : c.options with
      | none =>
        ihave %Hdn : ⌜v2.Options' = null⌝ $$ [Hh]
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
        wp_apply (wp_UaoMerge «$r0_ptr» userAddOptsEmpty sph _) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hx
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
        try wp_auto
        wp_join_done
        iframe
        unfold authUserAddReqDecSt
        iexists _
        iframe Hl
        simp only [optUaoDec, Option.getD_none]
        iframe
        try (ipureintro; simp_all)
      | some h0 =>
        ihave Hh : userAddOptsDecSt (GF := GF) v2.Options' h0 $$ [Hh]
        · try rw [hco]
          iunfold optUaoDec at Hh; iexact Hh
        ihave ⟨%Hdnn, Hh⟩ := authUserAddReq_uaoDecSt_nn2 _ _ $$ Hh
        try wp_auto
        try simp only [decide_eq_false Hdnn]
        try wp_auto
        wp_apply (wp_UaoMerge _ _ sph _) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hx
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
        try wp_auto
        wp_join_done
        iframe
        unfold authUserAddReqDecSt
        iexists _
        iframe Hl
        simp only [optUaoDec, Option.getD_some]
        iframe
        try (ipureintro; simp_all)
  iunfold authUserAddReqDecSt at Hst
  icases Hst with ⟨%v3, Hl, Hh, %Hd3, Hu, Hucap⟩
  -- `HashedPassword`
  wp_join iprop("Hst" ∷ authUserAddReqDecSt (GF := GF) l (authUserAddReqMergeAt c cs 4) ∗ "m" ∷ m_ptr ↦ l ∗
      "src" ∷ src_ptr ↦ src)
    at next with [Hl Hh Hu Hucap m src] as ⟨Hst, m, src⟩
  · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    simp only [authUserAddReqMergeAt_3, authUserAddReqMergeAt_4] at Hd3 ⊢
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iframe
      unfold authUserAddReqDecSt
      iexists _
      iframe Hl
      try (have hne : ¬ cs.hashedPassword = [] := by
             have : cs.hashedPassword.length ≠ 0 := by word
             intro h; rw [h] at this; exact this rfl
           simp only [hne, ↓reduceIte])
      try (have he : cs.hashedPassword = [] := by
             have : cs.hashedPassword.length = 0 := by word
             exact List.eq_nil_of_length_eq_zero this
           simp only [he, ↓reduceIte])
      iframe
      try (ipureintro; simp_all)
  iunfold authUserAddReqDecSt at Hst
  icases Hst with ⟨%v4, Hl, Hh, %Hd4, Hu, Hucap⟩
  simp only [authUserAddReqMergeAt_4] at Hd4 ⊢
  -- the unknown fields
  wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : cs.uf = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       rw [hu0])
  -- the merged message
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold authUserAddReqDecSt authUserAddReqMergeC
    iexists _
    iframe Hl
    try rw [hu0]
    simp only [List.append_nil]
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial
