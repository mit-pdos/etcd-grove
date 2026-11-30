/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Bump`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Bump
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Fact__Equal
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem Bump.wp_proof (wp_Equal : Fact.Equal.spec (GF := GF) (hG := hG)) :
    Bump.spec (GF := GF) (hG := hG) := by
  intro sl ds g m d
  wp_start as ⟨#Hs, #Hm, %Hb⟩
  obtain ⟨hcs, hd, hlen⟩ := Hb
  iunfold doneItemsRO at Hs
  icases Hs with ⟨%gs, #Hgs, #Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
  iapply wp_fupd
  wp_auto
  wp_apply (wp_slice_make3 (V := G.DoneItem) (W64 0) (sl.len + W64 1) ⟨by word, by word⟩) as %o ⟨Ho, Hocap, -⟩
  try wp_auto
  ihave IH : iprop(∃ (n : w64) (y : G.DoneItem) (osl : GoSlice) (L : List G.DoneItem) (fnd : Bool)
      (pre : List DoneItem),
      "i" ∷ i_ptr ↦ n ∗ "p" ∷ p_ptr ↦ y ∗ "out" ∷ out_ptr ↦ osl ∗ "found" ∷ found_ptr ↦ fnd ∗
      "Hout" ∷ osl ↦* L ∗ "Hcap" ∷ ownSliceCap G.DoneItem osl (DFrac.own 1) ∗
      "#HL" ∷ ([∗list] g;x ∈ L;pre, doneItemRO g x) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧
        (if fnd then bump ds m (sint.Z d) = pre ++ ds.drop (sint.nat n)
         else pre = ds.take (sint.nat n) ∧ pre.any (fun p => p.m.equal m) = false)⌝)
      $$ [i p out found Ho Hocap]
  · iexists _, _, _, _, false, []
    iframe
    isplitr
    · rw [List.replicate_zero]
      iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
    ipureintro
    refine ⟨by word, by word, ?_⟩
    simp
  wp_for IH
  obtain ⟨hn0, hn1, hpre⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < gs.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat n < ds.length := Hl ▸ Hlt
    obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x', Hx'⟩ : ∃ x', ds[sint.nat n]? = some x' := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    have hdrop : ds.drop (sint.nat n) = x' :: ds.drop (sint.nat n + 1) := by
      rw [List.drop_eq_getElem_cons Hlt']; rw [List.getElem?_eq_getElem Hlt'] at Hx'; cases Hx'; rfl
    have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => doneItemRO (GF := GF) g x) Hy Hx' $$ Hrel
    ihave #Hyx0 := Hyx
    iunfold doneItemRO at Hyx0
    icases Hyx0 with ⟨#HyM, %HyC⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) gs DFrac.discard y0 hn0 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    cases fnd
    · -- not yet found: `p.M.Equal(m)`
      obtain ⟨hpre1, hpre2⟩ := hpre
      try wp_auto
      rw [github_com.hashicorp.raft.examples.antithesis.check.Fact.TypeAssumptions.ptr_Equal_unfold.method_unfold]
      try wp_auto
      wp_apply wp_Equal $$ [HyM Hm]
      · iframe HyM Hm
      iintro -
      try wp_auto
      cases hc : x'.m.equal m
      · -- no match: `p` appended
        try wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
        · iframe
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _, _, false, pre ++ [x']
        iframe
        isplitr
        · iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ g x => doneItemRO (GF := GF) g x)) $$ HL
          iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ g x => doneItemRO (GF := GF) g x)).2
          iexact Hyx
        ipureintro
        refine ⟨by word, by word, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [hn1', List.take_add_one, Hx', hpre1]; simp
        · rw [List.any_append, hpre2]; simp [hc]
      · -- the first match: `DoneItem{M: p.M, C: p.C + d}`
        have hcd : sint.Z (y0.C' + d) = x'.c + sint.Z d := by
          have := hcs x' (List.mem_of_getElem? Hx')
          unfold bigOk at this; unfold numOk numBound at hd
          rw [← HyC]; rw [← HyC] at this; word
        try wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
        · iframe
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _, _, true, pre ++ [{ m := x'.m, c := x'.c + sint.Z d }]
        iframe
        isplitr
        · iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ g x => doneItemRO (GF := GF) g x)) $$ HL
          iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ g x => doneItemRO (GF := GF) g x)).2
          iunfold doneItemRO
          iframe HyM
          ipureintro; exact hcd
        ipureintro
        refine ⟨by word, by word, ?_⟩
        simp only [↓reduceIte]
        rw [hn1']
        have hds : ds = pre ++ ds.drop (sint.nat n) := by rw [hpre1, List.take_append_drop]
        rw [congrArg (fun l => bump l m (sint.Z d)) hds]
        rw [bump_append_left _ _ _ _ hpre2, hdrop, bump_cons_match _ _ _ _ hc]
        simp
    · -- found: `p` appended
      try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
      · iframe
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, true, pre ++ [x']
      iframe
      isplitr
      · iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ g x => doneItemRO (GF := GF) g x)) $$ HL
        iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ g x => doneItemRO (GF := GF) g x)).2
        iexact Hyx
      ipureintro
      refine ⟨by word, by word, ?_⟩
      simp only [↓reduceIte] at hpre ⊢
      rw [hpre, hdrop, hn1']; simp
  · have h1 : sint.Z n = sint.Z sl.len := by omega
    have hnx : sint.nat n = ds.length := by
      rw [← Hl, Hlen.1, show sint.nat n = (sint.Z n).toNat from rfl, h1]
    rw [hnx, List.drop_length] at hpre
    cases fnd
    · obtain ⟨hpre1, hpre2⟩ := hpre
      rw [List.take_length] at hpre1
      subst hpre1
      try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, -, -⟩
      · iframe
      try wp_auto
      imod ownSlice_persist $$ Hs1 with #Hs1
      imodintro
      iapply HΦ
      iunfold doneItemsRO
      iexists _
      iframe Hs1
      rw [show pre = pre ++ [] from (List.append_nil pre).symm, bump_append_left _ _ _ _ hpre2]
      simp only [List.append_nil]
      iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ g x => doneItemRO (GF := GF) g x)) $$ HL
      rw [show bump [] m (sint.Z d) = [{ m := m, c := sint.Z d }] from rfl]
      iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ g x => doneItemRO (GF := GF) g x)).2
      iunfold doneItemRO
      iframe Hm
      ipureintro; rfl
    · simp only [↓reduceIte, List.append_nil] at hpre
      try wp_auto
      imod ownSlice_persist $$ Hout with #Hout
      imodintro
      iapply HΦ
      iunfold doneItemsRO
      iexists L
      iframe Hout
      rw [hpre]
      iexact HL

end proof

end HraftCheck
end EtcdGrove
end Perennial
