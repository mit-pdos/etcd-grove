/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.entriesOf`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.entriesOf
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.entryOf

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace 

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

set_option goose.wp.extras true

theorem entriesOf.wp_proof (wp_entryOf : entryOf.spec (GF := GF)) : entriesOf.spec (GF := GF) := by
  intro sl k0 ents
  wp_start as #Hs
  iunfold logPtrsAt at Hs
  icases Hs with ⟨%ptrs, #Hp, %Hpl, #Hents⟩
  ihave %Hlen := ownSlice_len $$ Hp
  iapply wp_fupd
  wp_auto
  wp_apply (wp_slice_make3 (V := G.Entry) (W64 0) sl.len ⟨by word, by word⟩) as %o ⟨Ho, Hocap, -⟩
  try wp_auto
  ihave IH : iprop(∃ (n : w64) (y : Loc) (osl : GoSlice) (L : List G.Entry),
      "i" ∷ i_ptr ↦ n ∗ "l" ∷ l_ptr ↦ y ∗ "out" ∷ out_ptr ↦ osl ∗
      "Hout" ∷ osl ↦* L ∗ "Hcap" ∷ ownSliceCap G.Entry osl (DFrac.own 1) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧
        List.Forall₂ entryRel L (entsOf (ents.take (sint.nat n)))⌝) $$ [i l out Ho Hocap]
  · iexists _, _, _, _
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.replicate_zero]
    exact .nil
  wp_for IH
  obtain ⟨hn0, hn1, hrel⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < ptrs.length := by rw [Hlen.1]; word
    obtain ⟨p, Hpp⟩ : ∃ p, ptrs[sint.nat n]? = some p := ⟨_, List.getElem?_eq_getElem Hlt⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) ptrs DFrac.discard p hn0 $$ [Hp] as -
    · isplitr
      · iexact Hp
      ipureintro; exact Hpp
    try wp_auto
    ihave #He := BigSepL.bigSepL_lookup (Φ := fun j p => iprop(∃ e, ⌜ents[j]? = some e⌝ ∗
        github_com.hashicorp.raft.logPtr (GF := GF) p (k0 + j) e)) Hpp $$ Hents
    icases He with ⟨%e, %Hee, #He⟩
    wp_apply wp_entryOf p (k0 + sint.nat n) e $$ [He] as %g %Hg
    · iexact He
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
    iexists _, _, _, _
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hee]
    simp only [entsOf, List.map_append, Option.toList_some, List.map_cons, List.map_nil]
    exact List.Forall₂.append hrel (.cons Hg .nil)
  · have hnx : sint.nat n = ents.length := by rw [← Hpl, Hlen.1]; word
    rw [hnx, List.take_length] at hrel
    try wp_auto
    imod ownSlice_persist $$ Hout with #Hout
    imodintro
    iapply HΦ
    iunfold logRO
    iexists L
    iframe Hout
    ipureintro; exact hrel

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
