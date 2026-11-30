/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.entriesOk`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.entriesOk
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.numOk

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.collector

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

set_option goose.wp.extras true

theorem entriesOk.wp_proof (wp_numOk : numOk.spec (GF := GF)) : entriesOk.spec (GF := GF) := by
  intro sl l
  wp_start as #Hs
  iunfold logRO at Hs
  icases Hs with ⟨%es, #Hes, %Hrel⟩
  have hl := Hrel.length_eq
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hes
  ihave IH : iprop(∃ (n : w64) (y : G.Entry),
      "i" ∷ i_ptr ↦ n ∗ "e" ∷ e_ptr ↦ y ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧
        EtcdGrove.HraftCheck.entriesOk (l.take (sint.nat n))⌝) $$ [i e]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    intro e he; simp at he
  wp_for IH
  obtain ⟨hn0, hn1, hok⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < es.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat n < l.length := hl ▸ Hlt
    obtain ⟨z, Hz⟩ : ∃ z, es[sint.nat n]? = some z := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x', Hx'⟩ : ∃ x', l[sint.nat n]? = some x' := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    have Hzx : entryRel z x' := by
      have h := forall₂_getElem' Hrel _ Hlt Hlt'
      rw [List.getElem?_eq_getElem Hlt] at Hz; rw [List.getElem?_eq_getElem Hlt'] at Hx'
      injection Hz with Hz; injection Hx' with Hx'
      rw [← Hz, ← Hx']; exact h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) es DFrac.discard z hn0 $$ [Hes] as -
    · isplitr
      · iexact Hes
      ipureintro; exact Hz
    try wp_auto
    wp_apply wp_numOk
    try wp_auto
    try simp only [← decide_not]
    wp_if_destruct
    · wp_for_post
      try wp_auto
      rw [show decide (EtcdGrove.HraftCheck.entriesOk l) = false by
        apply decide_eq_false
        intro h
        apply Hif
        rw [Hzx.1]
        exact h x' (List.mem_of_getElem? Hx')]
      iapply HΦ; itrivial
    · wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hx']
      intro e he
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact hok e he
      · subst he; rw [← Hzx.1]; exact Classical.not_not.mp Hif
  · have hnx : sint.nat n = l.length := by rw [← hl, Hlen.1]; word
    rw [hnx, List.take_length] at hok
    try wp_auto
    rw [show decide (EtcdGrove.HraftCheck.entriesOk l) = true from decide_eq_true hok]
    iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial
