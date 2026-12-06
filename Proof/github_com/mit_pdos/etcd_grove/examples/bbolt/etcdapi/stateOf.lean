/-
Lean-first (no Rocq counterpart).

The proof of `stateOf`: a loop over the buckets, each built by an inner loop over its entries
(`bktOfA` of a prefix), persisted, and stored under its name (`stateOfA` of a prefix).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.stateOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem stateOf.wp_proof : stateOf.spec (GF := GF) (hG := hG) := by
  intro sl d dq
  wp_start as Hd
  unfold dumpOwn bktOwn
  icases Hd with ⟨%bks, Hsl, Hbks⟩
  ihave %Hl := ownSlice_len $$ Hsl
  ihave %Hld := BigSepL2.bigSepL2_length $$ Hbks
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoMap)) as %sm Hsm
  try wp_auto
  ihave HI : (∃ (j : w64) (bv : EBkt) (Ms : GMap GoString GoMap),
      "i" ∷ i_ptr ↦ j ∗ "b" ∷ b_ptr ↦ bv ∗ "Hsm" ∷ sm ↦$ Ms ∗
      "%Hdom" ∷ ⌜∀ n, (Ms !! n).isSome = (stateOfA (d.take (sint.nat j)) !! n).isSome⌝ ∗
      "#Hbk" ∷ □ (∀ (n : GoString) (ml : GoMap), ⌜Ms !! n = some ml⌝ →
        ∃ bk, ⌜stateOfA (d.take (sint.nat j)) !! n = some bk⌝ ∗ ml ↦$□ bk) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i b Hsm]
  · iexists W64 0, _, ∅
    iframe
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    isplitr
    · ipureintro; intro n; rfl
    isplitr
    · imodintro; iintro %n %ml %h; simp at h
    ipureintro; word
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z sl.len
  · (try simp only [decide_eq_true Hif, ↓reduceIte]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hif⟩
    try simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem bks (sint.nat j) as w
    list_elem d (sint.nat j) as e
    wp_apply wp_load_slice_index sl (sint.Z j) bks _ w Hj.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hw_lookup
    try wp_auto
    ihave Hx := BigSepL2.bigSepL2_lookup_acc (Φ := fun _ b e => iprop(⌜b.Name' = e.1⌝ ∗
      pairsOwn (GF := GF) dq b.Pairs' e.2)) Hw_lookup He_lookup $$ Hbks
    icases Hx with ⟨⟨%Hna, Hpo⟩, Hbks⟩
    unfold pairsOwn
    icases Hpo with ⟨%ps, Hps, %Hpse⟩
    ihave %Hlp := ownSlice_len $$ Hps
    wp_apply (wp_map_make1 (K := GoString) (V := GoString)) as %mm Hmm
    try wp_auto
    have Hle : e.2.length = sint.nat w.Pairs'.len := by rw [← Hpse, List.length_map]; exact Hlp.1
    ihave HJ : (∃ (k : w64) (pv : EPair), "i" ∷ i_ptr ↦ k ∗ "p" ∷ p_ptr ↦ pv ∗
        "Hmm" ∷ mm ↦$ bktOfA (e.2.take (sint.nat k)) ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z w.Pairs'.len⌝ : IProp GF) $$ [i p Hmm]
    · iexists W64 0, _
      iframe
      ipureintro; word
    wp_for HJ
    by_cases Hif2 : sint.Z k < sint.Z w.Pairs'.len
    · (try simp only [decide_eq_true Hif2, ↓reduceIte]); wp_pures; cleanup_bool_decide
      (try wp_auto); cleanup_bool_decide
      have Hb2 : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z w.Pairs'.len := ⟨Hk.1, Hif2⟩
      try simp only [Hb2, _root_.and_self, ↓reduceIte]
      list_elem ps (sint.nat k) as pp
      wp_apply wp_load_slice_index w.Pairs' (sint.Z k) ps _ pp Hk.1 $$ [Hps] as Hps
      · iframe; ipureintro; exact Hpp_lookup
      try wp_auto
      wp_apply wp_mapInsert $$ Hmm as Hmm
      try wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, pp
      have He2 : e.2[sint.nat k]? = some (entOf pp) := by
        rw [← Hpse, List.getElem?_map, Hpp_lookup]; rfl
      rw [show sint.nat (k + W64 1) = sint.nat k + 1 by word, bktOfA_take_succ _ _ _ He2]
      iframe
      ipureintro; word
    · (try simp only [decide_eq_false Hif2, Bool.false_eq_true, ↓reduceIte]); wp_pures
      cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
      have hall : e.2.take (sint.nat k) = e.2 := List.take_of_length_le (by rw [Hle]; word)
      rw [hall]
      imod ownMap_persist $$ Hmm with #Hmm
      wp_apply wp_mapInsert $$ Hsm as Hsm
      try wp_auto
      wp_for_post
      ihave Hbks := Hbks $$ [Hps]
      · iframe; ipureintro; first | exact ⟨Hna, Hpse⟩ | exact Hpse
      iframe
      iexists j + W64 1, w, GMap.insert w.Name' mm Ms
      have Hst := stateOfA_take_succ d (sint.nat j) e He_lookup
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, Hst]
      iframe
      isplitr
      · ipureintro
        intro n
        rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff, ← Hna]
        by_cases hn : w.Name' = n
        · simp [hn]
        · simp only [hn, ↓reduceIte]; exact Hdom n
      isplitr
      · imodintro
        iintro %n %ml %Hml
        rw [GMap.lookup_insert_eq_iff] at Hml
        by_cases hn : w.Name' = n
        · simp only [hn, ↓reduceIte, Option.some.injEq] at Hml
          subst Hml
          iexists bktOfA e.2
          isplitr
          · ipureintro; rw [GMap.lookup_insert_eq_iff, ← Hna]; simp [hn]
          iexact Hmm
        · simp only [hn, ↓reduceIte] at Hml
          ihave Hx := Hbk $$ %n %ml %Hml
          icases Hx with ⟨%bk, %Hbk1, #Hbk2⟩
          iexists bk
          isplitr
          · ipureintro; rw [GMap.lookup_insert_eq_iff, ← Hna]; simp [hn, Hbk1]
          iexact Hbk2
      ipureintro; word
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have hall : d.take (sint.nat j) = d := List.take_of_length_le (by rw [← Hld]; word)
    rw [hall] at Hdom
    iapply HΦ
    isplitl [Hsl Hbks]
    · iexists bks; iframe
    unfold stateOwn
    iexists Ms
    iframe
    isplitr
    · ipureintro; exact Hdom
    rw [hall]
    iexact Hbk

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
