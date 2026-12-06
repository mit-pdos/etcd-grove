/-
Lean-first (no Rocq counterpart).

The proof of `pairs`: the keys collected by `for range` (`wp_map_for_range`), sorted
(`sortStrings`), then each paired with its value; a sorted list of exactly the keys, paired with
their values, is `bktEnts` (`bktEnts_of_keys`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.pairs
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sortStrings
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

/-- The Go `Pair` of key `k` of `b`. -/
def pairOf (b : BktData) (k : GoString) : EPair := { Key' := k, Val' := (b !! k).getD [] }

theorem pairs.wp_proof (wp_sortStrings : sortStrings.spec (GF := GF) (hG := hG)) :
    pairs.spec (GF := GF) (hG := hG) := by
  intro l b dq
  wp_start as Hm
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (fun (keys : List GoString) (i : Int) => iprop(∃ (ksl : GoSlice) (x : GoString),
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗ "ks" ∷ ks_ptr ↦ ksl ∗ "Hsl" ∷ ksl ↦* keys.take i.toNat ∗
      "Hcap" ∷ ownSliceCap GoString ksl (DFrac.own 1) ∗ "k" ∷ k_ptr ↦ x)) $$ Hm
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [ks k]
  · iexists _, _
    simp only [named]
    iframe
    isplitr; · ipureintro; exact Int.le_refl _
    simp only [Int.toNat_zero, List.take_zero]
    isplitl; · iapply ownSlice_nil
    iapply ownSliceCap_nil
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [key]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists sl', key
    simp only [named]
    iframe
    isplitr; · ipureintro; omega
    have Htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
    rw [Htake]; iexact Hsl
  iintro HP Hm
  iNamed HP
  rw [Int.toNat_natCast, ← Hklen, List.take_length]
  try wp_auto
  wp_apply wp_sortStrings ksl keys $$ [$Hsl] as %ks ⟨Hsl, %Hks⟩
  try wp_auto
  ihave %Hksl := ownSlice_len _ _ _ $$ Hsl
  ihave HI : (∃ (j : w64) (psl : GoSlice) (x : GoString), "i" ∷ i_ptr ↦ j ∗ "ps" ∷ ps_ptr ↦ psl ∗
      "Hps" ∷ psl ↦* (ks.take (sint.nat j)).map (pairOf b) ∗
      "Hpcap" ∷ ownSliceCap EPair psl (DFrac.own 1) ∗ "k" ∷ k_ptr ↦ x ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z ksl.len⌝ : IProp GF) $$ [i ps k]
  · iexists W64 0, _, _
    iframe
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil]
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    ipureintro; word
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z ksl.len
  · (try simp only [decide_eq_true Hif, ↓reduceIte]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z ksl.len := ⟨Hj.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ks (sint.nat j) as key
    wp_apply wp_load_slice_index ksl (sint.Z j) ks _ key Hj.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hkey_lookup
    try wp_auto
    wp_apply wp_map_lookup1 $$ Hm as Hm
    try wp_auto
    wp_apply wp_slice_literal (V := EPair) [pairOf b key]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hps $Hpcap $Hsl2] as %psl' ⟨Hps, Hpcap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists j + W64 1, psl', key
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hkey_lookup]
    simp only [Option.toList_some, List.map_append, List.map_singleton]
    iframe
    ipureintro; word
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have hall : ks.take (sint.nat j) = ks := List.take_of_length_le (by word)
    rw [hall]
    iapply HΦ
    iframe
    unfold pairsOwn
    iexists ks.map (pairOf b)
    iframe
    ipureintro
    rw [List.map_map]
    exact bktEnts_of_keys b ks (fun k => by rw [Hks.1.mem_iff]; exact Hkset k)
      (Hks.1.nodup_iff.2 Hknodup) Hks.2

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
