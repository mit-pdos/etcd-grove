/-
Lean-first (no Rocq counterpart).

The proof of `dump`: the names collected by `for range` over the state map, sorted
(`sortStrings`), then each paired with its bucket's entries (`pairs`); a sorted list of exactly the
names is `dumpA`'s order (`dumpA_of_keys`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dump
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sortStrings
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.pairs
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

/-- The bucket of name `n` of `D` (empty if none). -/
abbrev bucketOf (D : Data) (n : GoString) : BktData := (D !! n).getD ∅

/-- The bucket of name `n` with its entries. -/
abbrev bktEntOf (D : Data) (n : GoString) : GoString × List BoltEnt := (n, bktEnts (bucketOf D n))

theorem dump.wp_proof (wp_sortStrings : sortStrings.spec (GF := GF) (hG := hG))
    (wp_pairs : pairs.spec (GF := GF) (hG := hG)) :
    dump.spec (GF := GF) (hG := hG) := by
  intro l D dq
  wp_start as Hst
  unfold stateOwn
  icases Hst with ⟨%M, Hm, %Hdom, #Hbk⟩
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (fun (keys : List GoString) (i : Int) => iprop(∃ (ksl : GoSlice) (x : GoString),
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗ "names" ∷ names_ptr ↦ ksl ∗ "Hsl" ∷ ksl ↦* keys.take i.toNat ∗
      "Hcap" ∷ ownSliceCap GoString ksl (DFrac.own 1) ∗ "k" ∷ k_ptr ↦ x)) $$ Hm
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [names k]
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
  have Hmem : ∀ k, k ∈ ks ↔ (D !! k).isSome := fun k => by
    rw [Hks.1.mem_iff, Hkset k, Hdom k]
  ihave HI : (∃ (j : w64) (bsl : GoSlice) (x : GoString) (bks : List EBkt),
      "i" ∷ i_ptr ↦ j ∗ "bs" ∷ bs_ptr ↦ bsl ∗ "Hbs" ∷ bsl ↦* bks ∗
      "Hbks" ∷ ([∗list] bk;e ∈ bks;(ks.take (sint.nat j)).map (bktEntOf D), bktOwn (DFrac.own 1) bk e) ∗
      "Hbcap" ∷ ownSliceCap EBkt bsl (DFrac.own 1) ∗ "n" ∷ n_ptr ↦ x ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z ksl.len⌝ : IProp GF) $$ [i bs n]
  · iexists W64 0, _, _, []
    iframe
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil]
    isplitl; · iapply ownSlice_nil
    simp only [named]
    isplitr; · iapply BigSepL2.bigSepL2_nil.2; iempintro
    isplitl; · iapply ownSliceCap_nil
    ipureintro; word
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z ksl.len
  · (try simp only [decide_eq_true Hif, ↓reduceIte]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z ksl.len := ⟨Hj.1, Hif⟩
    try simp only [decide_true, ↓reduceIte]
    try wp_auto
    try simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ks (sint.nat j) as key
    wp_apply wp_load_slice_index ksl (sint.Z j) ks _ key Hj.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hkey_lookup
    try wp_auto
    wp_apply (wp_map_lookup1 (V := GoMap)) $$ Hm as Hm
    have HkD : (D !! key).isSome := (Hmem key).1 (List.mem_of_getElem? Hkey_lookup)
    obtain ⟨ml, Hml⟩ : ∃ ml, M !! key = some ml :=
      Option.isSome_iff_exists.1 (by rw [Hdom]; exact HkD)
    ihave Hb := Hbk $$ %key %ml %Hml
    icases Hb with ⟨%bk, %Hbkey, #Hbml⟩
    rw [Hml, Option.getD_some]
    wp_apply wp_pairs ml bk DFrac.discard $$ [$Hbml] as %psl ⟨-, Hpsl⟩
    try wp_auto
    wp_apply wp_slice_literal (V := EBkt) [{ Name' := key, Pairs' := psl }]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hbs $Hbcap $Hsl2] as %bsl' ⟨Hbs, Hbcap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists j + W64 1, bsl', key, bks ++ [{ Name' := key, Pairs' := psl }]
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hkey_lookup]
    simp only [Option.toList_some, List.map_append, List.map_singleton]
    iframe
    isplitl [Hpsl]
    · iapply BigSepL2.bigSepL2_singleton.2
      unfold bktOwn
      simp only [bktEntOf, bucketOf, Hbkey, Option.getD_some]
      iframe
    ipureintro; word
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have Hft : ¬ ((#false : val) = #true) := fun h => Bool.false_ne_true (go.intoVal_inj h)
    try (rw [decide_eq_false Hft]; simp only [Bool.false_eq_true, ↓reduceIte])
    try wp_auto
    have hall : ks.take (sint.nat j) = ks := List.take_of_length_le (by word)
    rw [hall]
    iapply HΦ
    isplitl [Hm]
    · iexists M
      iframe
      isplitr
      · ipureintro; exact Hdom
      iexact Hbk
    unfold dumpOwn
    iexists bks
    iframe
    rw [← dumpA_of_keys D ks (bucketOf D) Hmem (Hks.1.nodup_iff.2 Hknodup) Hks.2
      (fun k v h => by simp [bucketOf, h])]
    iexact Hbks

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
