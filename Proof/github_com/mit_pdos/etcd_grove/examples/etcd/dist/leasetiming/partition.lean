/-
Lean-first (no Rocq counterpart).

The proof of `partition`: the loop's invariant, after the operations before the index (`pre`), is that
`idx` maps the keys of `pre` (`keysOf pre`, in the order of their first operation) to their
positions (`idxInv`) and `parts` holds, at each position, `pre`'s operations of that key
(`partOf pre`). At the end the parts are `(keysOf ops).map (partOf ops)`: each one's history is the
history restricted to its key (`histOf_partOf`), linearizable when the history is (`ltM_restrict`),
and there are at most `ks.length` of them (`keysOf_length_le`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- `parts_snoc_at` for any duplicate-free list of keys. -/
theorem parts_snoc_gen (pre : List Operation) (o : Operation) (ks : List GoString) (hnd : ks.Nodup)
    (i : Nat) (hi : ks[i]? = some (inKey o)) :
    ks.map (partOf (pre ++ [o])) = (ks.map (partOf pre)).set i (partOf pre (inKey o) ++ [o]) := by
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_map, List.getElem?_set]
  by_cases hn : i = n
  · subst hn
    have hlt : i < ks.length := (List.getElem?_eq_some_iff.1 hi).1
    have he : ks[i] = inKey o := (List.getElem?_eq_some_iff.1 hi).2
    simp [hlt, partOf_snoc, he]
  · simp only [hn, ite_false]
    cases hk : ks[n]? with
    | none => rfl
    | some k =>
      simp only [Option.map_some, partOf_snoc]
      have : ¬ inKey o = k := by
        intro he; subst he
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hk
        exact hn ((List.Nodup.getElem_inj hnd (hi := h1) (hj := h3)).1 (h2.trans h4.symm))
      simp [this]

theorem partOf_nil_of_not_mem (pre : List Operation) (k : GoString) (h : k ∉ keysOf pre) :
    partOf pre k = [] := by
  unfold partOf
  rw [List.filter_eq_nil_iff]
  intro o ho he
  exact h ((mem_keysOf pre k).2 ⟨o, ho, of_decide_eq_true he⟩)

theorem getElem?_idxOf_of_mem (ks : List GoString) (k : GoString) (h : k ∈ ks) :
    ks[ks.idxOf k]? = some k :=
  List.getElem?_eq_some_iff.2 ⟨List.idxOf_lt_length_of_mem h, List.getElem_idxOf _⟩

theorem w64_small (n : Nat) (h : n < 2 ^ 60) : sint.nat (W64 n) = n ∧ 0 ≤ sint.Z (W64 n) := by
  constructor <;> word

theorem w64_succ (j a : w64) (h : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z a) :
    sint.nat (j + W64 1) = sint.nat j + 1 ∧ sint.Z (j + W64 1) = sint.Z j + 1 := by
  constructor <;> word

theorem idx_bound (ii a : w64) (n : Nat) (h0 : 0 ≤ sint.Z ii) (h1 : sint.nat ii < n)
    (h2 : n = sint.nat a) (h3 : 0 ≤ sint.Z a) : sint.Z ii < sint.Z a := by
  word

theorem nat_lt_int (ii : w64) (n : Nat) (h0 : 0 ≤ sint.Z ii) (h : sint.nat ii < n) :
    sint.Z ii < n := by
  word

/-- The parts' slices, as `partSpec` states them. -/
theorem parts_own (ks : List GoString) : ∀ (psls : List GoSlice) (parts : List (List Operation)),
    (∀ p ∈ parts, ∀ o ∈ p, ioP ks o) →
    ([∗list] s;p ∈ psls;parts, s ↦* p ∗ ownSliceCap Operation s (DFrac.own 1)) ⊢
      [∗list] i ↦ s ∈ psls, ∃ p, ⌜parts[i]? = some p⌝ ∗ s ↦* p ∗ opsIoOk (ltS (GF := GF) ks) p := by
  intro psls
  induction psls with
  | nil =>
    intro parts _
    iintro -
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  | cons s psls ih =>
    intro parts hp
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%p, %parts', %he, ⟨Hs, -⟩, H⟩
    subst he
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [Hs]
    · iexists p
      isplitr
      · ipureintro; rfl
      iframe
      iapply (opsIoOk_iff ks p).2
      ipureintro
      exact hp p (by simp)
    · simp only [List.getElem?_cons_succ]
      iapply ih parts' (fun q hq => hp q (by simp [hq]))
      iexact H

theorem partition.wp_proof : partition.spec (GF := GF) (hG := hG) := by
  intro ks hks sl ops dq
  wp_start as ⟨Hs, #Hio, %Hh⟩
  ihave %Hl := ownSlice_len $$ Hs
  ihave %Hops := (opsIoOk_iff ks ops).1 $$ Hio
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := w64)) as %mref Hm
  ihave HI : (∃ (j : w64) (o0 : Operation) (m : GMap GoString w64) (psl : GoSlice)
      (psls : List GoSlice),
      "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ o0 ∗ "Hm" ∷ mref ↦$ m ∗ "parts" ∷ parts_ptr ↦ psl ∗
      "Hp" ∷ psl ↦* psls ∗ "Hpcap" ∷ ownSliceCap GoSlice psl (DFrac.own 1) ∗
      "Hparts" ∷ ([∗list] s;p ∈ psls;(keysOf (ops.take (sint.nat j))).map
          (partOf (ops.take (sint.nat j))), s ↦* p ∗ ownSliceCap Operation s (DFrac.own 1)) ∗
      "%Hm" ∷ ⌜idxInv m (keysOf (ops.take (sint.nat j)))⌝ ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i op Hm parts]
  · iexists W64 0, _, ∅, slice.nil, []
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    ihave Hn := ownSlice_nil (V := GoSlice) (GF := GF) (DFrac.own 1)
    ihave Hc := ownSliceCap_nil (V := GoSlice) (GF := GF)
    iframe
    isplitl [Hn]
    · iexact Hn
    isplitl [Hc]
    · iexact Hc
    isplitl []
    · rw [show keysOf ([] : List Operation) = [] from rfl, List.map_nil]
      iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
      iempintro
    ipureintro
    exact ⟨idxInv_empty, by word, by word⟩
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.Z j < sint.Z sl.len := by
      first | exact Hif | (have := GoGlobalContext.intoVal_inj_bool Hif; simpa using this)
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hlt⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ops (sint.nat j) as o
    wp_apply wp_load_slice_index sl (sint.Z j) ops dq o Hj.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Ho_lookup
    obtain ⟨x, y, hx, hy, hxk⟩ := Hops o (List.mem_of_getElem? Ho_lookup)
    have hko : inKey o = x.Key' := by
      unfold inKey; rw [hx]
      exact inKeyOf_box x (Input_intoVal_inj (sem := sem) (package_sem := package_sem))
    have Htake : ops.take (sint.nat (j + W64 1)) = ops.take (sint.nat j) ++ [o] := by
      rw [(w64_succ j sl.len Hb').1, List.take_add_one, Ho_lookup]
      rfl
    have hpre_len : (ops.take (sint.nat j)).length < 2 ^ 60 := by
      have := Hh.1; simp only [List.length_take]; omega
    have hks_len : (keysOf (ops.take (sint.nat j))).length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (keysOf_length_ops _) hpre_len
    rw [hx]
    wp_auto
    wp_apply wp_map_lookup2 go.string go.int mref m x.Key' (DFrac.own 1) $$ Hm as Hm
    ihave %HlenP := BigSepL2.bigSepL2_length (PROP := IProp GF) $$ Hparts
    rw [List.length_map] at HlenP
    obtain ⟨pre, hpre⟩ : ∃ pre, ops.take (sint.nat j) = pre := ⟨_, rfl⟩
    rw [hpre] at Hm HlenP hpre_len hks_len Htake ⊢
    have hks1 : (keysOf (pre ++ [o])).length < 2 ^ 60 := by
      have h1 := keysOf_length_ops (pre ++ [o])
      have h2 : (pre ++ [o]).length ≤ ops.length := by rw [← Htake, List.length_take]; omega
      have := Hh.1
      omega
    wp_join iprop(∃ (m' : GMap GoString w64) (psl' : GoSlice) (psls' : List GoSlice) (ii : w64),
        "Hm" ∷ mref ↦$ m' ∗ "parts" ∷ parts_ptr ↦ psl' ∗ "Hp" ∷ psl' ↦* psls' ∗
        "Hpcap" ∷ ownSliceCap GoSlice psl' (DFrac.own 1) ∗
        "Hparts" ∷ ([∗list] s;p ∈ psls';(keysOf (pre ++ [o])).map (partOf pre),
          s ↦* p ∗ ownSliceCap Operation s (DFrac.own 1)) ∗
        "i" ∷ i_ptr ↦ ii ∗ "k" ∷ k_ptr ↦ x.Key' ∗ "idx" ∷ idx_ptr ↦ mref ∗
        "%Hmi" ∷ ⌜idxInv m' (keysOf (pre ++ [o])) ∧
          (keysOf (pre ++ [o]))[sint.nat ii]? = some x.Key' ∧ 0 ≤ sint.Z ii⌝)
      at (if: _ then _ else _) with [Hm parts Hp Hpcap Hparts i k idx]
      as ⟨%m', %psl', %psls', %ii, Hm, parts, Hp, Hpcap, Hparts, i, k, idx, %Hmi⟩
    · ihave %HlenS := ownSlice_len $$ Hp
      by_cases hmem : x.Key' ∈ keysOf pre
      · have hidx := List.idxOf_lt_length_of_mem hmem
        have hl : m !! x.Key' = some (W64 ((keysOf pre).idxOf x.Key')) := by
          rw [show m !! x.Key' = m.lookup x.Key' from rfl, Hm, if_pos hmem]
        have hks1e : keysOf (pre ++ [o]) = keysOf pre := by
          rw [keysOf_snoc, hko, if_pos hmem]
        rw [hl]
        simp only [Option.isSome_some, Option.getD_some, decide_true]
        wp_auto
        isplitl []
        · ipureintro; rfl
        iexists m, psl, psls, W64 ((keysOf pre).idxOf x.Key')
        rw [hks1e]
        iframe
        ipureintro
        have hw := w64_small ((keysOf pre).idxOf x.Key') (by omega)
        refine ⟨Hm, ?_, hw.2⟩
        rw [hw.1]
        exact getElem?_idxOf_of_mem _ _ hmem
      · have hl : m !! x.Key' = none := by
          rw [show m !! x.Key' = m.lookup x.Key' from rfl, Hm, if_neg hmem]
        have hks1e : keysOf (pre ++ [o]) = keysOf pre ++ [x.Key'] := by
          rw [keysOf_snoc, hko, if_neg hmem]
        rw [hl]
        wp_auto
        wp_apply wp_mapInsert go.string mref m x.Key' psl.len $$ Hm as Hm
        (try wp_auto)
        wp_apply wp_slice_literal (l := [slice.nil])
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hl1, _⟩
        wp_apply wp_slice_append $$ [$Hp $Hpcap $Hl1] as %p1 ⟨Hp1, Hp1cap, -⟩
        (try wp_auto)
        isplitl []
        · ipureintro; rfl
        iexists GMap.insert x.Key' psl.len m, p1, psls ++ [slice.nil], psl.len
        rw [hks1e, List.map_append, List.map_singleton, partOf_nil_of_not_mem pre x.Key' hmem]
        ihave Hn := ownSlice_nil (V := Operation) (GF := GF) (DFrac.own 1)
        ihave Hc := ownSliceCap_nil (V := Operation) (GF := GF)
        have hlenW : psl.len = W64 (keysOf pre).length := by
          have := w64_small (keysOf pre).length hks_len
          apply BitVec.eq_of_toInt_eq
          rw [← HlenP] at this ⊢
          word
        isplitl [Hm]
        · rw [hlenW]; iexact Hm
        isplitl [parts]
        · iexact parts
        isplitl [Hp1]
        · iexact Hp1
        isplitl [Hp1cap]
        · iexact Hp1cap
        isplitl [Hparts Hn Hc]
        · iapply (BigSepL2.bigSepL2_snoc (PROP := IProp GF)).2
          isplitl [Hparts]
          · iexact Hparts
          · isplitl [Hn]
            · iexact Hn
            · iexact Hc
        iframe
        ipureintro
        have hw := w64_small (keysOf pre).length hks_len
        refine ⟨?_, ?_, ?_⟩
        · rw [hlenW]; exact idxInv_insert m (keysOf pre) x.Key' Hm hmem
        · rw [hlenW, hw.1]; simp
        · rw [hlenW]; exact hw.2
    obtain ⟨Hmi1, hii, hii0⟩ := Hmi
    ihave %HlenP' := BigSepL2.bigSepL2_length (PROP := IProp GF) $$ Hparts
    ihave %HlenS' := ownSlice_len $$ Hp
    rw [List.length_map] at HlenP'
    have hiin : sint.nat ii < psls'.length := by
      rw [HlenP']; exact (List.getElem?_eq_some_iff.1 hii).1
    have hlt : sint.Z ii < sint.Z psl'.len := idx_bound ii psl'.len psls'.length hii0 hiin HlenS'.1 HlenS'.2
    have Hb2 : 0 ≤ sint.Z ii ∧ sint.Z ii < sint.Z psl'.len := ⟨hii0, hlt⟩
    simp only [Hb2, _root_.and_self, ↓reduceIte]
    list_elem psls' (sint.nat ii) as s0
    have hP : ((keysOf (pre ++ [o])).map (partOf pre))[sint.nat ii]? = some (partOf pre x.Key') := by
      simp [hii]
    wp_apply wp_load_slice_index psl' (sint.Z ii) psls' (DFrac.own 1) s0 hii0 $$ [Hp] as Hp
    · iframe; ipureintro; exact Hs0_lookup
    icases BigSepL2.bigSepL2_insert_acc Hs0_lookup hP $$ Hparts with ⟨⟨Hs0, Hs0cap⟩, Hback⟩
    (try wp_auto)
    wp_apply wp_slice_literal (l := [o])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    wp_apply wp_slice_append $$ [$Hs0 $Hs0cap $Hl1] as %s1 ⟨Hs1, Hs1cap, -⟩
    (try wp_auto)
    simp only [Hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index psl' (sint.Z ii) psls' s1 $$ [Hp] as Hp
    · iframe; ipureintro; exact ⟨hii0, nat_lt_int ii _ hii0 hiin⟩
    ihave Hparts := Hback $$ [Hs1 Hs1cap]
    · iframe
    have hsnoc := parts_snoc_gen pre o _ (keysOf_nodup _) _ (by rw [hko]; exact hii)
    rw [hko] at hsnoc
    rw [← hsnoc]
    rw [← Htake]
    wp_for_post
    iframe
    iexists j + W64 1, o, m', psl', psls'.set (sint.nat ii) s1
    iframe
    ipureintro
    refine ⟨Htake ▸ Hmi1, ?_⟩
    have := (w64_succ j sl.len Hb').2
    omega
  · -- the end: every operation is in its part
    have hj : sint.nat j = ops.length := by
      have : sint.Z j = sint.Z sl.len := Int.le_antisymm Hj.2 (Int.not_lt.1 Hif)
      rw [Hl.1]; word
    have htk : List.take (sint.nat j) ops = ops := by rw [hj, List.take_length]
    rw [htk] at Hm ⊢
    ihave %Hlen := BigSepL2.bigSepL2_length (PROP := IProp GF) $$ Hparts
    have hkey : ∀ o ∈ ops, inKey o ∈ ks := by
      intro o ho
      obtain ⟨x, y, hx, hy, hxk⟩ := Hops o ho
      have : inKey o = x.Key' := by
        unfold inKey; rw [hx]
        exact inKeyOf_box x (Input_intoVal_inj (sem := sem) (package_sem := package_sem))
      rw [this]; exact hxk
    have hbox : ∀ o ∈ ops, ∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y := by
      intro o ho
      obtain ⟨x, y, hx, hy, -⟩ := Hops o ho
      exact ⟨x, y, hx, hy⟩
    iapply HΦ
    iexists psls, (keysOf ops).map (partOf ops)
    isplitl [Hp]
    · iexact Hp
    isplitl [Hs]
    · iexact Hs
    isplitr
    · ipureintro
      refine ⟨Hlen, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
        refine ⟨?_, fun o ho => Hh.2 o (List.mem_filter.1 ho).1⟩
        have := List.length_filter_le (fun o => decide (inKey o = k)) ops
        have := Hh.1
        unfold partOf; omega
      · intro hlin p hp
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
        rw [histOf_partOf (sem := sem) (package_sem := package_sem) ops hbox k]
        exact ltM_restrict k hlin
      · have := keysOf_length_le ops ks hkey
        rw [List.length_map]; omega
    · have hpo : ∀ p ∈ (keysOf ops).map (partOf ops), ∀ o ∈ p, ioP ks o := by
        intro p hp o ho
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
        exact Hops o (List.mem_filter.1 ho).1
      iapply parts_own ks psls ((keysOf ops).map (partOf ops)) hpo
      iexact Hparts

end proof

end leasetiming
end EtcdGrove
end Perennial
