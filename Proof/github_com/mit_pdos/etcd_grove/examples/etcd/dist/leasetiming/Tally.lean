/-
Lean-first (no Rocq counterpart).

The proof of `Tally` (`Spec/.../dist/leasetiming/Tally.lean`): `at` keeps, through both loops, entries in
`[0, len(h)]`, so `h[j-1]` is in bounds; every operation's input and output are boxed (`opsIoOk_iff`), so the
type assertions hold. The counters wrap (no check) and `last` is any map.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Tally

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

theorem w64_succ' (j a : w64) (h : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z a) :
    sint.nat (j + W64 1) = sint.nat j + 1 ∧ sint.Z (j + W64 1) = sint.Z j + 1 := by
  constructor <;> word

/-- `at`'s entries stay in `[0, n]` under a store of one in range. -/
theorem atOk_set (atv : List w64) (n : Nat) (k : Nat) (v : w64)
    (h : ∀ x ∈ atv, 0 ≤ sint.Z x ∧ sint.Z x ≤ n) (hv : 0 ≤ sint.Z v ∧ sint.Z v ≤ n) :
    ∀ x ∈ atv.set k v, 0 ≤ sint.Z x ∧ sint.Z x ≤ n := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h' | h'
  · exact h x h'
  · subst h'; exact hv

set_option maxHeartbeats 1600000 in
theorem Tally.wp_proof : Tally.spec (GF := GF) (hG := hG) := by
  intro ks sl ops dq caches
  wp_start as ⟨Hs, #Hio, %Hlen⟩
  ihave %Hl := ownSlice_len $$ Hs
  ihave %Hops := (opsIoOk_iff ks ops).1 $$ Hio
  wp_auto
  wp_apply (wp_slice_make2 (V := w64) (W64 2 * sl.len + W64 2)) as %asl ⟨Ha, Hacap⟩
  · ipureintro; word
  (try wp_auto)
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64) => iu
  irename : (at_ptr ↦ asl) => Hatp
  ihave HI : (∃ (j : w64) (o0 : Operation) (iv : w64) (atv : List w64),
      "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ o0 ∗ "iu" ∷ iu_ptr ↦ iv ∗ "Ha" ∷ asl ↦* atv ∗
      "%Hat" ∷ ⌜∀ v ∈ atv, 0 ≤ sint.Z v ∧ sint.Z v ≤ ops.length⌝ ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i op iu Ha]
  · iexists W64 0, _, _, _
    iframe
    ipureintro
    refine ⟨?_, by word, by word⟩
    intro v hv
    rw [List.eq_of_mem_replicate hv, show (zero_val w64) = W64 0 from rfl]
    word
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.Z j < sint.Z sl.len := by
      exact Hif
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hlt⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ops (sint.nat j) as o
    wp_apply wp_load_slice_index sl (sint.Z j) ops dq o Hj.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Ho_lookup
    (try wp_auto)
    ihave %Hal := ownSlice_len $$ Ha
    have Hsucc := w64_succ' j sl.len Hb'
    wp_if_destruct
    · wp_if_destruct
      · -- in range: `at[op.Call] = i + 1`
        have hc0 : 0 ≤ sint.Z o.Call' := by word
        have hc1 : sint.Z o.Call' < atv.length := by
          rename_i hlt0 _
          have := Hal.1
          word
        (try wp_auto)
        simp only [hc0, true_and, show sint.Z o.Call' < sint.Z asl.len by word, ↓reduceIte]
        wp_apply wp_store_slice_index asl (sint.Z o.Call') atv (j + W64 1) $$ [Ha] as Ha
        · iframe; ipureintro; exact ⟨hc0, hc1⟩
        wp_for_post
        iframe
        iexists j + W64 1, o, j, _
        iframe
        ipureintro
        refine ⟨atOk_set _ _ _ _ Hat ⟨by word, by word⟩, by word, by word⟩
      · (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, o, j, atv
        iframe
        ipureintro
        exact ⟨Hat, by word, by word⟩
    · (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, o, j, atv
      iframe
      ipureintro
      exact ⟨Hat, by word, by word⟩
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := w64)) as %mref Hm
  (try wp_auto)
  ihave %Hal := ownSlice_len $$ Ha
  ihave HJ : (∃ (k jv : w64) (nv : Counts) (m : GMap GoString w64),
      "i" ∷ i_ptr ↦ k ∗ "j" ∷ j_ptr ↦ jv ∗ "n" ∷ n_ptr ↦ nv ∗ "Hm" ∷ mref ↦$ m ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z asl.len⌝ : IProp GF) $$ [i j n Hm]
  · iexists W64 0, _, _, _
    iframe
    ipureintro
    word
  wp_for HJ
  wp_if_destruct
  · have Hlt : sint.Z k < sint.Z asl.len := by exact Hif
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z asl.len := ⟨Hk.1, Hlt⟩
    have Hsucc := w64_succ' k asl.len Hb'
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem atv (sint.nat k) as v
    wp_apply wp_load_slice_index asl (sint.Z k) atv (DFrac.own 1) v Hk.1 $$ [Ha] as Ha
    · iframe; ipureintro; exact Hv_lookup
    (try wp_auto)
    have Hvr := Hat v (List.mem_of_getElem? Hv_lookup)
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      iframe
      iexists k + W64 1, W64 0, nv, m
      iframe
      ipureintro
      word
    (try wp_auto)
    have Hv1 : 0 ≤ sint.Z (v - W64 1) ∧ sint.Z (v - W64 1) < sint.Z sl.len := by
      have : sint.Z v ≠ 0 := fun h => Hif (by word)
      word
    simp only [Hv1, _root_.and_self, ↓reduceIte]
    list_elem ops (sint.nat (v - W64 1)) as o
    wp_apply wp_load_slice_index sl (sint.Z (v - W64 1)) ops dq o Hv1.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Ho_lookup
    obtain ⟨x, y, hx, hy, -⟩ := Hops o (List.mem_of_getElem? Ho_lookup)
    rw [hx]
    (try wp_auto)
    rw [hy]
    (try wp_auto)
    cases hu : y.Unknown'
    all_goals (try wp_auto)
    iterate 14 (all_goals (try (first
      | iexact Hm
      | (wp_apply (wp_mapInsert (K := GoString) (V := w64) go.string mref _ x.Key' _) $$ [Hm] as Hm)
      | (wp_apply (wp_map_lookup1 (K := GoString) (V := w64) go.string go.int mref _ x.Key' (DFrac.own 1))
          $$ [Hm] as Hm)
      | wp_if_destruct
      | wp_auto)))
    all_goals wp_for_post
    all_goals iframe
    all_goals iexists k + W64 1, v, _, _
    all_goals iframe
    all_goals ipureintro
    all_goals word
  (try wp_auto)
  iapply HΦ
  iexact Hs

end proof

end leasetiming
end EtcdGrove
end Perennial
