/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/newestSnapshotEntry.lean` (bootstrap restart S1,
2026-11-29). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newestSnapshotEntry
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads** (a copy of `bootstrapRaftFromCluster.lean`'s). -/
private theorem wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

private instance walSnapsAt_persistent (ps : List Loc) (snaps : List (w64 × w64)) :
    Persistent (walSnapsAt (GF := GF) ps snaps) := by unfold walSnapsAt; infer_instance

/-- A record's getter fact, from the records' list. -/
private theorem walSnapsAt_lookup (ps : List Loc) (snaps : List (w64 × w64)) (k : Nat) (p : Loc)
    (hp : ps[k]? = some p) :
    walSnapsAt (GF := GF) ps snaps ⊢ walSnapIdTerm p (snaps.getD k (W64 0, W64 0)) := by
  unfold walSnapsAt
  iintro #H
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  have hk : k < snaps.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hp).1
  ihave Hk := BigSepL2.bigSepL2_lookup hp (List.getElem?_eq_getElem hk) $$ H
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  iexact Hk

attribute [-instance] pure_wp_slice_for_range in
theorem newestSnapshotEntry.wp_proof
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG)) :
    newestSnapshotEntry.spec (GF := GF) (hG := hG) := by
  intro sl ps snaps
  wp_start as ⟨#Hsl, #Hsn⟩
  ihave %hl : ⌜ps.length = snaps.length⌝ $$ []
  · unfold walSnapsAt; iapply BigSepL2.bigSepL2_length $$ Hsn
  ihave %Hsll := ownSlice_len $$ Hsl
  wp_auto
  wp_apply (wp_slice_for_range_ro _ sl ps DFrac.discard _
    (fun j => iprop(∃ (x : Loc) (iv : w64), idx_ptr ↦ W64 (((List.range j).foldl (newestSnapStep snaps) 0 : Nat) : Int) ∗
      s_ptr ↦ x ∗ i_ptr ↦ iv ∗ walSnaps_ptr ↦ sl ∗
      ⌜(List.range j).foldl (newestSnapStep snaps) 0 < max j 1⌝))) $$ Hsl [idx s i walSnaps]
  · iexists _, _
    iframe
    ipureintro; simp
  · imodintro
    iintro %j %x %hx ⟨%x0, %iv, idx, s, i, walSnaps, %hf⟩ #Hsl'
    have hj : j < ps.length := (List.getElem?_eq_some_iff.1 hx).1
    generalize hfd : (List.range j).foldl (newestSnapStep snaps) 0 = f at hf
    have hfl : f < ps.length := by omega
    obtain ⟨y, hy⟩ : ∃ y, ps[f]? = some y := ⟨_, List.getElem?_eq_getElem hfl⟩
    ihave #Hx := walSnapsAt_lookup ps snaps j x hx $$ Hsn
    ihave #Hy := walSnapsAt_lookup ps snaps f y hy $$ Hsn
    wp_auto
    wp_apply (hGI x _) $$ [Hx]
    · iexact Hx
    iintro -
    wp_auto
    have hf0 : 0 ≤ sint.Z (W64 (f : Int)) := by word
    have hfs : (sint.Z (W64 (f : Int))).toNat = f := by word
    have hfb : 0 ≤ sint.Z (W64 (f : Int)) ∧ sint.Z (W64 (f : Int)) < sint.Z sl.len := by
      obtain ⟨h1, h2⟩ := Hsll; constructor <;> word
    simp only [hfb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
      sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl'] as -
    · iframe #; ipureintro; rw [hfs]; exact hy
    wp_apply (hGI y _) $$ [Hy]
    · iexact Hy
    iintro -
    have hstep := newestSnap_fold_succ snaps j
    rw [hfd] at hstep
    by_cases hge : uint.nat (snaps.getD f (W64 0, W64 0)).1 ≤ uint.nat (snaps.getD j (W64 0, W64 0)).1
    · rw [show newestSnapStep snaps f j = j by unfold newestSnapStep; exact if_pos hge] at hstep
      have hc : uint.Z (snaps.getD f (W64 0, W64 0)).1 ≤ uint.Z (snaps.getD j (W64 0, W64 0)).1 := by word
      wp_auto
      simp only [decide_eq_true hc, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iframe #
      isplitr
      · ipureintro; rfl
      iexists x, (W64 (j : Int))
      rw [hstep]
      iframe
      ipureintro; omega
    · rw [show newestSnapStep snaps f j = f by unfold newestSnapStep; exact if_neg hge] at hstep
      have hc : ¬ uint.Z (snaps.getD f (W64 0, W64 0)).1 ≤ uint.Z (snaps.getD j (W64 0, W64 0)).1 := by word
      wp_auto
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iframe #
      isplitr
      · ipureintro; rfl
      iexists x, (W64 (j : Int))
      rw [hstep]
      iframe
      ipureintro; omega
  iintro ⟨%x, %iv, idx, s, i, walSnaps, %hf⟩ -
  wp_auto
  unfold newestSnapIdx
  rw [← hl]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
