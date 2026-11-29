/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/splitImages.lean`. Lean-first (no Rocq
counterpart): the images built on copies of `before` (`ownImage_to_pt`, `ownImage_of_pt`), encoded with
`before`'s hard state and appended to the result (each byte slice owned); the chunks' loop keeps the cut
points so far, increasing, the last one `c`.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitImages
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.snapSplit
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.entsSplit
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.encodeWith
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.image__applySnapshot
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.image__append
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.below
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Stats__add
public import KvRaft.Proof.go_etcd_io.raft.v3.LemmasEnts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- The first `c` entries of a read-only entry slice, as `ents[:c]` slices it. -/
theorem entsRO_take (sl : GoSlice) (es : List EntryM) (c : w64) (hc : sint.Z c ≤ sint.Z sl.len)
    (hc0 : 0 ≤ sint.Z c) :
    entsRO (GF := GF) sl es ⊢ entsRO (slice.slice sl Loc (W64 0) c) (es.take (sint.nat c)) := by
  iintro #H
  iunfold entsRO at H
  iunfold entsPts at H
  icases H with ⟨%ls, #Hls, #Hbig⟩
  icases (ownSlice_slice (W64 0) c sl DFrac.discard ls ⟨by decide, by word, hc⟩).1 $$ Hls
    with ⟨-, #Hs, -⟩
  ihave #Hb2 := entsBig_subslice 0 (sint.nat c) ls es $$ Hbig
  iunfold entsRO; iunfold entsPts
  iexists subslice (sint.nat (W64 0)) (sint.nat c) ls
  iframe Hs
  have h0 : sint.nat (W64 0) = 0 := rfl
  have hs : subslice 0 (sint.nat c) es = es.take (sint.nat c) := by simp [subslice]
  rw [h0, ← hs]
  iexact Hb2

theorem splitImages.wp_proof
    (wp_snapSplit : snapSplit.spec (GF := GF) (hG := hG))
    (wp_entsSplit : entsSplit.spec (GF := GF) (hG := hG))
    (wp_encodeWith : encodeWith.spec (GF := GF) (hG := hG))
    (wp_applySnapshot : image.applySnapshot.spec (GF := GF) (hG := hG))
    (wp_append : image.append.spec (GF := GF) (hG := hG))
    (wp_below : below.spec (GF := GF) (hG := hG))
    (wp_add : Stats.add.spec (GF := GF) (hG := hG)) :
    splitImages.spec (GF := GF) (hG := hG) := by
  intro bp ap M A sp dq so sl k es ch sts eood Hns Hidx Hk Hks Hb Hbs
  wp_start as ⟨HM, HA, Hsn, #Hes, #Hstats, #Heood⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  -- `hasSnap`: whether `so` is a snapshot
  ihave %Hhs : ⌜(!decide (sp = null)) = so.isSome⌝ $$ [Hsn]
  · cases so with
    | none => iunfold snapOpt at Hsn; icases Hsn with %h; ipureintro; simp [h]
    | some sv =>
      iunfold snapOpt at Hsn
      ihave ⟨-, %h⟩ := ownSnapM_not_null $$ Hsn
      ipureintro; simp [h]
  wp_auto
  -- `ss := hasSnap && snapSplit(before, snap)`: `snapSplitB`
  wp_join (Q := fun v => iprop(⌜v = #(snapSplitB M so)⌝ ∗ ownImage bp M ∗ snapOpt sp dq so ∗
      before_ptr ↦ bp ∗ snap_ptr ↦ sp)) with [HM Hsn before snap]
  · cases so with
    | none =>
      simp at Hhs <;> first
        | (exfalso; exact Hif Hhs)
        | (try wp_auto
           iframe; ipureintro; rfl)
    | some sv =>
      simp at Hhs <;> first
        | (exfalso; exact Hhs Hif)
        | (try wp_auto
           iunfold snapOpt at Hsn
           wp_apply wp_snapSplit bp M sp dq sv $$ [$Hpkg $HM $Hsn] as %b ⟨%Hb, HM, Hsn⟩
           iframe HM before snap
           isplitr
           · ipureintro; rw [Hb]; rfl
           iunfold snapOpt; iexact Hsn)
  · cases so with
    | none =>
      simp at Hhs <;> first
        | (exfalso; exact Hif Hhs)
        | (try wp_auto
           iframe; ipureintro; rfl)
    | some sv =>
      simp at Hhs <;> first
        | (exfalso; exact Hhs Hif)
        | (try wp_auto
           iunfold snapOpt at Hsn
           wp_apply wp_snapSplit bp M sp dq sv $$ [$Hpkg $HM $Hsn] as %b ⟨%Hb, HM, Hsn⟩
           iframe HM before snap
           isplitr
           · ipureintro; rw [Hb]; rfl
           iunfold snapOpt; iexact Hsn)
  iintro ⟨%Hv, HM, Hsn, before, snap⟩
  subst Hv
  wp_auto
  sorry

end proof

end kvraft
end EtcdGrove
end Perennial
