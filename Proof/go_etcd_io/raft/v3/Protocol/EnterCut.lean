/-
# A batch cut part way (2026-11-29, #66 landing point A)

A durable client that writes a `Ready` as several durable writes (its snapshot, then its entries,
in chunks, then its hard state: etcd's order) stands, between two of them, at a state the batch
passes through: `RaftState.cutAt S0 snap es k`, the batch's snapshot and first `k` entries written,
its term and vote not (`Protocol/RaftState.lean`). For a batch that keeps the term and the vote this
module gives that state's durable invariants (`durPers_cut`), and the laws that move the durable
half there, live (`raft_cutQ`) or at a crash (`raft_crash_cutQ`), the batch staying queued: nothing
of it is minted until it is entered whole (`raft_enter`), at the write that completes it.

`notes/kvraft-noatomic-design.md`, sections 1 and 4.
-/
module

public import Proof.go_etcd_io.raft.v3.Protocol.Enter

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI GMap go_etcd_io.raft.v3

section cut
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- **The durable invariants of a batch cut part way** (`RaftState.cutAt`): from those of the state
before the batch (`S0`, over the entered maps `E0`) and after it (`S'`, over its virtual maps `W`,
which extend `E0`), for a batch that keeps the term and the vote, cut where `CutOk` allows. Nothing
of the batch is minted: the cut state is over `E0`. Its log is the batch's up to the cut (below the
first new entry, the stored log's), so every history and acknowledgement of `E0` holds there: below
the cut from `S0`'s or `S'`'s, above it from the conflict at the batch's first new entry (or its
snapshot), which `CutOk` puts below every position the cut drops. -/
theorem durPers_cut (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 : DurMaps)
    (c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) (W : DurMaps) :
    ↑(raftLogN γ) ⊆ E →
    CutOk S0 snap es k →
    DurLe E0 W →
    ⊢ durPers (GF := GF) γ id S0 E0 -∗
      durPers γ id (S0.next S0.term S0.vote c snap es) W -∗
      durFrags γ id E0 ={E}=∗
      durPers γ id (S0.cutAt snap es k) E0 := by
  sorry

/-- `pendBatchAt` with the entered maps it was cut from named (`E`). -/
def pendBatchAtE (γ : RaftNames) (id : w64) (g n : Nat) (S' : RaftState) (W E : DurMaps) :
    IProp GF :=
  iprop(∃ γs : SlotNames, ⌜γ.reSlot !! id = some γs⌝ ∗
    (g, n) ↪[γs.2.1] SlotEnt.queued ((S', W, E) : RaftBatch) ∗
    batchOk γ id ((S', W, E) : RaftBatch))

theorem pendBatchAt_E (γ : RaftNames) (id : w64) (g n : Nat) (S' : RaftState) (W : DurMaps) :
    pendBatchAt (GF := GF) γ id g n S' W ⊣⊢ ∃ E, pendBatchAtE γ id g n S' W E := by
  unfold pendBatchAt pendBatchAtE
  constructor
  · iintro ⟨%γs, %E, %H, Hf, #Hb⟩
    iexists E, γs; iframe Hf Hb; ipureintro; exact H
  · iintro ⟨%E, %γs, %H, Hf, #Hb⟩
    iexists γs, E; iframe Hf Hb; ipureintro; exact H

/-- **Moving the durable half to a cut state of the queue's head** (the slot read, not changed):
the durable half at `S` (the state before the batch, `S0`, or an earlier cut state of it, whose
`S0`-invariants the caller keeps: `durPers γ id S0 E0`) moves to `S0.cutAt snap es k`; the batch
stays queued, and the caller gets (or keeps) `S0`'s invariants over the batch's entered maps. -/
theorem raft_cut_core (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (g n : Nat)
    (S' : RaftState) (W E0 : DurMaps) (c : w64) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝) :
    S' = S0.next S0.term S0.vote c snap es → CutOk S0 snap es k →
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗
      (⌜S = S0⌝ ∨ durPers γ id S0 E0) ={E}=∗
      R ∗ ownDurGhost γ id (S0.cutAt snap es k) ∗ pendBatchAtE γ id g n S' W E0 ∗
        durPers γ id S0 E0 := by
  sorry

end cut

end EtcdGrove
end Perennial
