/-
(Finding 9's second half, coordinator-E #84 7583100036; ledger "Finding 9's second half: the lendable not-born raft
state") **Nothing durable ⇒ init**: raft's durable state that a crash kept, held by WAL records that read as a new
WAL's (`walFresh`: only `Create`'s), is the initial state. Not a raft API change: pure from `StorageHoldsHF` and the
exported commit bound `raftState_commitLe`. Used by `I_comp_crash`'s not-born case at slot arm (i) (the crash between
a first start's `newRaftNode`, `bootstrap.go:647` at `94728676f`, and raft's first `Save`, `raft.go:276`), which
writes `raftState init` back into `compX.unborn` in place of its receipt.
-/
module

public import Proof.go_etcd_io.raft.v3.DurableLastFits
public import Proof.go_etcd_io.raft.v3.NodeApiVocab
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The pure half: a state that `walFresh` holds, whose commit is within its log, is `RaftState.init`. -/
theorem raftStateInit_of_fresh_pure (S : RaftState) (h : StorageHoldsHF S walFresh)
    (hc : uint.Z S.commit ≤ plogLastIndexZ S.base S.ents) : S = RaftState.init := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have e1 : walFresh.base.index' = W64 0 := rfl
  have e2 : walFresh.base.term' = W64 0 := rfl
  have e3 : walFresh.ents = [] := rfl
  have e4 : walFresh.hs.Term' = W64 0 := rfl
  have e5 : walFresh.hs.Vote' = W64 0 := rfl
  rw [e1] at h1 h2
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  have hb : uint.Z S.base.index' = 0 := by
    have := uint_Z_nonneg S.base.index'
    have h0 : uint.Z (W64 0) = 0 := by word
    rw [h0] at h1; omega
  have hbase : S.base.index' = W64 0 := by word
  have hents : S.ents = [] := by
    have : (uint.Z walFresh.base.index' - uint.Z S.base.index').toNat = 0 := by rw [e1, hb]; rfl
    simp only [RaftState.entsFrom, this, List.drop_zero] at h3
    exact h3.symm
  have hterm : S.base.term' = W64 0 := by
    simp only [plogTermAt, hbase] at h2
    simpa using h2
  have hcm : S.commit = W64 0 := by
    simp only [plogLastIndexZ, hb, hents, List.length_nil] at hc
    have := uint_Z_nonneg S.commit
    word
  obtain ⟨t, v, ⟨bt, bi⟩, es, c⟩ := S
  simp only at h4 h5 hbase hents hterm hcm
  subst h4 h5 hbase hents hterm hcm
  rfl

end pure

section iprop
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **Nothing durable ⇒ init** (finding 9's (b)): the `raftState` a crash returns (`rnDurK_crash.law`) at records that
read as `walFresh` is at `RaftState.init`. -/
theorem raftState_init_of_fresh (γ : Cluster) (id : w64) (S : RaftState) (h : StorageHoldsHF S walFresh) :
    raftState (GF := GF) γ id S ⊢ raftState γ id S ∗ ⌜S = RaftState.init⌝ := by
  iintro Hs
  icases raftState_commitLe γ id S $$ Hs with ⟨Hs, %hc⟩
  iframe Hs
  ipureintro
  exact raftStateInit_of_fresh_pure S h hc.2

end iprop

end EtcdGrove
end Perennial
