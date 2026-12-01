-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raftLog__firstIndex.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raftLog__firstIndex.v.
-/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.raftLog__firstIndex
public import KvRaft.Spec.go_etcd_io.raft.v3.unstable__maybeFirstIndex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Two exits: a pending snapshot answers from `unstable.maybeFirstIndex`
(`prev` is the snapshot's id, `LogStoreOk`); otherwise
`Storage.FirstIndex`, whose boundary is `prev`. -/
theorem raftLog.firstIndex.wp_proof
    (wp_unstable_maybeFirstIndex : unstable.maybeFirstIndex.spec (GF := GF) (hG := hG)) :
    raftLog.firstIndex.spec (GF := GF) (hG := hG) := by
  intro l ls k
  wp_start as H
  iNamed H
  unfold storPast
  icases Hk with ⟨%n, %Hkn, #Hn⟩
  iNamed Hlog
  wp_auto
  ihave #Hsto : isStorageWith ls.sn.sz (ownStorage ls.sn lv.storage') (storCut lv.storage') (svCert ls.sn) lv.storage' $$ [HisStorage]
  · unfold isStorageD; iexact HisStorage
  unfold isStorageWith
  icases Hsto with ⟨%isv, #Hsto⟩
  iNamed Hsto
  lend_unstable
  wp_apply wp_unstable_maybeFirstIndex _ (unstableOf lv ls) $$ [$Hun] as %fi %ok ⟨Hun, %Hok⟩
  reopen_unstable
  obtain ⟨rfl, Hfi⟩ := Hok
  cases Hs : ls.snap with
  | some sid =>
    rw [decide_eq_true (by simp [Hs])]
    wp_auto
    iapply HΦ
    obtain ⟨Hsid, -, -, Hlt⟩ : LogStoreOk (some sid) σ ls.prev ls.sents ls.uents := Hs ▸ Hstore
    isplitl
    · reseal_raftLog
    have Hfe : uint.Z fi = uint.Z ls.prev.index' + 1 := by
      rw [Hfi sid Hs, Hsid]
      have := word.unsigned_range sid.index'
      word
    isplitr
    · ipureintro; exact ⟨by omega, by omega, fun _ => Hfe, fun h => by simp at h⟩
    ileft; ipureintro; exact Hfe
  | none =>
    rw [decide_eq_false (by simp [Hs])]
    wp_auto
    rw [Hstok]
    wp_auto
    obtain ⟨Hsp, -, -⟩ : LogStoreOk none σ ls.prev ls.sents ls.uents := Hs ▸ Hstore
    take_storage Hs
    wp_apply HFirstIndex $$ %σ %n [$HStorage] as %fi2 ⟨%Hfi2, #Hcut, HStorage⟩
    · iright; rw [← Hstok, Hstor]; iexact Hn
    rw [← Hstok]
    iapply HΦ
    isplitl [Hl HStorage Huents Huents_cap]
    · reseal_raftLog
    rw [Hsp, Hfl.1] at Hfi2
    isplitr
    · ipureintro; exact ⟨Hfi2.1, Hfi2.2.1, fun h => by simp [Hs] at h, fun _ => by omega⟩
    rw [Hsp, ← Hstor]
    iexact Hcut

end proof

end EtcdGrove
end Perennial
