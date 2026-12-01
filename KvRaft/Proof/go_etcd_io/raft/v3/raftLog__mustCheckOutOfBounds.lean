-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raftLog__mustCheckOutOfBounds.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raftLog__mustCheckOutOfBounds.v. -/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.raftLog__mustCheckOutOfBounds
public import KvRaft.Spec.go_etcd_io.raft.v3.raftLog__firstIndex
public import KvRaft.Spec.go_etcd_io.raft.v3.raftLog__lastIndex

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

/-- The body reads no field of the log itself outside the two dead `Panicf` branches,
so `ownRaftLog` could stay sealed -- except for one pure fact. The last guard is
`hi > fi + (lastIndex() + 1 - fi)`, i.e. `hi > lastIndex() + 1` in `w64`; the range
premise gives `uint hi <= prev.index + |sents| + |uents| + 1 = uint li + 1` over `Int`,
which only rules the guard out if `li + 1` does not wrap. That is `Hnowrap`, inside the
predicate, so it is peeled off (and the predicate re-sealed) before the walk. -/
theorem raftLog.mustCheckOutOfBounds.wp_proof
    (wp_raftLog_firstIndex : raftLog.firstIndex.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG)) :
    raftLog.mustCheckOutOfBounds.spec (GF := GF) (hG := hG) := by
  intro l ls lo hi k Hrange
  wp_start as H
  iNamed H
  icases ownRaftLog_nowrap l ls $$ Hlog with ⟨%Hnw, Hlog⟩
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_apply wp_raftLog_firstIndex _ ls k $$ [$Hlog $Hk] as %fi ⟨Hlog, %Hfi, #Hcut⟩
  wp_if_destruct
  · -- (D19i part 1) below the storage's boundary: `ErrCompacted`
    ihave #Hinit := isInitialized_access $$ Hpkg
    iNamed Hinit
    wp_auto
    iapply HΦ
    iframe Hlog
    iright
    icases Hcut with (%Hfe | #Hcut)
    · exfalso; word
    isplitr
    · ipureintro
      refine ⟨by word, ?_⟩
      cases hs : ls.snap with
      | none => rfl
      | some sid => exfalso; have := Hfi.2.2.1 (by simp [hs]); word
    iframe ErrCompacted
    iapply storPast_mono _ _ _ (by word : uint.Z lo ≤ uint.Z fi - 1)
    iapply storPast_of_cut
    iexact Hcut
  wp_apply wp_raftLog_lastIndex _ ls $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
  wp_if_destruct
  · exfalso; word
  iapply HΦ
  iframe Hlog
  ileft; ipureintro
  exact ⟨rfl, fun hs => by have := Hfi.2.2.2 hs; word⟩

end proof

end EtcdGrove
end Perennial
