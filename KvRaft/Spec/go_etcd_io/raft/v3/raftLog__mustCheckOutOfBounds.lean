-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raftLog__mustCheckOutOfBounds.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/spec_raftLog__mustCheckOutOfBounds.v (feb5c73d4).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvReadylog

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `l.mustCheckOutOfBounds(lo, hi)`: `nil` when
`firstIndex <= lo <= hi <= lastIndex + 1`.

The range premise is about the log's state `ls`; the function calls `firstIndex` and
`lastIndex` on the log. The two `Panicf`s (`lo > hi`, and `hi` past the end) and the
`ErrCompacted` return (`lo < firstIndex`) are all excluded by the range premise, so the
result is exactly `nil` -- which is what lets `raftLog.slice` take its non-error
path.

(D19i part 1, 2026-10-18) The application may have compacted the storage up to the floor
(`LogState.fl`): then `lo < firstIndex` is possible, and the result is `ErrCompacted`, with
`lo` at most the floor and the storage compacted past it (`storPast`). (2026-12-01, #66 T2 phase 4a) Over a known compaction point `k` (`storPast`; `0` when none is known,
`storPast_zero`), a success with no snapshot pending is past it. -/
abbrev raftLog.mustCheckOutOfBounds.spec : Prop :=
  ∀ (l : Loc) (ls : LogState) (lo hi : w64) (k : Int),
  uint.Z ls.prev.index' + 1 ≤ uint.Z lo ∧ uint.Z lo ≤ uint.Z hi ∧
    uint.Z hi ≤ uint.Z ls.prev.index' + (ls.sents.length : Int)
      + (ls.uents.length : Int) + 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ "Hlog" ∷ ownRaftLog l ls ∗
      "#Hk" ∷ storPast ls.storage k }}
    (App (App (Val (l @!! go.GoType.PointerType raftLog.ty @!! go!"mustCheckOutOfBounds"))
      (Val #lo)) (Val #hi))
  {{ (err : GoInterface), RET #err; ownRaftLog l ls ∗
      (⌜err = interface.nil ∧ (ls.snap = none → k < uint.Z lo)⌝ ∨
       (⌜uint.Z lo ≤ uint.Z ls.fl ∧ ls.snap = none⌝ ∗ globalAddr ErrCompacted ↦□ err ∗
        storPast ls.storage (uint.Z lo))) }}

end spec

end EtcdGrove
end Perennial
