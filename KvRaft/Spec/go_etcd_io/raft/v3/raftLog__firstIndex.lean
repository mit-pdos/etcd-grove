-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raftLog__firstIndex.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/spec_raftLog__firstIndex.v (feb5c73d4). -/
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

/-- `l.firstIndex()`: one past the compaction boundary.

The log comes back at the same state `ls`, because `raftLog.term` calls this on itself
and needs the entry list to come back unchanged -- see `ownRaftLog` in
`InvRaftlog.lean`.

The function ends in a `panic` on an error from `Storage`. `Logger.wp_logf`
deliberately does not cover the panicking methods, so this proof has to *reach* the
`Storage` call with its precondition satisfied; that is the whole content of the
lemma.

(D19i part 1, 2026-10-18) The application may have compacted the storage, up to the floor raft
published (`LogState.fl`): the answer is at least one past the log's boundary, at most one past
the floor, and above the log's only once the storage is compacted (`storCut`). (2026-12-01, #66 T2 phase 4a) Over a known compaction point `k` (`storPast`; `0` when none is known,
`storPast_zero`), a success with no snapshot pending is past it. -/
abbrev raftLog.firstIndex.spec : Prop :=
  ∀ (l : Loc) (ls : LogState) (k : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ "Hlog" ∷ ownRaftLog l ls ∗
      "#Hk" ∷ storPast ls.storage k }}
    (App (Val (l @!! go.GoType.PointerType raftLog.ty @!! go!"firstIndex")) (Val #()))
  {{ (i : w64), RET #i;
      ownRaftLog l ls ∗
      ⌜uint.Z ls.prev.index' + 1 ≤ uint.Z i ∧
        uint.Z i ≤ max (uint.Z ls.prev.index') (uint.Z ls.fl) + 1 ∧
        -- (2026-12-01, #66 T2 (A)) with a snapshot pending, past it
        (ls.snap.isSome → uint.Z i = uint.Z ls.prev.index' + 1) ∧
        -- (2026-12-01, #66 T2 phase 4a) past a known compaction point
        (ls.snap = none → k < uint.Z i)⌝ ∗
      (⌜uint.Z i = uint.Z ls.prev.index' + 1⌝ ∨ storCut ls.storage (uint.Z i - 1)) }}

end spec

end EtcdGrove
end Perennial
