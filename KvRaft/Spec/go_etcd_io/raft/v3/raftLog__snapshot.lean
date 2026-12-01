-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raftLog__snapshot.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/spec_raftLog__snapshot.v (feb5c73d4).

Lean notes: Rocq's `(#snap, #err)` is `PairV #snap #err`; `global_addr` is
`globalAddr`.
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

/-- `l.snapshot()` -- the snapshot the log can offer a lagging peer
(`raftLog.snapshot.impl`, `Code/go_etcd_io/raft/v3.lean`):

    if l.unstable.snapshot != nil { return *l.unstable.snapshot, nil }
    return l.storage.Snapshot()

Either the distinguished `ErrSnapshotTemporarilyUnavailable` -- whose points-to the
caller passes in, since the comparison in `maybeSendSnapshot` is against the
package-level variable -- or a `nil` error and a fresh, owned snapshot, non-empty
(`IsEmptySnap`'s test, so `maybeSendSnapshot`'s `panic` is dead), from one of two sources:

- a pending snapshot (`LogState.snap`), cloned: one the node may send (`ksn`), the log's base,
  at or below `committed`, certified (`ksnCert`, U8 v2);
- (U8 v2, candidate 17 rev 3) the storage's (`Storage.Snapshot()`): at or past the log's
  boundary, valid (`svCert`, the contract's `snapshotValid` as raft carries it), and -- from the
  contract's `DL`, read as a term raft certified at a committed index (`raftDL`, `DtOk`) -- at or
  below `committed`, with the log's term at its index. Until U8 v2 the commit bound and term came
  from the storage's state raft owned (`StoredSnapOk`), the certificate from the registry
  (`storCert`); the storage's snapshot is now the client's.

(2026-12-01, #66 T2 (A)) Given a known compaction point `k` (`storPast`), the snapshot is at or past
it, or is the pending one (at `logOff`): `maybeSendSnapshot` sends a snapshot at or past the leader's
compaction mark (`NGhost.cmp`).

The premise: the log is compacted (its boundary non-zero), or the storage is (`storPast`), so a
storage snapshot is non-empty. The log comes back at the same state. -/
abbrev raftLog.snapshot.spec : Prop :=
  ∀ (l : Loc) (ls : LogState) (esu : GoInterface) (k : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ "Hlog" ∷ ownRaftLog l ls ∗
      "#Hesu" ∷ globalAddr ErrSnapshotTemporarilyUnavailable ↦□ esu ∗
      "#Hcompact" ∷ (⌜uint.Z ls.prev.index' ≠ 0⌝ ∨ storPast ls.storage 1) ∗
      "#Hk" ∷ storPast ls.storage k }}
    (App (Val (l @!! go.GoType.PointerType raftLog.ty @!! go!"snapshot")) (Val #()))
  {{ (snap : Loc) (err : GoInterface), RET (PairV #snap #err);
      ownRaftLog l ls ∗
      (⌜err = esu⌝ ∨
       (⌜err = interface.nil⌝ ∗ ∃ (sv : SnapshotM), ownSnapM snap (DFrac.own 1) sv ∗
        ⌜sv.Metadata'.Index' ≠ W64 0 ∧
          (k ≤ uint.Z sv.Metadata'.Index' ∨ logOff ls ≤ uint.Z sv.Metadata'.Index')⌝ ∗
        (⌜ls.snap ≠ none ∧ snapTrip sv sv.Metadata'.ConfState'.lists ∈ ls.ksn ∧
            uint.Z sv.Metadata'.Index' ≤ uint.Z ls.committed ∧
            plogTermAt ls.prev (ls.sents ++ ls.uents) sv.Metadata'.Index'
              = some sv.Metadata'.Term'⌝ ∗
           ksnCert ls.sn (snapTrip sv sv.Metadata'.ConfState'.lists) ∨
         (⌜ls.snap = none ∧ uint.Z ls.prev.index' ≤ uint.Z sv.Metadata'.Index' ∧
            uint.Z sv.Metadata'.Index' ≤ uint.Z ls.committed ∧
            plogTermAt ls.prev (ls.sents ++ ls.uents) sv.Metadata'.Index'
              = some sv.Metadata'.Term'⌝ ∗
           svCert ls.sn sv)))) }}

end spec

end EtcdGrove
end Perennial
