/-
`(*corruptionChecker).checkPeerHashes(leaderHash, peers)` (`corrupt.go:302-390`): group the leader and
the peers of the leader's compaction revision by hash (`hash2members`); one group: done
(`handleConsistentHash`); more: `CORRUPT` for the members outside a majority, or for the cluster
without one. Lean-first (#99).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver CorruptionCheck

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `cm.checkPeerHashes(lh, peers)`, for a leader hash `lh` that is a hash answer and peers that
answered at its revision (`peerAnsOk`), returns some boolean and **raises no alarm** (the contract has
no `TriggerCorruptAlarm`): every key of `hash2members` is a hash answer at `lh`'s revision and
compaction revision (the leader's, and the peers' it does not skip), so by `hashAgree` there is one
key, and the consistent branch is taken. The peers' slice is given back. -/
abbrev corruptionChecker.checkPeerHashes.spec : Prop :=
  ∀ (V : CheckerVocab GF) (cm : Loc) (hz : GoInterface)
    (lh : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (sl : GoSlice) (ps : List Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      checkerOk cm hz ∗ hasherHashOk V hz ∗ □ V.H lh.Revision' lh.CompactRevision' lh.Hash' ∗
      sl ↦* ps ∗ ([∗list] p ∈ ps, peerAnsOk V lh.Revision' p) }}
    (App (App (Val (cm @!! go.GoType.PointerType corruptionChecker.ty @!! go!"checkPeerHashes"))
      (Val #lh)) (Val #sl))
  {{ (b : Bool), RET #b; sl ↦* ps }}

end spec

end EtcdGrove
end Perennial
