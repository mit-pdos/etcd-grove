-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raft__maybeSendSnapshot.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/spec_raft__maybeSendSnapshot.v (feb5c73d4). -/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvRaftPhys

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

/-- `r.maybeSendSnapshot(to, pr)` -- the fallback when the log no longer has what a peer
needs (`raft.maybeSendSnapshot.impl`, `Code/go_etcd_io/raft/v3.lean`).

    if !pr.RecentActive        { Debugf; return false }
    snapshot, err := r.raftLog.snapshot()
    if err == ErrSnapshotTemporarilyUnavailable { Debugf; return false }
    if err != nil              { panic(err) }
    if IsEmptySnap(snapshot)   { panic("need non-empty snapshot") }
    Debugf; pr.BecomeSnapshot(sindex); Debugf
    r.send(pb.Message{To: to, Type: MsgSnap, Snapshot: snapshot})
    return true

**What the model sees** (since 2026-10-01): the `MsgSnap`, as an `.snap` from `id` to
`to` at the current term -- `SendOk`'s `MsgSnap` clause; `Term` is unset in the literal
and `to ≠ id` (the only caller, `maybeSendAppend`, is reached from `bcastAppend`, which
skips the leader itself). The outbox grows by `ms`, zero or one such message, which is
`ReplSends` (`SnapOk`). Since 2026-10-02 the abstract message carries the snapshot's
metadata (`absSnapFrom`): `index`/`logterm` are those of the snapshot `raftLog.snapshot`
returned, and `SnapOk` records that the index is non-zero, at or below the commit index,
and an entry id of the log (since 2026-10-03, from `raftLog.snapshot`'s spec). Since
2026-10-03 the queued message's abstraction is read through the heap (`msgAbs`): the
proof persists the local `snapshot` whose address the message carries, and passes
`send` the voters' read-only points-to `raftLog.snapshot` returned. Until 2026-10-01
`MsgSnap` had no `mtypeOf` and the postcondition was at the same `s`.

`pr` moves to `StateSnapshot`, which is why the `Progress` comes back existentially
quantified rather than at its old value.

**Resources.** The struct arrives whole, as `ownRaftPhys`, and `pr` is *named* rather
than owned: it is the peer's `Progress` in the progress map `s.progress`, and the proof
borrows it out of the tracker itself and puts it back before the `send`. From
2026-09-21 to 2026-09-22 this was stated on a variant predicate, `own_raft_notrk` -- the
struct with the tracker cut out -- plus `own_progress pr`, because
`ownRaftPhys cfg r id s ∗ own_progress pr` is contradictory at the only call site (the
`Progress` is already inside `ownTracker`; notes/false-statements.md, 2026-09-21).
Recording the progress map in `NState` removes the need for the variant: the caller
hands `pr` back to the tracker before the call and borrows it again after, at the same
key.

Reaching `Storage.Snapshot` is what forced the `HSnapshot` triple into `isStorageD`
(`InvStorage.lean`). This branch is genuinely reachable from `ownRaftPhys`: nothing in
`ownProgress` bounds `pr.Next` against the log, so `r.raftLog.term(pr.Next-1)` may
legitimately return `ErrCompacted`. -/
abbrev raft.maybeSendSnapshot.spec : Prop :=
  ∀ (c : CfgM) (r : Loc) (id : w64) (s : NState) (to : w64) (pr : Loc),
  to ≠ id →
  s.progress !! to = some pr →
  -- (2026-12-01, #66 T2 phase 4b: F3) a leader stepping as one (`maybeSendAppend`'s), so that the
  -- peer's F2 (`prAkW`) gives the snapshot's term (`SnapOut`)
  s.role = .leader →
  s.stepfn = stepFuncOf .leader →
  -- outside the no-snapshot mode (auth-lease S4, 2026-11-16, D21 M3 revived; from U8 v2,
  -- 2026-10-29, in every mode, the mode being off at raft's level): `maybeSendAppend` never falls
  -- back to a snapshot in it (`NsCap`, `PrLo`)
  s.gh.ns = false →
  -- (2026-10-29, stage U7) the term past `0` that `send` stamps (`SentMsgShape`)
  s.term ≠ W64 0 →
  -- (2026-11-24, the lifetime law) and past the attachment's term floor (`StorNames.t0`; a leader's,
  -- `ownRaftPhysC_t0`): what `send` records of a queued `MsgSnap` (`LifeOk`)
  uint.Z s.gh.sn.t0 < uint.Z s.term →
  -- (2026-11-09, Q8 stage 0 of `notes/trace-validation-plan.md`) an untraced node: its trace
  -- hooks see a nil logger (`TraceLoggerOkS`); stage 1 replaces this premise by the traced
  -- capability (`trCapB s.gh.tr …`, `TracedHooksDraft.lean`)
  s.gh.tr = none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
      -- (2026-12-01, #66 tier 2, T2 (A): F2) the peer's `Next` at most a floor the storage is
      -- compacted past (`cutFloor`): `maybeSendAppend` falls back to a snapshot only when `Next - 1`
      -- is below the log's base (`n = 0`), or the storage answered `ErrCompacted` for it (`n = Next`, no
      -- snapshot pending), so `BecomeSnapshot` keeps F2 at the raised floor (`prAkW`)
      "#Hnext" ∷ (∃ n : Int, ⌜∀ p, s.prvals !! to = some p → uint.Z p.next ≤ cutFloor n s.logst⌝ ∗
        storPast s.logst.storage n) ∗
      -- (2026-10-16, stage R8a, D11) the log is compacted, so the storage's snapshot is
      -- non-empty (`raftLog.snapshot`'s premise); `maybeSendAppend` has it from
      -- `term(pr.Next - 1)`'s failure. (D19i part 1, 2026-10-18) Or the storage is, by the
      -- application (`storPast`).
      "#Hcompact" ∷ (⌜uint.Z s.logst.prev.index' ≠ 0⌝ ∨ storPast s.logst.storage 1) }}
    (App (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"maybeSendSnapshot"))
      (Val #to)) (Val #pr))
  {{ (b : Bool) (ms : List Msg) (pvs : GMap w64 Progress), RET #b;
      ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvs } ∗
      ⌜ReplSends id s ms⌝ ∗
      -- `BecomeSnapshot` does not move `Match`
      ⌜prvalsMatch pvs = prvalsMatch s.prvals⌝ }}

end spec

end EtcdGrove
end Perennial
