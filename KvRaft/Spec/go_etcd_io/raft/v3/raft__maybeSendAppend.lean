-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raft__maybeSendAppend.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/spec_raft__maybeSendAppend.v (feb5c73d4).

Lean notes: Rocq's `send_msgs s ms <| nstate.prvals := pvs |>` is
`{ sendMsgs s ms with prvals := pvs }`, and the type of the untyped binder `pvs` is
written out.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvRaftPhys
public import KvRaft.Proof.go_etcd_io.raft.v3.TracedSend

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

/-- `r.maybeSendAppend(to, sendIfEmpty)` -- at most one `MsgApp` to one peer
(`raft.maybeSendAppend.impl`, `Code/go_etcd_io/raft/v3.lean`).

It can do four different things, and the postcondition is deliberately the weakest
statement true of all four:

  - `pr.IsPaused()` -> nothing sent, `false`;
  - `r.raftLog.term(pr.Next-1)` errors -> `maybeSendSnapshot`, which sends a `MsgSnap`
    or nothing;
  - no entries and `!sendIfEmpty` -> nothing sent, `false`;
  - otherwise one `MsgApp` to `to` at `r.Term`.

So: the outbox grows by *some* list of messages `ReplOk` allows (`Protocol/Model.lean`:
an `App` from `id` to `to` at the current term, carrying entries of the log and a
commit index no larger than the log's, or a `Snap`) -- in fact zero or one, but nothing
above needs that, and saying "one" would be false. This is the same weakening as
`raft.bcastAppend.spec`'s. (Until 2026-10-01: `AppSends`, `App`s with only the sender
and term pinned.)

The premises. `to ≠ id` is what `send_ok`'s `MsgApp` clause needs (`send` panics on a
self-addressed `MsgApp`); `bcastAppend`'s closure tests `id == r.id` and returns first.
`to ∈ domSet s.progress` is what makes `r.trk.Progress[to]` hit: a miss returns the zero
`*Progress`, i.e. `null`, and the `pr.IsPaused()` that follows would dereference it. `Visit`
only enumerates tracked ids, so `bcastAppend` has it. (Until 2026-10-13 `to ∈ cfg`, when
the tracked ids were the voters; now learners are tracked too.)

**One spec for both trace modes** (2026-11-09, trace-check Q8 stage 1 slice 6): the caller gives the
`MsgApp`'s hook gate from its `G` back to `G` (run only if a `MsgApp` is sent) and, for a traced
node, the absence of compaction (`TrNoSnap`): a traced node sends no snapshot (the Draft's P2), and
the snapshot branch is reached only from a compacted log. Until slice 6 the premise `s.gh.tr = none`
(stage 0), now `raft.maybeSendAppend.untraced`'s (`TracedUntraced.lean`). -/
abbrev raft.maybeSendAppend.spec : Prop :=
  -- (2026-11-24, #33 S4 P-raft-1b) the no-snapshot flag (`NoSnapG`, `IdxFreeN`; `false` for a caller
  -- whose `IdxFree` premise fixes it): at `true` the log not compacted, whatever the trace mode
  ∀ {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (to : w64) (sendIfEmpty : Bool) (G : List Msg → IProp GF),
  to ≠ id →
  to ∈ domSet s.progress →
  -- (2026-10-16, stage R8a, D11) a leader's: its progress bound `PrvalsOk` makes
  -- `term(pr.Next - 1)`'s only failure `ErrCompacted`, so the fallback `maybeSendSnapshot`
  -- runs at a compacted log (every caller is a leader: `stepLeader`, a won election,
  -- `switchToConfig`'s leader branch, `bcastAppend`/`sendAppend`)
  s.role = .leader →
  -- (2026-12-01, #66 T2 phase 4b: F3) and stepping as one (`NStateWf`: not inside a `become*`'s
  -- window between storing `r.step` and `r.state`), so that a peer's F2 (`prAkW`) is known
  s.stepfn = stepFuncOf .leader →
  -- (2026-10-29, stage U7) the term past `0` that `send` stamps (`SentMsgShape`)
  s.term ≠ W64 0 →
  -- (2026-11-10, slice 14) the caller's resource indexed by the outbox, ignoring it untraced: the
  -- snapshot fallback (untraced only) queues through no gate
  IdxFreeN nc s.gh.tr G →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
      -- (2026-11-09, Q8 stage 1 slice 6; until then, stage 0, the premise `s.gh.tr = none`) the
      -- `MsgApp`'s hook gate (`raft.send.spec`'s, at the message as queued, for whichever message
      -- the function builds, with what is known of it: `AppOk`, the commit index the log's, to
      -- `to`), taking the caller's `G` to `G`; run only if the message is sent
      -- (2026-11-10, slice 14) from `G` at the outbox `o` before the send to `G` with `mm` queued
      -- (2026-11-10, slice 17) and `Match` of `to` at most `mm.index` (`pr.Next - 1`): the trace's
      -- append line checks it (the specification's `AppendEntries` range starts past `matchIndex`)
      "Hgate" ∷ (∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState s) mm ∧ mm.commit = (toPState s).commit ∧
          mm.dst = to ∧ uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
        HookGateOpt s.gh.tr r (sendOutGate id s c MsgApp [mm]) (G (o ++ [mm]))) ∗
      "HG" ∷ G s.outbox ∗
      -- (2026-11-09, Q8 stage 1 slice 6) a traced node's log is not compacted, so the snapshot
      -- fallback (`maybeSendSnapshot`, untraced by design) is not reached in traced mode
      "#Hnosnap" ∷ NoSnapG nc s.gh.tr s.logst }}
    (App (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"maybeSendAppend"))
      (Val #to)) (Val #sendIfEmpty))
  {{ (b : Bool) (ms : List Msg) (pvs : GMap w64 Progress), RET #b;
      ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvs } ∗
      ⌜ReplSends id s ms⌝ ∗
      -- `SentEntries`, `SentCommit`, `BecomeSnapshot` leave `Match` alone
      ⌜prvalsMatch pvs = prvalsMatch s.prvals⌝ ∗
      G ({ sendMsgs s ms with prvals := pvs } : NState).outbox }}

end spec

end EtcdGrove
end Perennial
