-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raft__send.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/spec_raft__send.v` (feb5c73d4).

## `raft.send`

`send` is the only place a message reaches the network, so this is where the abstract
outbox grows. What the body does, in order (`raft.send.impl` in
`Code/go_etcd_io/raft/v3.lean`):

1. `From`, if unset, becomes `r.id`. (Since 2026-10-06 `send` may also be given a
   message whose `From` is already `r.id`.)
2. For a vote request/response (`MsgVote`, `MsgVoteResp`, `MsgPreVote`,
   `MsgPreVoteResp`) the caller must have set `Term`: zero is a `Panicf`. For every
   other type `Term` must be *unset* (non-zero is a `Panicf`), and `send` then stamps
   `r.Term` into it -- except for `MsgProp` and `MsgReadIndex`, which are forwarded
   with `Term = 0`.
3. Responses (`MsgAppResp`, `MsgVoteResp`, `MsgPreVoteResp`) are queued on
   `r.msgsAfterAppend`; everything else on `r.msgs`, after a `Panicf` if it is
   self-addressed.
4. `traceSendMessage`.

The model has a single outbox, so the routing is invisible here: the abstract outbox
grows by `out`, the abstraction of the message as queued (`absMsgFrom` of the stamped
message), given case by case by `SendOk` below. There is no `isMessage` precondition:
`send` does not have to know the message is protocol-legal, it only records that the
node put it in its outbox. Legality is established once, by `Step`, against
`ownRaftGhost`.

Lean notes: Rocq's `send_ok` is `SendOk` (a Prop-valued definition). The Rocq
clause-selection recipes are kept as written; in Lean they are `Or.inl`/`Or.inr` and
the anonymous constructor.

raft v3.7 (2026-10-15, stage R4): `m` is a `*pb.Message` (`ml`), owned (`msgOwn ml 1`: a message
the caller built, or a forwarded one frozen by `msgIn_to_msgOwn`), read through its getters;
`send` writes `m.From = new(r.id)` and `m.Term = new(r.Term)` and queues the pointer, which the
outbox then owns (`outboxRel`'s `msgQ`). `SendOk` is the old statement over the record's scalars
(`MessageM`) with "`Entries`/`Context` `nil`" as `ents = []`/`ctx = []`; the `MsgSnap` clause's
`"Hsnap"` (the snapshot behind `m.Snapshot` and its voters, read through the heap) is now the pure
premise `SnapOut`: the message holds a snapshot `sv` (`sn = some sv`) and `out` is its
abstraction, at the lists of its `ConfState` (`sv.Metadata'.ConfState'.lists`, which `msgAbs`
uses for a queued `MsgSnap`).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvRaftPhys
public import KvRaft.Proof.go_etcd_io.raft.v3.TracedMsg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section send_ok
variable [GooseExts]

/-- `SendOk id s m ents out`: the message `m`, whose `Entries` slice holds `ents`, takes
a non-panicking path through `send` on a node with id `id` in state `s`, and `out` is
what the abstract outbox grows by -- the abstraction of the message as queued, i.e. of
`m` with `From := id` and `Term` as `send` leaves it (`absMsgFrom`, `Defs.lean`). One
clause per shape a caller builds:

(a) a vote request/response (`MsgVote`, `MsgVoteResp`, and since 2026-10-04
    `MsgPreVote`, `MsgPreVoteResp`). `Term` is the caller's and is kept. A request goes
    onto `r.msgs` and must not be self-addressed; a response may be, and then (since
    2026-10-10) carries no `Entries` and no `Context` and is not from a later term than
    the node's -- one later for a `MsgPreVoteResp`, a pre-campaign's own -- which is what
    `ownRaftPhys` records of a self-addressed response (`AAMsgOk`, `InvRaftPhys.lean`)
    for `RawNode.Advance` to step it. Its term is at most the node's or within its term
    ceiling (`OutTermOk`, which `ownRaftPhys` records of every queued message; 2026-10-17,
    until then with pre-vote off at most the node's): a pre-campaign's request, a granted
    pre-vote's response.
(b) a message stamped with the current term and queued on `r.msgs`: `MsgApp`,
    `MsgHeartbeat`, `MsgReadIndexResp`, `MsgHeartbeatResp`. `Term` must be unset; the
    abstract message carries `s.term`, which is what `send` stamps in
    (`r.Term = s.term` by `ownRaftPhys`). Not self-addressed (`Panicf`). (`MsgSnap` was
    here until 2026-10-02; it has its own clause now, (c'). `MsgReadIndexResp`, which
    nothing in scope sends, takes exactly this path through the body and holds its
    place, so that a caller's `by right; right; right` still picks `MsgHeartbeatResp`.)
    (2026-12-01, #66 T2 phase 4b: F3) A `MsgApp`'s entries are of the node's term, or its
    destination's append response at the term is recorded (`NGhost.ak`), which `ownRaftPhys` keeps
    of the queued message (`XQOk`'s `MsgF3Q`); vacuous for the other three types.
(c) a message the model does not describe (`mtypeOf = none`). It is queued and drops
    out of the abstract outbox. `Term` unset, not self-addressed. Raft sends two such types,
    `MsgTimeoutNow` and a forwarded `MsgTransferLeader`, both of a transfer (2026-10-29, U7 (ii):
    with no entries and no context). (raft-final, 2026-10-29) A forwarded `MsgTransferLeader`'s
    destination and the node's term recorded in `NGhost.xw` (what `XfOk` keeps of a stamped one;
    until then, D21 M2r, only with leader transfer on, `NGhost.xf = false`). (2026-11-24, #33 S4)
    Either only once a transfer request was stepped (`NGhost.xs`).
(c') `MsgSnap` (2026-10-02): stamped and queued like (b), but the abstract message is
    `absSnapFrom` of the snapshot `m.Snapshot` points to and of that snapshot's
    `ConfState.Voters`. `send` does not read the pointer, so the caller names the two
    and supplies their read-only points-tos: the precondition's `"Hsnap"` fixes
    `out = [absSnapFrom m id s.term sv voters]` for exactly those `sv`/`voters` (since
    2026-10-03; until then the clause itself said `∃ sv voters, out = ...`, untied to
    the heap). (Stated as the left disjunct of (c), which no caller uses, so that no
    caller's clause selection moved.)
(d) `MsgAppResp`: stamped like (b), but a response, so it goes onto
    `r.msgsAfterAppend` and may be self-addressed (`appendEntry`'s self-acknowledgement
    is) -- and then (since 2026-10-10) carries no `Entries` and no `Context`, does not
    reject, and the node's term is nonzero (`AAMsgOk`, as for (a)).
(e) `MsgProp`, forwarded to the leader: `Term` must be unset and stays `0` (the body's
    `MsgProp`/`MsgReadIndex` exception); onto `r.msgs`, not self-addressed; (2026-11-28, #44) its
    `From` kept if set (a proposal forwarded over the network keeps its proposer; until then only
    an unset or the node's own `From`). And (2026-10-12) `MsgReadIndex`, forwarded the same way
    (the right disjunct).

`ctx` (2026-10-12) is the list `m.Context` holds (the precondition's `"Hctx"`), which the
abstract message carries.
Until 2026-10-01 `MsgAppResp`, `MsgSnap` and `MsgHeartbeatResp` were under (c),
invisible to the model. -/
def SendOk (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (out : List Msg) : Prop :=
  (∃ ty,
     (m.Type' = MsgVote ∨ m.Type' = MsgVoteResp ∨
      m.Type' = MsgPreVote ∨ m.Type' = MsgPreVoteResp) ∧
     mtypeOf m.Type' = some ty ∧
     m.Term' ≠ W64 0 ∧
     (m.Type' = MsgVote ∨ m.Type' = MsgPreVote → m.To' ≠ id) ∧
     (m.To' = id →
        ents = [] ∧ ctx = [] ∧
        uint.Z m.Term' ≤ uint.Z s.term + (if m.Type' = MsgPreVoteResp then 1 else 0)) ∧
     -- (2026-10-17) at most the node's term or the ceiling (`NGhost.tc`)
     (uint.Z m.Term' ≤ uint.Z s.term ∨ uint.Z m.Term' ≤ uint.Z s.gh.tc) ∧
     out = [absMsgFrom ty m id m.Term' ents ctx])
  ∨
  (∃ ty,
     (m.Type' = MsgApp ∨ m.Type' = MsgHeartbeat ∨
      m.Type' = MsgReadIndexResp ∨
      m.Type' = MsgHeartbeatResp) ∧
     mtypeOf m.Type' = some ty ∧
     m.Term' = W64 0 ∧
     m.To' ≠ id ∧
     -- (2026-10-29, stage U7) a term past `0` to stamp (`SentMsgShape`)
     s.term ≠ W64 0 ∧
     -- (2026-12-01, #66 T2 phase 4b: F3) a `MsgApp`'s entries of the node's term, or its
     -- destination's append response at the term recorded (`NGhost.ak`; `XQOk`'s `MsgF3Q`)
     (m.Type' = MsgApp → (∀ e ∈ ents, e.Term' = s.term) ∨ (s.gh.ak !! (m.To', s.term)).isSome) ∧
     out = [absMsgFrom ty m id s.term ents ctx])
  ∨
  ((m.Type' = MsgSnap ∧
    -- (raft-entsize [r3c], 2026-11-09) no entries and no context (`SentMsgShape`)
    ents = [] ∧ ctx = [] ∧
    m.Term' = W64 0 ∧
    m.To' ≠ id ∧
    -- (2026-10-19, D21 M3) not in the no-snapshot mode
    s.gh.ns = false ∧
    -- (2026-10-29, stage U7) a term past `0` to stamp (`SentMsgShape`)
    s.term ≠ W64 0 ∧
    -- (2026-11-24, the lifetime law) and past the attachment's term floor (`StorNames.t0`): a
    -- leader's (`maybeSendAppend`'s caller), whose term is past it (`LifeOk`)
    uint.Z s.gh.sn.t0 < uint.Z s.term)
   ∨
   -- (2026-10-29, stage U7: until then any type with `mtypeOf = none`) the two transfer messages,
   -- with no entries and no context, a `MsgTimeoutNow` at a term past `0` (`SentMsgShape`)
   ((m.Type' = MsgTimeoutNow ∨ m.Type' = MsgTransferLeader) ∧
    (m.Type' = MsgTimeoutNow → s.term ≠ W64 0) ∧ ents = [] ∧ ctx = [] ∧
    m.Term' = W64 0 ∧
    -- (antithesis parity B1) the other numbers zero, no rejection (`SentMsgShape`'s)
    (m.Index' = W64 0 ∧ m.LogTerm' = W64 0 ∧ m.Commit' = W64 0 ∧ m.Reject' = false) ∧
    m.To' ≠ id ∧
    out = [] ∧
    -- (raft-final, 2026-10-29, U7: the design's §2.3) a forwarded `MsgTransferLeader`, stamped with
    -- the node's term, to a destination and at a term recorded with a witness that it leads it
    -- (`NGhost.xw`, `xfW`; `raft.Step`'s transfer arm records its leader before `stepFollower`
    -- forwards). Until then only with leader transfer on (`NGhost.xf = false`, D21 M2r).
    (m.Type' = MsgTransferLeader → (s.gh.xw !! (m.To', s.term)).isSome) ∧
    -- (antithesis parity B1, option (b)) a `MsgTimeoutNow`, to a destination and at a term recorded
    -- with its acknowledgement of an index past `0` (`NGhost.xt`, `xtW`; `raft.Step` records the
    -- transferee before the step that sends it)
    (m.Type' = MsgTimeoutNow → (s.gh.xt !! (m.To', s.term)).isSome) ∧
    -- (2026-11-24, #33 S4) once a transfer request was stepped (`NGhost.xs`): until then every
    -- queued message is of a described type (`XfOk`'s last clause)
    s.gh.xs = true ∧
    -- (antithesis parity B1, transfer source) a forwarded `MsgTransferLeader`'s sender recorded
    -- (`NGhost.xsrc`; `raft.Step`'s transfer arm records it with `xw`'s record)
    (m.Type' = MsgTransferLeader → (s.gh.xsrc !! m.From').isSome)))
  ∨
  (m.Type' = MsgAppResp ∧
   m.Term' = W64 0 ∧
   -- (2026-10-29, stage U7: until then only self-addressed) a term past `0` to stamp
   s.term ≠ W64 0 ∧
   (m.To' = id →
      ents = [] ∧ ctx = [] ∧
      m.Reject' = false) ∧
   out = [absMsgFrom .appResp m id s.term ents ctx])
  ∨
  ((m.Type' = MsgProp ∧
    m.Term' = W64 0 ∧
    m.To' ≠ id ∧
    -- (2026-11-28, #44; until then from `id`) from its proposer, stamped `id` if unset
    out = [absMsgFrom .propose m (if m.From' = W64 0 then id else m.From') (W64 0) ents ctx])
   ∨
   (m.Type' = MsgReadIndex ∧
    m.Term' = W64 0 ∧
    m.To' ≠ id ∧
    out = [absMsgFrom .readIndex m (if m.From' = W64 0 then id else m.From') (W64 0) ents ctx]))

/- A caller discharges `SendOk` by picking the clause and splitting it: for a vote
message with `ty` the abstract type, in Rocq,

    left; exists ty; split_and!;
      [by right; left | apply mtype_of_MsgVoteResp | <Term ≠ 0>
       | intros [Hc|Hc]; revert Hc; w32_ne | <self> | done]

(the fourth discharges the request clause for a response type; `<self>` is the
self-addressed response's clause, vacuous for a request, `To ≠ id`)

(the last `done` fixes `out`); for a `MsgApp`, `right; left; exists mtype.App;
split_and!; [by left | .. | done | <To ≠ id> | done]`; for `MsgAppResp`,
`right; right; right; left; split_and!; [done | done | <self> | done]`; for `MsgSnap`,
`right; right; left; left; split_and!; [done | done | <To ≠ id> | ..]`. These are not lemmas
here because a spec file states and does not prove (etc/check-module-discipline.py,
F3).

**`ents`.** `m.Entries ↦*□ ents` is a precondition: it is what `ownRaftPhys` keeps for
the queued message (`outboxRel`, `InvRaftPhys.lean`). For a message built without
`Entries` the field is `slice.nil` and `ents = []` (`ownSlice_nil`). (Stage R4: the message's
state, `msgOwn ml 1 ⟨m, ents, sn, ctx, rs⟩`, ties `ents` and `ctx` to the heap.)

**`"Hsnap"`** (2026-10-03): for a `MsgSnap`, the snapshot `sv` that `m.Snapshot` points
to and its `ConfState.Voters` list `voters`, both read-only, and `out` is the
abstraction at those -- what `ownRaftPhys` keeps for the queued message (`msgAbs`).
Every other caller discharges it from its message type (`send_no_snap`,
`InvRaftPhys.lean`). (Stage R4: the pure premise `SnapOut` below; a caller of another type
discharges it by its message type.) -/

/-- The `MsgSnap` premise of `send` (stage R4): the message holds a snapshot `sv` and `out` is
its abstraction, at the lists of its `ConfState` (what `msgAbs` uses for a queued `MsgSnap`). -/
def SnapOut (id : w64) (s : NState) (m : MessageM) (sn : Option SnapshotM)
    (out : List Msg) : Prop :=
  m.Type' = MsgSnap →
    ∃ sv, sn = some sv ∧ out = [absSnapFrom m id s.term sv sv.Metadata'.ConfState'.lists] ∧
      -- (2026-12-01, #66 T2 phase 4b: F3) of the node's term, or its destination's append response
      -- at the term recorded (`NGhost.ak`; `XQOk`'s `MsgF3Q`)
      (sv.Metadata'.Term' = s.term ∨ (s.gh.ak !! (m.To', s.term)).isSome) ∧
      -- (W02 `hBF`, stage 4, 2026-12-13) its destination a recorded peer (`NGhost.pe`; `XQOk`'s
      -- `SnapPeerQ`): `maybeSendSnapshot` reads it off the tracker's active-peer clause (`PrvalsOk`)
      (s.gh.pe !! m.To').isSome

end send_ok

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Stated on `ownRaftPhys`, for **any** `s`. `send` touches `r.msgs`,
`r.msgsAfterAppend`, `r.logger` and the tracing hook, and *reads* `r.id` and `r.Term`;
everything else in `s` -- the tracker's progress map and `Progress` values, the log --
comes back as it went in, because `sendMsgs` changes only the outbox.
`maybeSendAppend` relies on it: it reads a `Progress` before this call and needs it
unchanged after (`NState.prvals`), and holds `ents` (read-only) across it.

From 2026-09-21 to 2026-09-22 this was stated on a variant predicate, `own_raft_bare`;
see notes/decisions.md ("Three layers") and notes/false-statements.md, 2026-09-21.

**One spec for both trace modes** (2026-11-09, trace-check Q8 stage 1 slice 5,
`notes/decisions.md`, "Q8 stage 1 (slice 5)"): `send`'s hook `traceSendMessage(r, m)` runs after the
message is queued, so in a traced cluster it reads the message back out of raft's state (the queue
accessor records it, `NGhost.lq`, `ownRaftPhysC_lq_lend`; `send` forgets it before returning). The
caller gives the hook's gate `HookGateOpt s.gh.tr r (sendOutGate id s c m.Type' out) Q` (as
`becomeCandidate`'s `HookGate`, slice 3: run at the hook, the logger field and, traced, the update
for the `SendEvOf` events of `out`'s message for a traced type) and gets `Q` back; a traced send is
not of a snapshot (the Draft's P2). Untraced, the gate is the struct's nil logger and any `Q`
(`raft.send.untraced`, `TracedUntraced.lean`, the statement before slice 5, with its premise
`s.gh.tr = none`); the Draft's `raft.send.tracedSpec` follows (`TracedHooks.lean`). -/
abbrev raft.send.spec : Prop :=
  ∀ (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc)
    (out : List Msg) (Q : IProp GF),
  -- `From` unset, or already the node's own (`RawNode.Propose` stamps `From: r.id`
  -- before `Step`; a follower forwards that proposal as it is). Either way the queued
  -- message has `From = id`.
  -- (2026-10-12) or a read-index request forwarded on, which keeps its requester
  -- (2026-10-13) or a leader-transfer request forwarded to the leader, which keeps its
  -- transferee
  -- (2026-11-28, #44) or a proposal forwarded on, which keeps its proposer
  (m.From' = W64 0 ∨ m.From' = id ∨ m.Type' = MsgReadIndex ∨ m.Type' = MsgTransferLeader ∨
    m.Type' = MsgProp) →
  SendOk id s m ents ctx out →
  SnapOut id s m sn out →
  -- (2026-10-22, D38a) a `MsgApp` of raft's shape (`maybeSendAppend`'s), for `SentMsgOk`
  (m.Type' = MsgApp → AppShape ⟨m, ents, sn, ctx, rs⟩) →
  -- (2026-10-22, D38a) no responses (raft sets them only on its local storage messages), for
  -- `SentMsgOk`: a message raft builds has none, a forwarded one none by `raft.Step`'s premise
  rs = [] →
  -- (2026-11-09, Q8 stage 1 slice 5; until then, stage 0, the premise `s.gh.tr = none`) a traced
  -- node sends no snapshot (the Draft's P2: Go traces one, the specification does not); (2026-11-12,
  -- trace-check implementation step 3, the design's §3.6 physical half; until then only `≠ some .snap`)
  -- and nothing of a type the model does not describe (no `MsgTimeoutNow`, no forwarded
  -- `MsgTransferLeader`: a traced node steps no transfer), so that what it queues has an abstraction
  -- (`XfOk`'s traced clause)
  (s.gh.tr ≠ none → ∃ ty, mtypeOf m.Type' = some ty ∧ ty ≠ .snap) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
      -- (out_size C3, 2026-11-12; until then `msgOwn` with a `MsgSnap`'s `snapUfT`) held at a
      -- content (`msgOwnZ`, at the node's flag `s.gh.sn.sz`): pinned (`sentOk`) and, in a cluster
      -- bounding proposed data, of bounded size unless a `MsgSnap` -- what the outbox keeps (`msgQ`)
      -- for the content a `Ready` hands out
      "Hm" ∷ msgOwnZ s.gh.sn.sz ml (DFrac.own 1) ⟨m, ents, sn, ctx, rs⟩ ∗
      -- (D22 S-b′3; U8 v2: valid or received, as the node's storage names pin it, `tsSrc`) a
      -- `MsgSnap`'s snapshot certified (`tsSrc_ne` for any other type)
      "#Hsrc" ∷ tsSrc s.gh.sn m.Type' sn (· ∈ s.logst.ksn) ∗
      -- (2026-11-09, Q8 stage 1 slice 5) the hook's gate, the caller's
      "Hgate" ∷ HookGateOpt s.gh.tr r (sendOutGate id s c m.Type' out) Q }}
    (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"send")) (Val #ml))
  {{ RET #(); ownRaftPhysCV c c.voters r id (sendMsgs s out) ∗ Q }}

end spec

end EtcdGrove
end Perennial
