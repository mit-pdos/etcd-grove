-- The copy for the part `RaftNoAx/` of `Spec/go_etcd_io/raft/v3/stepFollower.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/spec_stepFollower.v (feb5c73d4).

## `stepFollower`, for the message types in scope

`stepFollower.impl` (`Code/go_etcd_io/raft/v3.lean`; raft.go:1705) is a type
switch over `m.Type` with arms for `MsgProp`, `MsgApp`, `MsgHeartbeat`, `MsgSnap`,
`MsgTransferLeader`, `MsgForgetLeader`, `MsgTimeoutNow`, `MsgReadIndex` and
`MsgReadIndexResp`, then `return nil`. Specified for every type `Step` dispatches to it:

- `MsgVoteResp`, `MsgBeat`, `MsgAppResp`, `MsgHeartbeatResp`, and (since 2026-10-04)
  `MsgPreVoteResp`: no arm; nothing read or written, `nil`.
- `MsgProp`: `r.lead == None` → `Infof` and `return ErrProposalDropped`, state
  unchanged. Otherwise `r.disableProposalForwarding` is read -- `false`, by
  `ownRaftPhys`'s `HpropForward` scope conjunct, so the second drop is dead -- then
  `m.To = r.lead; r.send(m)`: `SendOk`'s `MsgProp` clause (e) -- `Term` stays `0`,
  `From` is stamped `id` if unset (else kept, 2026-11-28, #44) -- so the outbox grows by `absMsgFrom .propose (m with To :=
  lead) id 0 ents`, which is `propForward` below and `Step.propForward`'s message.
  (Until 2026-10-02 the forwarding arm was deferred behind a premise `lead = 0`.)
- `MsgApp`: `r.electionElapsed = 0` (not tracked), `r.lead = m.From`, then
  `handleAppendEntries` (`HandleAppResult` at `{ s with lead := m.From }`); `nil`.
- `MsgHeartbeat`: the same two stores, then `handleHeartbeat` (`heartbeatResult` at
  `{ s with lead := m.From }`); `nil`.
- `MsgSnap` (since 2026-10-02): the same two stores, then `handleSnapshot`
  (`HandleSnapResult` at `{ s with lead := m.From }`, for the snapshot `sv` that
  `m.Snapshot` points to); `nil`.

The role is never read: the triple holds for any `s`. (A caller reaching it through
`r.step` knows `s.role = .follower` from `NStateWf`.)

Lean notes:
* Rocq's `prop_forward` and `follower_step_result` are `propForward` and
  `FollowerStepResult` (a Prop-valued definition); `if decide (P) then … else …` is
  `if P then … else …`.
* The Rocq file also defines a tactic, `step_no_snap`, for a caller of
  `stepFollower`/`stepCandidate` with a message that is not a `MsgSnap`: it discharges
  the `"Hsnap"` premise's wand by its antecedent's falsity (some hypothesis `m.Type =
  c`, or a disjunction of such, with `c` not `MsgSnap`). A spec file states and does
  not prove, so it is not ported here (a proof introduces the antecedent and refutes it
  by rewriting and `decide`).

raft v3.7 (2026-10-15, stage R4): `m` is a `*pb.Message` (`ml`), taken as `Step` passes it
(`msgIn ml dqe`, the entry pointers owned for a `MsgProp` and read-only otherwise) and not given
back: a forwarded message (`MsgProp`, `MsgReadIndex`, `MsgTransferLeader`) gets `m.To =
new(r.lead)` and is frozen (`msgIn_to_msgOwn`) and queued by `send`; a `MsgApp`/`MsgSnap` goes
to `handleAppendEntries`/`handleSnapshot` whole. The `"Hctx"`/`"Hrents"`/`"Hents"` points-tos are
the message's state (`ents`, `cl`); the `MsgSnap` premise is pure, on the snapshot the message
holds (`sn = some sv`) and its `ConfState`'s lists (`scfg = sv.Metadata'.ConfState'.lists`; until
the retarget the read-only slices, `ownCSL`); "`Entries`/`Context` `nil`" is `ents = []`/`cl = []`.
-/
module

-- read-index (2026-10-12): `addReadState`
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__responseToReadIndexReq
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__handleAppendEntries
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__handleHeartbeat
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__handleSnapshot
-- (2026-10-13) `HupOk`, for `MsgTimeoutNow`
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__hup
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedSend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section results
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The forwarded proposal as `send` queues it: `m` with `To := lead`, `From` stamped `id` if
unset (2026-11-28, #44: a proposal forwarded over the network keeps its proposer, as a read-index
request does; until then always `id`, the premise `From = 0 ∨ From = id`), `Term = 0` (not stamped
for `MsgProp`), the rest `m`'s. Field for field what `Step.propForward` sends. -/
def propForward (id lead : w64) (m : MessageM) (ents : List EntryM)
    (cl : List w8 := []) : Msg :=
  Msg.mkV .propose (if m.From' = W64 0 then id else m.From') lead (W64 0) m.Reject' m.Index'
    m.LogTerm' m.Commit' m.RejectHint' ents [] cl

/-- A read-index request forwarded to the leader `lead` (2026-10-12): `From` stamped if unset
(a twice-forwarded request keeps its requester), `Term` left at `0`. -/
def readForward (id lead : w64) (m : MessageM) (ents : List EntryM)
    (cl : List w8 := []) : Msg :=
  Msg.mkV .readIndex (if m.From' = W64 0 then id else m.From') lead (W64 0) m.Reject' m.Index'
    m.LogTerm' m.Commit' m.RejectHint' ents [] cl

/-- `FollowerStepResult` at the configuration `c` (2026-10-13, reconfiguration stage A2), with
the configuration `c'` the node is at afterwards: `c` itself (from 2026-10-14, stage A3, to
2026-10-28, stage U0, the snapshot's after a `MsgSnap` that `restore` installs, `SnapCfgOk`; now
`appliedSnap` switches); `MsgTimeoutNow` campaigns at `c` (`HupOkC`). -/
def FollowerStepResultC (c : CfgM) (scfg : CSLists) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sv : SnapshotM) (dropped : Bool) (s' : NState)
    (c' : CfgM) (cl : List w8 := []) : Prop :=
  c' = c ∧
  (if m.Type' = MsgVoteResp then dropped = false ∧ s' = s
     else if m.Type' = MsgProp then
       if s.lead = W64 0 then dropped = true ∧ s' = s
       else dropped = false ∧ s' = sendMsgs s [propForward id s.lead m ents cl]
     else if m.Type' = MsgApp then
       dropped = false ∧ HandleAppResult id { s with lead := m.From' } m ents s'
     else if m.Type' = MsgHeartbeat then
       dropped = false ∧ s' = heartbeatResult id { s with lead := m.From' } m cl
     else if m.Type' = MsgBeat ∨ m.Type' = MsgAppResp ∨ m.Type' = MsgHeartbeatResp ∨
    m.Type' = MsgCheckQuorum then
       dropped = false ∧ s' = s
     else if m.Type' = MsgSnap then
       dropped = false ∧ HandleSnapResult id { s with lead := m.From' } m sv scfg s'
     else if m.Type' = MsgPreVoteResp then dropped = false ∧ s' = s
     -- read-index (2026-10-12): a request goes to the leader, a response becomes a `ReadState`
     else if m.Type' = MsgReadIndex then
       dropped = false ∧
       (if s.lead = W64 0 then s' = s
        else s' = sendMsgs s [readForward id s.lead m ents cl])
     else if m.Type' = MsgReadIndexResp then
       dropped = false ∧
       (match ents with
        | [e] => s' = addReadState s m.Index' e.Data'
        | _ => s' = s)
     else if m.Type' = MsgForgetLeader then dropped = false ∧ s' = { s with lead := W64 0 }
     else if m.Type' = MsgTransferLeader ∨ m.Type' = MsgUnreachable ∨ m.Type' = MsgSnapStatus then
       dropped = false ∧ s' = s
     else if m.Type' = MsgTimeoutNow then
       -- (2026-10-17) the transfer's campaign makes no pre-candidate; (#33 parity B1, 2026-11-26)
       -- `hup(campaignTransfer)`'s result, its requests carrying the transfer marker
       dropped = false ∧ HupOkC c id campaignTransfer s s' ∧ (s'.role = .preCandidate → s'.role = s.role)
     else False)

end results

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Premises, by type:
- `MsgProp`: `Term = 0` (`send`'s `MsgProp` clause) and `lead ≠ id` (`send`'s self-addressed
  `Panicf`) -- for the forwarding arm; any `From` (2026-11-28, #44; from 2026-10-06 `From` unset
  or `id`, until then unset): `send` stamps an unset one and keeps any other;
- `MsgApp`: `handleAppendEntries`'s premises, at `s` (`lead` does not enter them),
  `m.From ≠ id` among them since 2026-10-10 (and `handleSnapshot`'s for a `MsgSnap`);
- `MsgHeartbeat`: `handleHeartbeat`'s two -- `m.Commit` within the log (`commitTo`'s
  `Panicf`; the protocol fact `heartbeat_commit_le_last`) and `m.From ≠ id` (`send`'s
  self-addressed `Panicf`);
- `Hents`: the `Entries` slice for the two types that use it -- read-only for
  `send`/`maybeAppend`, with its capacity for `maybeAppend` (it may adopt the slice).
  For `MsgVoteResp` the wand is discharged by the type. 

At any configuration since 2026-10-13 (reconfiguration stage A2): the struct at `c`
(`ownRaftPhysCV c c.voters`); `MsgTimeoutNow`'s campaign is at `c` (`FollowerStepResultC`).
A `MsgSnap` (since 2026-10-14, stage A3) at any `c`, joint or not, of a snapshot whose
`ConfState` holds the lists `scfg` (since B8 any well-formed ones, joint included, the node one
of its ids: `SnapScope`, `CSLists.Has`; in A3 non-joint with any voters; until then only at a non-joint
`c`, its voters `c.incoming`), after which the node is at the snapshot's configuration if
`restore` installed it (`SnapCfgOk`). (The statement on `ownRaftPhys`, `specS`, had no caller
and is gone.)

(2026-11-10, Q8 stage 1 slice 8 of `notes/trace-validation-plan.md`) **One spec for both modes**, in
place of stage 0's premise `s.gh.tr = none`: the caller's resource `G` goes through the gates of the
arm that runs, each conditioned on its type (`notes/decisions.md`, "Q8 stage 1 (slice 8)"): a
`MsgApp`'s or a `MsgHeartbeat`'s reply gate (`G` to `G'`, as the handlers' specs', at the state with
the sender as leader); a forward to the leader (`MsgProp`, `MsgReadIndex`, `MsgTransferLeader`: no
traced type) the send's gate at no event (`G` back to `G`, the logger field); a `MsgTimeoutNow`'s
campaign `hup`'s gates (`G` to `G'`). It gives back `G'` for those three types (a `MsgTimeoutNow`
that does not campaign gives `G`, at `s' = s`, as `hup`'s), else `G`. A `MsgSnap` only untraced
(`handleSnapshot`'s premise; the Draft's P2). The untraced instance is `stepFollower.untraced`
(`TracedUntracedStep.lean`).
-/
abbrev stepFollower.spec : Prop :=
  -- (2026-11-24, #33 S4 P-raft-1b) the no-snapshot flag (`NoSnapG`, `IdxFreeN`; `false` for a caller
  -- whose `IdxFree` premise fixes it): at `true` the log not compacted, whatever the trace mode
  ∀ {nc : Bool} (c : CfgM) (scfg : CSLists) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (rs : List Loc) (sv : SnapshotM) (cl : List w8)
    (G G' : List Msg → IProp GF),
  (m.Type' = MsgVoteResp ∨ m.Type' = MsgProp ∨
   m.Type' = MsgApp ∨ m.Type' = MsgHeartbeat ∨
   (m.Type' = MsgBeat ∨ m.Type' = MsgAppResp ∨ m.Type' = MsgHeartbeatResp ∨
    m.Type' = MsgCheckQuorum) ∨
   m.Type' = MsgSnap ∨ m.Type' = MsgPreVoteResp ∨
   m.Type' = MsgReadIndex ∨
   (m.Type' = MsgReadIndexResp ∨ m.Type' = MsgForgetLeader ∨ m.Type' = MsgTransferLeader ∨
    m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨ m.Type' = MsgSnapStatus)) →
  -- (2026-10-12) a read-index request is unstamped, and the leader is another node
  (m.Type' = MsgReadIndex → m.Term' = W64 0 ∧ s.lead ≠ id) →
  -- (2026-10-29, stage U7) a replication message at a term past `0`, the handlers' replies' (`SentMsgShape`)
  (m.Type' = MsgApp ∨ m.Type' = MsgHeartbeat ∨ m.Type' = MsgSnap → s.term ≠ W64 0) →
  -- (2026-11-28, #44; until then also `m.From' = W64 0 ∨ m.From' = id`)
  (m.Type' = MsgProp →
     m.Term' = W64 0 ∧
     s.lead ≠ id) →
  (m.Type' = MsgApp →
     PlogWf (entryID.mk m.LogTerm' m.Index') ents ∧
     uint.Z m.Index' + (ents.length : Int) + 1 < 2^64 ∧
     (let ls := s.logst
      let es := ls.sents ++ ls.uents
      uint.Z ls.committed ≤ uint.Z m.Index' →
      PlogMatches ls.prev es (entryID.mk m.LogTerm' m.Index') →
      plogFindConflict ls.prev es ents = W64 0 ∨
      uint.Z ls.committed < uint.Z (plogFindConflict ls.prev es ents)) ∧
     -- from another node (2026-10-10, `handleAppendEntries`'s premise)
     m.From' ≠ id ∧
     -- (2026-10-16, stage R8a) not a leader (`handleAppendEntries`'s premise: a leader's log only
     -- grows); `Step` dispatches here at a follower
     s.role ≠ .leader) →
  (m.Type' = MsgHeartbeat →
     uint.Z m.Commit' ≤ plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents) ∧
     m.From' ≠ id) →
  -- (2026-10-13) a leader-transfer request is forwarded only unstamped (`send` panics on
  -- a stamped one; a stamped request reaches a follower of its term only without a leader:
  -- `raft.Step`'s premise), to another node; `MsgTimeoutNow` campaigns: the term does not
  -- wrap and `r.step` agrees with the role (`hup`'s premises)
  (m.Type' = MsgTransferLeader ∨ m.Type' = MsgTimeoutNow →
     (m.Type' = MsgTransferLeader → (s.lead = W64 0 ∨ (m.Term' = W64 0 ∧ s.lead ≠ id)) ∧
        ents = [] ∧ cl = [] ∧
        -- (antithesis parity B1) its other numbers zero, no rejection (`send`'s transfer case)
        (m.Index' = W64 0 ∧ m.LogTerm' = W64 0 ∧ m.Commit' = W64 0 ∧ m.Reject' = false) ∧
        -- (raft-final, 2026-10-29, U7: the design's A8) a forward to the leader recorded with its
        -- witness (`NGhost.xw`: `raft.Step`'s transfer arm, `send`'s clause (c)); until then only
        -- with leader transfer on (`NGhost.xf = false`, D21 M2r)
        (s.lead ≠ W64 0 → (s.gh.xw !! (s.lead, s.term)).isSome) ∧
        -- (antithesis parity B1, transfer source) and its sender recorded (`NGhost.xsrc`)
        (s.lead ≠ W64 0 → (s.gh.xsrc !! m.From').isSome)) ∧
     (m.Type' = MsgTimeoutNow → uint.Z s.term + 1 < 2 ^ 64 ∧ NStateWf s ∧
       -- (D19i part 1) the floor at most `applied` (`hup`'s)
       uint.Z s.logst.fl ≤ uint.Z s.logst.applied)) →
  -- a snapshot (stage R4: pure, on the snapshot the message holds and its `ConfState`'s lists)
  (m.Type' = MsgSnap →
     sn = some sv ∧ scfg = sv.Metadata'.ConfState'.lists ∧
     SnapScopeIf id sv scfg ∧ s.role = .follower ∧ s.votes = ∅ ∧ m.From' ≠ id ∧
     -- (2026-10-19, D21 M3) outside the no-snapshot mode
     s.gh.ns = false ∧
     -- (2026-11-10, Q8 stage 1 slice 8; until then, stage 0, of every message) untraced
     -- (`handleSnapshot`'s premise: a traced node receives no snapshot, the Draft's P2)
     s.gh.tr = none) →
  -- (2026-10-22, D38a) a message forwarded to the leader has no responses (`send`'s premise)
  (m.Type' = MsgProp ∨ m.Type' = MsgReadIndex ∨ m.Type' = MsgTransferLeader → rs = []) →
  -- (2026-11-10, slice 14) the caller's resources indexed by the outbox; after a campaign up to
  -- order (`hup`'s)
  PermInv G' →
  -- ... and `G` ignoring it untraced (a snapshot, untraced only, is handled through no gate)
  IdxFreeN nc s.gh.tr G →
  -- (2026-11-12, trace-check implementation step 3, the design's §3.6 physical half) a traced node
  -- forwards no transfer request (a type the model does not describe, which `send` takes only
  -- untraced): `raft.Step.spec`'s premise
  (m.Type' = MsgTransferLeader → s.gh.tr = none) →
  -- (2026-11-24, #33 S4) a transfer request recorded as stepped (`NGhost.xs`, which `raft.Step`'s
  -- transfer arm sets before the step at a follower or a leader), for the forward to the leader
  -- (`send`'s transfer clause): a leaderless follower forwards nothing (and the preamble's
  -- step-down leaves no leader)
  (m.Type' = MsgTransferLeader → s.lead ≠ W64 0 → s.gh.xs = true) →
  -- (2026-11-30, #66 tier 2, T2 stage 2: F2) not a leader (`r.step` is `stepFollower`, `NStateWf`):
  -- the `MsgApp`/`MsgHeartbeat`/`MsgSnap` arms store `r.lead = m.From`, which a leader stepping as
  -- one may not (`HldOk`)
  s.role ≠ .leader →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
      -- (stage R4) the message, as `Step` received it (its `Context` holding `cl`: what a
      -- forwarded proposal and the response to a heartbeat carry)
      -- (out_size C3) at its content, of bounded size under the node's flag for the types whose
      -- objects the step moves (`movesB`: appended, forwarded, stored, echoed)
      "Hm" ∷ msgInC (s.gh.sn.sz && movesB m.Type') ml
               (if m.Type' = MsgProp then DFrac.own 1 else DFrac.discard)
               ⟨m, ents, sn, cl, rs⟩ ∗
      -- (D22 S-b′3; U8 v2: pinned at the node's storage names, `rcvSrc`) a `MsgSnap`'s snapshot
      -- certified (`handleSnapshot`'s; `rcvSrc_ne` for any other type)
      "#Hcert" ∷ rcvSrc s.gh.sn m.Type' sn ∗
      -- (2026-11-10, Q8 stage 1 slice 8; until then, stage 0, the premise `s.gh.tr = none`) the
      -- caller's resource, through the gates of the arm that runs
      -- (2026-11-10, slice 14) indexed by the outbox: `G` at `s`'s, each gate's resource after it at
      -- the outbox with the message queued
      "HG" ∷ G s.outbox ∗
      -- a `MsgApp`: `handleAppendEntries`'s reply gate, at the state with the sender as leader
      "Hgapp" ∷ (⌜m.Type' = MsgApp⌝ -∗ ∀ (s1 : NState) (mm : Msg),
        ⌜HandleAppResult id { s with lead := m.From' } m ents (sendMsgs s1 [mm])⌝ -∗
        G s.outbox -∗ HookGateOpt s.gh.tr r (sendOutGate id s1 c MsgAppResp [mm])
          (G' (sendMsgs s1 [mm]).outbox)) ∗
      -- a `MsgHeartbeat`: `handleHeartbeat`'s, at that state with the commit moved
      "Hghb" ∷ (⌜m.Type' = MsgHeartbeat⌝ -∗ G s.outbox -∗ HookGateOpt s.gh.tr r
        (sendOutGate id { ({ s with lead := m.From' } : NState) with
            logst := { s.logst with committed := plogCommitTo s.logst.committed m.Commit' } }
          c MsgHeartbeatResp [{ Msg.plain .heartbeatResp id m.From' s.term false with ctx := cl }])
        (G' (s.outbox ++ [{ Msg.plain .heartbeatResp id m.From' s.term false with ctx := cl }]))) ∗
      -- a forward to the leader: the send's gate, at no event (none of the three types is traced),
      -- whatever untraced messages it queues
      "Hgfwd" ∷ (⌜m.Type' = MsgProp ∨ m.Type' = MsgReadIndex ∨ m.Type' = MsgTransferLeader⌝ -∗
        -- (2026-11-24, P-raft-1b) and no snapshot
        ∀ out : List Msg, ⌜∀ x ∈ out, x.ty.traced = false ∧ x.ty ≠ .snap⌝ -∗ G s.outbox -∗
        HookGateOpt s.gh.tr r none (G (s.outbox ++ out))) ∗
      -- a `MsgTimeoutNow`: `hup(campaignTransfer)`'s gates (the `BecomeCandidate` line, then each
      -- vote message, at the candidate's state)
      "Hgcamp" ∷ (⌜m.Type' = MsgTimeoutNow⌝ -∗ G s.outbox -∗
        HookGate s.gh.tr r (NodeEvOf (W64 1) id (becomeCandidate id s) c) (G' s.outbox)) ∗
      "#Hgvote" ∷ □ (⌜m.Type' = MsgTimeoutNow⌝ -∗
        ∀ (pvs : GMap w64 Progress) (y : w64) (o : List Msg), ⌜y ∈ c.voters⌝ -∗ G' o -∗
        HookGateOpt s.gh.tr r
          (sendOutGate id { becomeCandidate id s with prvals := pvs } c
            (if y = id then vrespW32 false else vreqW32 false)
            [campMsg false id (s.term + W64 1) (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents))
              campaignTransfer y])
          (G' (o ++ [campMsg false id (s.term + W64 1) (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents))
              campaignTransfer y]))) }}
    (App (App (Val #(functions stepFollower [])) (Val #r)) (Val #ml))
  {{ (err : GoInterface) (s' : NState) (dropped : Bool) (c' : CfgM), RET #err;
      ownRaftPhysCV c' c'.voters r id s' ∗
      ⌜FollowerStepResultC c scfg id s m ents sv dropped s' c' cl⌝ ∗
      (if dropped then globalAddr ErrProposalDropped ↦□ err
       else ⌜err = interface.nil⌝) ∗
      -- `G'` after a reply or a campaign; else `G` (a `MsgTimeoutNow` without a campaign at `s`)
      ((⌜m.Type' = MsgApp ∨ m.Type' = MsgHeartbeat ∨ m.Type' = MsgTimeoutNow⌝ ∗ G' s'.outbox) ∨
       (⌜m.Type' ≠ MsgApp ∧ m.Type' ≠ MsgHeartbeat ∧ (m.Type' = MsgTimeoutNow → s' = s)⌝ ∗ G s'.outbox)) }}

end spec

end EtcdGrove
end Perennial
