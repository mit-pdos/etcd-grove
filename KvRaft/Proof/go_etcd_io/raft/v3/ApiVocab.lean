-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/ApiVocab.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The vocabulary of raft's node API (2026-10-26, raft's signature, stage 1;
`notes/decisions.md`, "Package signatures"): the records and predicates the public node specs
(`Spec/go_etcd_io/raft/v3/Api.lean`) and their laws are stated in, moved here from the modules the
signature seals (`InvRaftPhys`, `InvRawnode`, `InvRawnodeReady`, `InvBoot`) and from the
`RawNode`-level specs (`NewRawNode`, `newRaft`, `Config.validate`, `RawNode.ProposeConfChange`),
so that a client can name them without reaching raft's internals (`etc/api-check.py
etc/api/raft.txt`). Nothing here mentions the raft struct or `NState`: it is what a client of
`node` sends, receives and proves, and the `RawNode`'s client-facing state (`RNState`, which
`InvNode`'s run-loop protocol is stated over). Transparent for now; a later stage seals what
clients need not see inside (`RNState.steps : List Pending` and `readyDq`'s fractions are
internals in the open: `notes/raft-spec-review.md`, "Modularity review").
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.CCApply
public import KvRaft.Proof.go_etcd_io.raft.v3.InvConfChangeMsg
public import KvRaft.Proof.go_etcd_io.raft.v3.InvLogger
public import KvRaft.Proof.go_etcd_io.raft.v3.InvMisc
public import KvRaft.Proof.go_etcd_io.raft.v3.InvRaftlog
public import KvRaft.Proof.go_etcd_io.raft.v3.InvReadylog
public import KvRaft.Proof.go_etcd_io.raft.v3.InvTrackerC
public import KvRaft.Proof.go_etcd_io.raft.v3.InvPbSnapSet
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.RaftState
public import KvRaft.Proof.go_etcd_io.raft.v3.SnapConf
public import KvRaft.Proof.go_etcd_io.raft.v3.StepLemmasR
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.RefinementDyn
public import KvRaft.Proof.go_etcd_io.raft.v3.InvStorage
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.CommitWit
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.Facts
public import Proof.go_etcd_io.raft.v3.Protocol.RnMode
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.Refinement
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.ResultsDyn
public import KvRaft.Spec.google_golang_org.protobuf.proto.MarshalConfChange

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI OFE ORA Iris.ProofMode go_etcd_io.raft.v3

-- from Proof/go_etcd_io/raft/v3/InvRaftPhys.lean
section
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- A queued message: its pointer and the state it holds (stage R4). -/
structure QMsg [GooseExts] where
  loc : Loc
  st : MsgSt

/-- What a queued message holding `st` contributes to the abstract outbox (see above; stage R4:
pure, over the message's state). -/
def msgAbs (st : MsgSt) (a : Option Msg) : Prop :=
  (mtypeOf st.msg.Type' = none ∧ a = none) ∨
  (∃ ty, mtypeOf st.msg.Type' = some ty ∧ ty ≠ .snap ∧
    a = some (absMsg ty st.msg st.ents st.ctx)) ∨
  (∃ sv : SnapshotM, mtypeOf st.msg.Type' = some .snap ∧ st.snap = some sv ∧
    a = some (absSnap st.msg sv sv.Metadata'.ConfState'.lists))

/-- (2026-10-19, D21 M2r) The types a node in the no-transfer mode sends (`SentMsgOk`; from D22 S-a
to S-c: in both the no-snapshot and the no-transfer modes): replication, election, pre-vote,
read-index, a forwarded proposal, and (2026-10-20, D22 S-c) a leader's `MsgSnap`; no
`MsgTimeoutNow` and no `MsgTransferLeader` (leader transfer off, `NGhost.xf`). -/
def sentTypes : List w32 :=
  [MsgProp, MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp,
   MsgReadIndex, MsgReadIndexResp, MsgPreVote, MsgPreVoteResp, MsgSnap]

/-- (2026-10-22, D38a) **The shape of a `MsgApp` raft sends**: no vote, not a rejection, no
hint, no snapshot, no context, no responses -- the fields the msgappv2 codec's short frame does not
carry (its decoder sets them to their defaults). Raft's one `MsgApp` (`maybeSendAppend`) sets only
`To`, `Type`, `Index`, `LogTerm`, `Entries`, `Commit` (and `send`, `From` and `Term`). -/
def AppShape (st : MsgSt) : Prop :=
  st.msg.Vote' = W64 0 ∧ st.msg.Reject' = false ∧ st.msg.RejectHint' = W64 0 ∧
  st.snap = none ∧ st.ctx = [] ∧ st.resps = []

/-- (2026-10-19, D21 M2r, D21g (A)) **What a sender in the no-transfer mode promises of a message
it queues** (from D22 S-a to S-c: in both modes), beyond its protocol abstraction (`isRaftMsg`
carries it to the receiver): a type of
`sentTypes`, a nonzero sender, unstamped (`Term = 0`) exactly when a forwarded proposal or
read-index request, and from a node other than its destination unless it is a read-index request
or (2026-11-28, #44) a proposal (forwarded, each keeps its requester: a node `X` that forwarded a
proposal to a stale leader `F` may since lead, and `F`, now its follower, forwards it on to `X` with
`From = X`), a vote or pre-vote response, or an accepting `MsgAppResp`
(the self-addressed responses `acceptReady` steps). What a receiver's `NetMsgOk` needs of a
message addressed to it (`NetMsgOk.of_sent`, `InvRawnode.lean`). (2026-10-22, D38a) And a `MsgApp`
of raft's shape (`AppShape`), what rafthttp's msgappv2 codec needs to carry it whole; and no
message with responses (raft sets them only on its local storage messages), what both of rafthttp's
codecs need to marshal it (`MsgMarshals`). -/
def SentMsgOk (st : MsgSt) : Prop :=
  st.msg.Type' ∈ sentTypes ∧ st.msg.From' ≠ W64 0 ∧
  (st.msg.Type' = MsgProp ∨ st.msg.Type' = MsgReadIndex → st.msg.Term' = W64 0) ∧
  (¬ (st.msg.Type' = MsgProp ∨ st.msg.Type' = MsgReadIndex) → st.msg.Term' ≠ W64 0) ∧
  -- (2026-11-28, #44) a forwarded proposal exempt too, as a read-index request
  (st.msg.Type' ≠ MsgReadIndex → st.msg.Type' ≠ MsgProp → st.msg.Type' ≠ MsgVoteResp →
     st.msg.Type' ≠ MsgPreVoteResp →
     (st.msg.Type' = MsgAppResp → st.msg.Reject' = true) → st.msg.From' ≠ st.msg.To') ∧
  (st.msg.Type' = MsgApp → AppShape st) ∧
  st.resps = []

/-- (2026-10-22, D38a) `SentMsgOk` carries over to a message with the same scalars and no
responses, if it is not a `MsgApp` (whose shape reads the rest): e.g. a `MsgSnap` with its
snapshot replaced. -/
theorem SentMsgOk.of_msg {st st' : MsgSt} (H : SentMsgOk st) (hm : st'.msg = st.msg)
    (hr : st'.resps = []) (hna : st.msg.Type' ≠ MsgApp) : SentMsgOk st' := by
  obtain ⟨a, b, c, d, e, -, -⟩ := H
  unfold SentMsgOk; rw [hm]
  exact ⟨a, b, c, d, e, fun h => absurd h hna, hr⟩

/-- (2026-10-29, stage U7) The types raft sends in any cluster: `sentTypes` with leader transfer's
two, `MsgTimeoutNow` and a forwarded `MsgTransferLeader`. -/
def sentShapeTypes : List w32 := sentTypes ++ [MsgTimeoutNow, MsgTransferLeader]

/-- (2026-10-29, stage U7) **What a sender promises of a message it queues, in every cluster**
(`SentMsgOk` without the no-transfer mode): a type of `sentShapeTypes`, a nonzero sender, unstamped
(`Term = 0`) for a forwarded proposal or read-index request, stamped (`Term ≠ 0`) for every type but
those and a forwarded `MsgTransferLeader` (no term or the forwarder's: `send` stamps the follower's,
which may be `0`), from a node other than its destination unless it is a read-index request or (2026-11-28, #44) a
proposal (forwarded on, each keeps its requester, possibly the destination), a vote or pre-vote response, an accepting `MsgAppResp` or a transfer request (its `From` is the transferee,
possibly the leader it is forwarded to); a `MsgApp` of raft's shape; the transfer messages and
(raft-entsize [r3c], 2026-11-09) a `MsgSnap` with no entries and no context; no responses. (The frozen design's `MsgSnap` index bound below `2^61` is not
here yet: `stepIn_intro` keeps it as a premise; `notes/raft-unified-plan.md`, "Spec changes during
track A (third)".) -/
def SentMsgShape (st : MsgSt) : Prop :=
  st.msg.Type' ∈ sentShapeTypes ∧ st.msg.From' ≠ W64 0 ∧
  -- (antithesis parity B1, paired with the unstamped types' term clause: positions kept) a transfer
  -- message's other numbers zero and no rejection (raft builds both with only type, ends and term; a
  -- forward keeps the received ones, `NetMsgOk`'s)
  ((st.msg.Type' = MsgProp ∨ st.msg.Type' = MsgReadIndex → st.msg.Term' = W64 0) ∧
    (st.msg.Type' = MsgTimeoutNow ∨ st.msg.Type' = MsgTransferLeader → st.msg.Index' = W64 0 ∧ st.msg.LogTerm' = W64 0 ∧ st.msg.Commit' = W64 0 ∧ st.msg.Reject' = false)) ∧
  (¬ (st.msg.Type' = MsgProp ∨ st.msg.Type' = MsgReadIndex ∨ st.msg.Type' = MsgTransferLeader) →
     st.msg.Term' ≠ W64 0) ∧
  -- (2026-11-28, #44) a forwarded proposal exempt too, as a read-index request
  (st.msg.Type' ≠ MsgReadIndex → st.msg.Type' ≠ MsgProp → st.msg.Type' ≠ MsgVoteResp →
     st.msg.Type' ≠ MsgPreVoteResp → st.msg.Type' ≠ MsgTransferLeader →
     (st.msg.Type' = MsgAppResp → st.msg.Reject' = true) → st.msg.From' ≠ st.msg.To') ∧
  (st.msg.Type' = MsgApp → AppShape st) ∧
  (st.msg.Type' = MsgTimeoutNow ∨ st.msg.Type' = MsgTransferLeader ∨ st.msg.Type' = MsgSnap →
    st.ents = [] ∧ st.ctx = []) ∧
  st.resps = []

/-- (2026-10-29, stage U7) A message of a type the model describes (no transfer message) of the
shape `SentMsgShape` is `SentMsgOk`. -/
theorem SentMsgShape.ok {st : MsgSt} (H : SentMsgShape st) (hd : mtypeOf st.msg.Type' ≠ none) :
    SentMsgOk st := by
  obtain ⟨Hty, Hf, H0, H1, Hft, Hsh, -, Hrs⟩ := H
  have Hnt : st.msg.Type' ≠ MsgTimeoutNow := fun h => hd (by rw [h]; rfl)
  have Hnl : st.msg.Type' ≠ MsgTransferLeader := fun h => hd (by rw [h]; rfl)
  refine ⟨?_, Hf, H0.1, fun h => H1 (fun h' => h (h'.imp_right (·.resolve_right Hnl))),
    fun a p b c d => Hft a p b c Hnl d, Hsh, Hrs⟩
  simp only [sentShapeTypes, List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false]
    at Hty
  rcases Hty with h | h | h
  · exact h
  · exact absurd h Hnt
  · exact absurd h Hnl

/-- (2026-10-29, stage U7) `SentMsgShape` carries over to a message with the same scalars, entries
and context and no responses, if it is not a `MsgApp`: e.g. a `MsgSnap` with its snapshot
replaced. -/
theorem SentMsgShape.of_msg {st st' : MsgSt} (H : SentMsgShape st) (hm : st'.msg = st.msg)
    (he : st'.ents = st.ents) (hc : st'.ctx = st.ctx)
    (hr : st'.resps = []) (hna : st.msg.Type' ≠ MsgApp) : SentMsgShape st' := by
  obtain ⟨a, b, c, d, e, -, g, -⟩ := H
  unfold SentMsgShape; rw [hm, he, hc]
  exact ⟨a, b, c, d, e, fun h => absurd h hna, g, hr⟩

/-- (2026-10-22, D38a) **A `MsgApp` is from its sender** `id`: `send` stamps `From = r.id` into every
message but a forwarded read-index or transfer request, and raft's one `MsgApp` (`maybeSendAppend`)
is the node's own. What rafthttp's msgappv2 codec needs: its frames carry no sender, the decoder
sets the stream's remote peer (`XfOk`, `isRaftMsg`). -/
def AppFrom (id : w64) (st : MsgSt) : Prop := st.msg.Type' = MsgApp → st.msg.From' = id

/-- I-R. Raft stamps append and snapshot messages and the two replication replies with the local id. -/
def replicationFrom (id : w64) (st : MsgSt) : Prop :=
  st.msg.Type' = MsgApp ∨ st.msg.Type' = MsgSnap ∨
    st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp → st.msg.From' = id


/-- (restart S7.3, 2026-11-14; `notes/restart-s7-p2a.md`) **A `MsgSnap` is not to its sender** `id`:
`send` panics on a non-response message addressed to `r.id` (`raft.go`, `message should not be
self-addressed`), and a `MsgSnap` is no response. -/
def SnapNotSelf (id : w64) (st : MsgSt) : Prop := st.msg.Type' = MsgSnap → st.msg.To' ≠ id

-- (U8 v2, 2026-10-29) `NsCap` (the no-snapshot mode's storage cap, `storCap st 1`) removed: the mode
-- is dropped at raft's level (`ownRaftPhys`'s `Hnsoff`).

end

-- from Proof/go_etcd_io/raft/v3/InvRawnode.lean
section
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-- A local message `acceptReady` queued for `Advance` to step:

- `self pv t`: a self-addressed response from `msgsAfterAppend` (a candidate's own vote,
  a pre-candidate's own pre-vote -- `pv` -- or a leader's own `MsgAppResp`) of term `t`
  (2026-10-10; until then `self a`, with the message's abstraction `a`);
- `appendAck t b last sn`: `MsgStorageAppendResp` at term `t` acknowledging the log up to
  `last` (queued when there were unstable entries; D22 S-d3a, 2026-10-21: `none`, with `Index`
  `0`, when there were none) and the snapshot `sn` the `Ready` handed out (D22 S-d3a: queued for a
  snapshot too, `needStorageAppendRespMsg`); (D22 S-d3b, 2026-10-21) `b` is the log's boundary at
  the `Ready`, which what the storage will hold follows (`LogState.stored`) -- a restore between
  the `Ready` and the `Advance` moves the boundary, not `stored`;
- `applyAck ents`: `MsgStorageApplyResp` carrying the committed entries handed out for
  applying. -/
inductive Pending [GooseExts] where
  | self (pv : Bool) (t : w64)
  | appendAck (term : w64) (base : entryID) (last : Option entryID) (sn : Option SnapshotM)
  | applyAck (ents : List EntryM)

/-- The mode of a `RawNode`'s ghost state (2026-10-14, reconfiguration stage B7 part 2): static
(the voters fixed at `γ.reCfg`, conf-change entries data) or dynamic (the configuration changes
by applied conf entries: a decoder `dec` and an initial configuration `c0`; B5's
`ownRaftGhostR`). -/
inductive RNMode [GooseExts] where
  | static
  | dyn (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (h1 : CCGood c0)

/-- (D22 S-d3a, 2026-10-21) **A snapshot `Ready`'s loan**: the `Ready` handed out the snapshot `snap`
at `ptr` (`rd.Snapshot`, half of it: the queued acknowledgement shares the pointer,
`newStorageAppendRespMsg`) and the node's storage itself (`ownRaftLog_lend`, at the floor `fl`), and
the committed log up to the snapshot (`dlv`, `isCommitted`); the application gives both back with
`Advance` (`snapReceipt`), which steps the acknowledgement and hands the committed log over
(`RNState.delivered := dlv`). (2026-10-28, the conf-change decision switch) `decs`: decisions recorded
at which `dlv` folds to the snapshot's configuration (its certificate's), which `Advance` installs
(`RNMode.foldCfg`). -/
structure SnapLoan [GooseExts] where
  ptr : Loc
  snap : SnapshotM
  fl : w64
  dlv : List EntryM
  decs : DecMap

-- (2026-11-01, durability stage I-3/I-8) shared by the node API and `run`'s `Ready` payload
/-- The role after a `Ready` whose `SoftState` is `ss` (`nil`: unchanged; else its `RaftState`),
from the role `r` last reported. -/
def roleAfter [GooseExts] (r : StateType) (ss : Option (w64 × StateType)) : StateType :=
  (ss.map (·.2)).getD r

/-- **The durable state after a `Ready`** (candidate 12 §3): `S` with the batch applied -- the hard
state after it `h'` (`phsNext`), its snapshot, its entries `es`. -/
def readyDurable [GooseExts] (S : RaftState) (h' : HardStateM) (L : Option SnapLoan) (es : List EntryM) :
    RaftState :=
  S.next h'.Term' h'.Vote' h'.Commit' (L.map (·.snap)) es

/-- (2026-11-30, S0's RawNode staging) **A durable state a crash may leave while a `Ready`'s batch is
written** (the `RawNode` API's write points: `RawNode.Ready.form`'s crash law, the node API's
`CutOkAt`/`CrashOkTV` over `S`, the hard state after the `Ready` `h'`, its snapshot's loan `L` and its
entries `es`): the whole batch (`readyDurable`); a cut of landing point A (the `Ready` keeps the term
and the vote, its snapshot written iff it has one, part way through its entries: `RaftState.cutAt`;
2026-12-01, #66 T3, helper s: no log check, until then where `CutOk` allows); or a point that writes the `Ready`'s term and vote (#67's term-first order: with
its snapshot, if any, and part way through its entries, or nothing but the hard state:
`RaftState.cutAtTV`; 2026-12-01, #66 T3, helper tv: no log check, until then where `CutOk` allows), of every `Ready`, term changes included (2026-11-30, #66 tier 2; the node
API's `CrashOkTV`). -/
def ReadyCrashPt [GooseExts] (S : RaftState) (h' : HardStateM) (L : Option SnapLoan) (es : List EntryM)
    (D : RaftState) : Prop :=
  D = readyDurable S h' L es ∨
  (h'.Term' = S.term ∧ h'.Vote' = S.vote ∧
    ∃ k, (k = 0 ∨ k < es.length) ∧ D = S.cutAt (L.map (·.snap)) es k) ∨
  (∃ snap k, (snap = L.map (·.snap) ∨ (snap = none ∧ k = 0)) ∧ (k = 0 ∨ k < es.length) ∧
    D = S.cutAtTV h'.Term' h'.Vote' snap es k)

/-- What the application sees of a `RawNode` (2026-10-09). -/
structure RNState [GooseExts] where
  /-- The committed log handed out so far, from the start (as `isCommitted` takes it):
  every `Ready`'s `CommittedEntries`, in order, after the entries applied before the
  node was built. -/
  delivered : List EntryM
  /-- The entries `Ready` handed out (`Ready.Entries`) that the application must still
  append to the `Storage` (and give the receipt back: `ownRawNode_appended`). -/
  unpersisted : List EntryM
  /-- `rn.stepsOnAdvance`: what `Advance` will step. Opaque to clients, which only
  learn that it is empty (after `Advance`), as `Ready` requires. (Until 2026-10-10 a
  flag `advanceable` said whether `Advance` was proved for it: not for a queue with a
  self-addressed response, which no client could rule out.) -/
  steps : List Pending
  /-- The node's current term (2026-10-09). A client sees it (`Status`, `Ready`'s
  `HardState`); the specs need it because Go panics when a campaign wraps it
  (`Campaign`, `Tick`, `Advance`), and say how a step moves it. -/
  term : w64
  /-- The `Storage` the node reads (`Config.Storage`), constant (2026-10-10): the right
  to append `Ready` hands out (`appendRight`) and the receipt `ownRawNode_appended` takes
  back are for this storage. -/
  storage : Storage
  /-- (U8 v2, 2026-10-29) raft's ghost names for its storage (`LogState.sn`), constant: what the
  floor (`storFloor`) and the delivered terms' keys are of. -/
  sn : StorNames := {}
  /-- Lower bounds for `node.go` (2026-10-10): at most this many messages are queued
  (`NGhost.outlb`), ... -/
  outlb : Nat := 0
  /-- ... some unstable entry is still to be handed out (`NGhost.unst`), ... -/
  unst : Bool := false
  /-- ... and the commit index is at least this. A step keeps all three; `acceptReady`
  resets the first two. `node.go`'s `run` raises them when it abandons a computed `Ready`
  (`ownRawNodeReady_abandon`), so that, should `HasReady` later report nothing new, the
  abandoned `Ready` is known to hold nothing (`ownRawNodeIdle`). -/
  clb : w64 := W64 0
  /-- (2026-10-17, pre-vote on) the term ceiling (`NGhost.tc`): every message the node queues,
  and its term, are at most this. The node's budget covers it (`termLB`); the client raises it
  (`ownRawNode_raise_tc`) before a step that may send at a later term. -/
  tc : w64 := W64 0
  /-- The ghost state's mode (2026-10-14, reconfiguration stage B7 part 2), constant. -/
  mode : RNMode := .static
  /-- (antithesis parity B1, 2026-11-25) The node's `Config` flags the end relations read (`NodeK`:
  `PreVote`, `CheckQuorum`, `StepDownOnRemoval`), constant: `newRaft` copies them and nothing writes
  them. Only the RawNode scope reads it (`rnScopeAt` ties it to the raft state's flags); the start
  spec takes it from the `Config`. -/
  k : NodeK := {}
  /-- In the dynamic mode, the configuration in use (with the learner flags; `confchange`'s
  state) and its *configuration index*: the configuration is that of the committed log's
  first `capplied` entries -- every conf entry below has been applied with `ApplyConfChange`.
  Only `ApplyConfChange` (to the entry it applies, plus one) and `Advance` (to at most the
  committed log handed out, `delivered`, past no conf entry: A1) move them. Unconstrained in
  the static mode. -/
  cfg : CCState := ⟨CfgM.simple ∅ ∅, ∅⟩
  capplied : Nat := 0
  /-- (D19i part 1) The floor is raised past `applied` (`ownRawNode_raise_floor`): `node.go`
  raises it to `applying` when the application's `Advance` is handed over, and `Advance`, which
  follows at once, moves `applied` up to it and clears the flag. While it is set the node is not
  to campaign (`Campaign`, `Tick`, `Step` take it clear: `hasUnappliedConfChanges` reads from
  `applied + 1`). -/
  flw : Bool := false
  /-- (2026-10-20, D22 S-c) A snapshot may be pending: a `MsgSnap` was stepped (`RawNode.Step`),
  whose restore leaves the snapshot in the log (`unstable.snapshot`, `LogState.snap`) for a later
  `Ready` to hand out. Only `RawNode.Step` sets it; (D22 S-d3a, 2026-10-21) the next `Ready` clears
  it (`acceptReady`: it hands the snapshot out, `slent`). So: "a `MsgSnap` stepped since the last
  `Ready`" (a stale one sets it too). (Until S-d3a, `HasReady`, `readyWithoutAccept`, `Ready`,
  `Advance` and the floor's raise took it `false`, and nothing cleared it; S-d3a to S-d3b it gated
  the records of what the storage will hold, now `ackInv`'s.) -/
  psnap : Bool := false
  /-- (2026-12-04, raft boot-pending, `notes/raft-bootpend.md` session bp5) **Boot-pending**: the node
  restarted at a configuration view short of the bootstrap log (`rawNodeRestarted` at `bootPend`), its
  tracker (`cfg`) the bootstrap log's prefix while the ghost configuration is the cluster's. Cleared when
  the last bootstrap entry is applied (`ApplyConfChange`'s boot arm) or a snapshot's acknowledgement
  installs a configuration (`advRS`'s loan arm). While it is clear, the ghost configuration is `cfg`. -/
  bpend : Bool := false
  /-- (D22 S-d3a, 2026-10-21) The loan of the last `Ready`, if it handed out a snapshot
  (`SnapLoan`): from `acceptReady` to the `Advance` that takes the application's receipt back. -/
  slent : Option SnapLoan := none
  /-- (D22l, 2026-10-20) `prevHardSt`'s record: the hard state of the last accepted `Ready` that
  had a non-empty one (`phsNext`), the zero record until then (`NewRawNode` on an empty storage,
  whose `hardState()` is zero). Only `acceptReady` moves it. A `Ready` with a `nil` `HardState`
  is one at which the node's hard state is this one, so its witness (`readyWithoutAccept`'s
  `hsWit` of `phsNext rs.phs h`) is this one's: what `node.go`'s driver needs to read every
  batch's commit witness off the hard state it last recorded. -/
  phs : HardStateM := HardStateM.mk (W64 0) (W64 0) (W64 0)
  /-- (2026-11-01, durability stage I-3/I-8) the durable state the client entered last, as the
  driver recorded it (`NodeNames.dur`, `NodeDriverState.durable`), from which the next batch is
  cut (`readyCut`), and the role the last `Ready` reported (`NodeDriverState.role`). How
  `ownRawNode` relates them to the log and the soft state is stage II's (`ownRaftGhost_cut`'s
  `DurFull` premise; see the stage I-3 worklist). -/
  dur : RaftState := RaftState.init
  role : StateType := W64 0
  /-- (2026-11-01, durability stage II (k), fix C) the virtual maps of the batch the last `Ready`
  cut (`ownRawNodeReady_handout`, `ownRaftGhost_cut`): the self-addressed responses `acceptReady`
  queues for `Advance` have their facts behind these maps' fragments (`pendingRel`), which
  *enter* mints and `Advance` takes (`RawNode.Advance.spec`'s `durFrags γ id rs.bw`). -/
  bw : DurMaps := DurMaps.empty
  /-- (2026-11-01, durability stage II (m)) a lower bound of the node's hard state (`HsLe`, term
  and commit not below it, its vote kept at its term), which `ownRawNodeReady_abandon` raises to
  the abandoned `Ready`'s hard state and every step keeps: if `HasReady` later finds the hard state
  unchanged (`ownRawNodeIdle`), that `Ready`'s hard state was the node's (`ownRawNodeIdle_ready`). -/
  hlb : HardStateM := HardStateM.mk (W64 0) (W64 0) (W64 0)

end

section
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
variable [GooseExts]

def RNMode.isDyn : RNMode → Bool
  | .static => false
  | .dyn .. => true

/-- The entry `Propose` builds, `&pb.Entry{Data: data}`, as the model reads it (2026-10-16,
stage R5; D6: the data is its bytes; until then `propEntry data_sl`, the Goose value). -/
def propEntryM (d : List w8) : EntryM := ⟨W64 0, W64 0, W32 0, d⟩

/-- The scalars of the message `Propose`, `confChangeToMsg` and `node.Propose` build,
`pb.Message{Type: MsgProp, ...}` (2026-10-16, stage R5; until then `propMsg esl`, the Goose
value with its entries' slice). `Propose`/`node.run` set `From` to the node's id. (Here since
2026-10-29, from `InvRawnode.lean`.) -/
def propMsgM : MessageM := { (zero_val MessageM) with Type' := MsgProp }

/-- The entry `confChangeToMsg` builds for the conf change `o` marshalled as `bs`:
`pb.Entry{Type: typ, Data: data}` (2026-10-16, stage R5; R4 dropped the value builder
`ccEntry`). -/
def ccEntryM (o : Option ConfChangeIM) (bs : List w8) : EntryM := ⟨W64 0, W64 0, confChangeEntryType o, bs⟩

/-- No conf entry in a range of a prefix is none in the longer log. -/
theorem NoConfIn_prefix {D F : List EntryM} {lo hi : Nat} (hp : D <+: F)
    (hhi : hi ≤ D.length) (h : NoConfIn D lo hi) : NoConfIn F lo hi := by
  intro k e hk1 hk2 he
  apply h k e hk1 hk2
  obtain ⟨t, rfl⟩ := hp
  rw [List.getElem?_append_left (by omega)] at he
  exact he

-- (raft-final phase 1, 2026-10-29, U7: the design's A7) `netStepTypes`, `UnstampedType`, `NetMsgOk`
-- and their lemmas moved to the internal `NetMsgOk.lean`: `stepIn_intro` no longer mentions
-- `NetMsgOk`, so no client proves it.

/-- `DynCCPre` (below) on its components (2026-10-15, stage N): the committed log handed out
`D`, the configuration index `ca` and configuration `cfg`, and the change as `AsV2` makes it
(`op`); what `node.go`'s `confc` arm checks against the run loop's `RawNode` from what the
driver knows. (D43 M3, 2026-10-25) The change `op` applied need not be the decoder's `op'`, only
have its effect on `cfg` (`ccStepB`): the ghost step folds `op'`, the code applies `op`, both
giving `cs'` (etcd hands raft a failed validation's change with `NodeId` `0`, a no-op, in place
of the entry's `AddNode` of a member, also a no-op). (2026-10-28, the decision switch) The conf
entries between the view and `k` rejected by the decoder (skipped; until then none, `NoConfIn`);
(2026-11-24, option D of `notes/raft-restart-confpoint.md`) the view's configuration kept from the view
to `k` (`CfgKeep`: the entries passed need not be skipped, only leave the configuration as it was). -/
def DynCCPreOp (dec : CCDec) (D : List EntryM) (ca : Nat) (cfg : CCState) (op : CCOp)
    (k : Nat) (e : EntryM) (cs' : CCState) : Prop :=
  ca ≤ k ∧ k < D.length ∧ D[k]? = some e ∧ IsConfEnt e ∧
  CfgKeep dec D ca k cfg ∧ (∃ op', dec (D.take k) e = some (.apply op') ∧ ccStepB op' cfg = some cs') ∧
  ccStepB op cfg = some cs'

/-- (2026-10-28, the decision switch) More decisions keep the premise. -/
theorem DynCCPreOp.mono_dec {d d' : CCDec} (h : DecLe d d') {D : List EntryM} {ca : Nat}
    {cfg : CCState} {op : CCOp} {k : Nat} {e : EntryM} {cs' : CCState}
    (H : DynCCPreOp d D ca cfg op k e cs') : DynCCPreOp d' D ca cfg op k e cs' := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨op', hd, hs⟩, h6⟩ := H
  exact ⟨h1, h2, h3, h4, h5.mono_dec h, ⟨op', h _ _ _ hd, hs⟩, h6⟩

end

section
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (2026-10-21, D22 S-r) **A `MsgSnap`'s data certificate**: the snapshot it carries has the data
the cluster admits at its index (`snapDataOk`). Vacuous for every other message. What a `Ready`
says of the messages it hands out (`isRaftMsg`), and what `node.Step` takes of one from the
network (`netP`). -/
def msgDat (γ : RaftNames) (st : MsgSt) : IProp GF :=
  iprop(□ (∀ sv : SnapshotM, ⌜st.msg.Type' = MsgSnap ∧ st.snap = some sv⌝ -∗
    snapDataOk γ sv.Metadata'.Index' sv.Data'))

instance msgDat_pers (γ : RaftNames) (st : MsgSt) : Persistent (msgDat (GF := GF) γ st) := by
  unfold msgDat; infer_instance

/-- A message `Ready` hands to the application to send: what it contributes to the
protocol's messages (`msgAbs`: nothing, for a type the protocol does not describe) was
legitimately sent (`isMessage`). (2026-10-16, stage R5: on the message's state; `msgAbs` is
pure.) (2026-10-19, D21 M3) In the cluster's no-snapshot mode no `MsgSnap`; (D21 M2r, D21g (A))
and what the receiver's `NetMsgOk` needs of it (`SentMsgOk`, `NetMsgOk.of_sent`): its type, a
nonzero sender other than its destination, its term stamped (no `MsgTimeoutNow`, no
`MsgTransferLeader`: leader transfer is off). (2026-10-19, D22 S-a) The latter in the no-transfer
mode (`RaftNames.reNoXfer`) and the no-snapshot one, which until then were one; (2026-10-20, D22
S-c) in the no-transfer mode alone: its types exclude the transfer messages (admitting a leader's
`MsgSnap`), and its stamped terms are past `0`, which the mode's bootstrap log gives
(`NGhost.bt`, `XfOk`; until S-c the no-snapshot mode's). (2026-10-20, D22 S-b′3) Certified
(`isMessageC`): a `MsgSnap` carries its snapshot's configuration certificate (`raftSnapCert`),
which the `Ready` took from the storage's registry (`qSrc`, `certLink`). (2026-10-21, D22 S-r)
And its snapshot's data certificate (`msgDat`), from the same registry. (2026-10-22, D38a) In every
mode, no responses, and a `MsgApp` from the node `id` that sent it (`AppFrom`; `XfOk`), so that a
transport can marshal it (`MsgMarshals`) and the msgappv2 codec carry it. (raft-final, 2026-10-29,
U7: the design's §2.5) In every cluster the shape raft sends (`SentMsgShape`, `XfOk`; its last clause
the old "no responses"), and a stamped transfer request's witness that its destination leads its
term (from the sender's `xfW`), which the receiver's `raft.Step` takes; until then the modes'
clauses, no `MsgSnap` in the no-snapshot mode and `SentMsgOk` in the no-transfer mode. -/
def isRaftMsg (γ : RaftNames) (id : w64) (st : MsgSt) : IProp GF :=
  iprop(⌜SentMsgShape st⌝ ∗
    (∃ a, ⌜msgAbs st a⌝ ∗ [∗list] x ∈ a.toList, isMessageC γ x) ∗
    msgDat γ st ∗ ⌜replicationFrom id st⌝ ∗
    □ (⌜st.msg.Type' = MsgTransferLeader ∧ st.msg.Term' ≠ W64 0⌝ -∗
      isLeader γ st.msg.To' st.msg.Term') ∗
    -- (restart S7.3, 2026-11-14) a `MsgSnap` not to its sender (`send`'s panic)
    ⌜SnapNotSelf id st⌝ ∗
    -- (auth-lease S4, 2026-11-16) none in the cluster's no-snapshot mode (`RaftNames.reNoSnap`;
    -- the sender's outbox holds none there, `LogNsOk`, `NsLink`)
    ⌜γ.reNoSnap = true → st.msg.Type' ≠ MsgSnap⌝ ∗
    -- (antithesis parity B1, 2026-11-26, option (b)) a `MsgTimeoutNow`'s destination acknowledged an
    -- index past `0` at its term (durable, `isAcked`; from the sender's `xtW`): the receiver reads the
    -- message's term as at most its own durable term (the Antithesis harness's `isAcked_term_le`)
    □ (⌜st.msg.Type' = MsgTimeoutNow⌝ -∗
      ∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked γ st.msg.To' st.msg.Term' i) ∗
    -- (2026-12-01, #66 T2 phase 4b) F3 of its abstraction (`msgF3`): a `MsgApp`'s entries, a
    -- `MsgSnap`'s snapshot, of its term, or its destination's acknowledgement of the term entered
    -- (`ackFrag`; from the sender's outbox clause `MsgF3Q` and its `akW`); `True` for every other
    -- message. What the receiver's `raft.Step` takes (`"#Hf3"`) for the volatile witness of the log it
    -- accepts (`durWit_accept`, `durWit_restore`)
    □ (∀ a, ⌜msgAbs st (some a)⌝ -∗ msgF3 γ a))

instance isRaftMsg_pers (γ : RaftNames) (id : w64) (st : MsgSt) :
    Persistent (isRaftMsg (GF := GF) γ id st) := by
  unfold isRaftMsg; infer_instance

/-- (2026-12-01, #66 T2 phase 4b) A message's F3, out of `isRaftMsg` (its last conjunct). -/
theorem isRaftMsg_f3 (γ : RaftNames) (id : w64) (st : MsgSt) :
    isRaftMsg (GF := GF) γ id st ⊢ □ (∀ a, ⌜msgAbs st (some a)⌝ -∗ msgF3 γ a) := by
  unfold isRaftMsg
  iintro ⟨-, -, -, -, -, -, -, -, #H⟩
  iexact H

/-- (T2 phase 4b) The type `mtypeOf` reads as an append request. -/
theorem mtypeOf_eq_app_of (t : w32) (h : mtypeOf t = some .app) : t = MsgApp := by
  have h3 : uint.Z t = 3 := by
    unfold mtypeOf at h
    split at h <;> first | (cases h; done) | assumption | (simp at h)
  show t = W32 3
  word

/-- (T2 phase 4b) ... as a snapshot. -/
theorem mtypeOf_eq_snap_of (t : w32) (h : mtypeOf t = some .snap) : t = MsgSnap := by
  have h7 : uint.Z t = 7 := by
    unfold mtypeOf at h
    split at h <;> first | (cases h; done) | assumption | (simp at h)
  show t = W32 7
  word

/-- (T2 phase 4b) **F3 of a message neither an append request nor a snapshot**: its abstraction's
`msgF3` is `True`. What a step of a local message (a proposal, a tick's, an acknowledgement) passes as
`raft.Step`'s `"#Hf3"`. -/
theorem msgF3s_of_ne (γ : RaftNames) (st : MsgSt) (h1 : st.msg.Type' ≠ MsgApp)
    (h2 : st.msg.Type' ≠ MsgSnap) :
    ⊢ □ (∀ a, ⌜msgAbs st (some a)⌝ -∗ msgF3 (GF := GF) γ a) := by
  iintro !> %a %Ha
  iapply msgF3_of_ne γ a
  rcases Ha with ⟨-, h⟩ | ⟨ty, Hty, Hne, h⟩ | ⟨sv, Hty, -, -⟩
  · cases h
  · cases h
    refine ⟨fun e => h1 (mtypeOf_eq_app_of _ (by rw [Hty]; exact congrArg some e)), fun e => Hne e⟩
  · exact absurd (mtypeOf_eq_snap_of _ Hty) h2

/-- (T2 phase 4b) F3 of a `MsgSnap`'s abstraction. -/
theorem msgF3_absSnap (γ : RaftNames) (m : MessageM) (sv : SnapshotM) (vs : CSLists) :
    msgF3 (GF := GF) γ (absSnap m sv vs) =
      iprop(⌜uint.Z m.Term' ≤ uint.Z sv.Metadata'.Term'⌝ ∨ ∃ i, ackFrag γ m.To' m.Term' i) := rfl

/-- (T2 phase 4b) F3 of a `MsgApp`'s abstraction. -/
theorem msgF3_absApp (γ : RaftNames) (m : MessageM) (ents : List EntryM) (ctx : List w8) :
    msgF3 (GF := GF) γ (absMsg .app m ents ctx) =
      iprop(⌜∀ e ∈ ents, e.Term' = m.Term'⌝ ∨ ∃ i, ackFrag γ m.To' m.Term' i) := rfl

/-- (D22 S-r) A message's data certificate, out of `isRaftMsg`. -/
theorem isRaftMsg_dat (γ : RaftNames) (id : w64) (st : MsgSt) :
    isRaftMsg (GF := GF) γ id st ⊢ msgDat γ st := by
  unfold isRaftMsg
  iintro ⟨-, -, #H, -, -, -⟩
  iexact H

/-- (restart S7.3, 2026-11-14; `notes/restart-s7-p2a.md`) **A `MsgSnap`'s destination: not its
sender, and tracked**: to an id other than the sender's `id` (`SnapNotSelf`), and, **in raft's dynamic
mode only**, a voter or learner of a committed log's configuration (`snapDstOk`, the sender's
tracker's when it sent it: raft sends a `MsgSnap` only to a peer of its progress map); in the static
mode nothing beyond `To ≠ id` (the tracked bound is `isMessage`'s own clause). Clients use it in
`InvNodeRule.snapTo_confAt`'s form. What a `Ready` says of each message it hands out
(`readyRest`), before the batch is durable: it reads only the committed log and the sender's
configuration at the step, never the node's unsynced state; and what `isRaftMsg` says
(`isRaftMsg_snapTo`). -/
def snapToOk (γ : RaftNames) (id : w64) (st : MsgSt) : IProp GF :=
  iprop(□ (⌜st.msg.Type' = MsgSnap⌝ -∗ ⌜st.msg.To' ≠ id⌝ ∗ snapDstOk γ st.msg.To'))

instance snapToOk_pers (γ : RaftNames) (id : w64) (st : MsgSt) :
    Persistent (snapToOk (GF := GF) γ id st) := by
  unfold snapToOk; infer_instance

/-- The sender recorded in the snapshot message is leader of its term. -/
theorem isRaftMsg_snapshotLeader (γ : RaftNames) (id : w64) (st : MsgSt)
    (ht : st.msg.Type' = MsgSnap) :
    isRaftMsg (GF := GF) γ id st ⊢ isLeader γ st.msg.From' st.msg.Term' := by
  unfold isRaftMsg
  iintro ⟨-, ⟨%a, %Ha, #Hx⟩, -⟩
  rcases Ha with ⟨Hn, -⟩ | ⟨ty, Hty, Hne, -⟩ | ⟨sv, -, -, rfl⟩
  · rw [ht, mtypeOf_MsgSnap] at Hn; cases Hn
  · rw [ht, mtypeOf_MsgSnap] at Hty; cases Hty; exact absurd rfl Hne
  · simp only [Option.toList_some]
    ihave #Hm := (BigSepL.bigSepL_singleton (Φ := fun _ x => isMessageC (GF := GF) γ x)).1 $$ Hx
    ihave #Hp := isMessageC_isMessage γ _ $$ Hm
    ihave #Hleader := isMessage_snapshotLeader γ (absSnap st.msg sv sv.Metadata'.ConfState'.lists) rfl $$ Hp
    iExactEq Hleader; rfl

/-- (restart S7.3) **A sent message's `MsgSnap` facts** (`snapToOk`), out of `isRaftMsg`: the
abstraction of a `MsgSnap` is `absSnap`, whose destination is the message's `To`. -/
theorem isRaftMsg_snapTo (γ : RaftNames) (id : w64) (st : MsgSt) :
    isRaftMsg (GF := GF) γ id st ⊢ snapToOk γ id st := by
  unfold isRaftMsg snapToOk
  iintro ⟨-, ⟨%a, %Ha, #Hx⟩, -, -, -, %Hns, -⟩
  iintro !> %Hty
  isplitr
  · ipureintro; exact Hns Hty
  rcases Ha with ⟨Hn, -⟩ | ⟨ty', Hty', Hne, -⟩ | ⟨sv, -, -, rfl⟩
  · rw [Hty, mtypeOf_MsgSnap] at Hn; cases Hn
  · rw [Hty, mtypeOf_MsgSnap] at Hty'; cases Hty'; exact absurd rfl Hne
  · simp only [Option.toList_some]
    ihave #Hm := (BigSepL.bigSepL_singleton (Φ := fun _ x => isMessageC (GF := GF) γ x)).1 $$ Hx
    ihave #Hm' := isMessageC_isMessage γ _ $$ Hm
    ihave #Hd := isMessage_snapDst γ (absSnap st.msg sv sv.Metadata'.ConfState'.lists) rfl $$ Hm'
    iExactEq Hd; rfl

end

-- from Proof/go_etcd_io/raft/v3/InvRawnodeReady.lean
section
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
variable [GooseExts]

/-- A response type: what `send` queues in `msgsAfterAppend` (`AAMsgOk`). -/
def RespType (t : w32) : Prop := t = MsgAppResp ∨ t = MsgVoteResp ∨ t = MsgPreVoteResp

instance (t : w32) : Decidable (RespType t) := by unfold RespType; infer_instance

/-- The fraction at which a `Ready` hands a message out (see the file header): half of a
response (`acceptReady` reads the other half's `To`), the whole of any other. -/
def readyDq (st : MsgSt) : DFrac :=
  if RespType st.msg.Type' then DFrac.own (1 : Qp).half else DFrac.own 1

end

section
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem mtypeOf_MsgReadIndex : mtypeOf MsgReadIndex = some .readIndex := rfl

/-- A message's tickets: a proposal's entries'. -/
def stTks (γ : RaftNames) (st : MsgSt) : IProp GF :=
  if st.msg.Type' = MsgProp then iprop([∗list] e ∈ st.ents, entTk γ e) else iprop(emp)

/-- (2026-10-29, S1) In a `dup` cluster a proposal's tickets are persistent (`propTk_persist`).
(#44, antithesis forwarding: moved here from `InvApiView.lean`'s `entTks_persist_impl`, for
`stTks_persist`.) -/
theorem entTks_persist (γ : RaftNames) (h : γ.dup = true) :
    ∀ es : List EntryM, ([∗list] e ∈ es, entTk (GF := GF) γ e) ⊢ □ [∗list] e ∈ es, entTk γ e
  | [] => by
    iintro -
    imodintro
    iapply (BigSepL.bigSepL_nil (Φ := fun _ e => entTk (GF := GF) γ e)).2
    iempintro
  | e :: es => by
    iintro H
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => entTk (GF := GF) γ e)).1 $$ H with ⟨He, Hs⟩
    ihave #Hs := entTks_persist γ h es $$ Hs
    ihave He : □ entTk (GF := GF) γ e $$ [He]
    · unfold entTk
      split
      · iclear He; imodintro; iempintro
      · iapply propTk_persist γ _ h $$ He
    icases He with #He
    imodintro
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => entTk (GF := GF) γ e)).2
    iframe He Hs

/-- (#44, antithesis forwarding) **In a `dup` cluster a message's tickets are persistent**
(`propTk_persist`): a network may step every copy of a forwarded proposal. -/
theorem stTks_persist (γ : RaftNames) (st : MsgSt) (h : γ.dup = true) :
    stTks (GF := GF) γ st ⊢ □ stTks γ st := by
  unfold stTks
  split
  · exact entTks_persist γ h st.ents
  · iintro -; imodintro; iempintro


end

section anonHeap534
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A `Ready`'s `SoftState` as the application reads it (2026-10-16, stage R7a, D10): `nil`, or a
`*SoftState` whose `Lead` and `RaftState` are read-only (raft never writes a `SoftState` after
`r.softState()` allocates it: `readyWithoutAccept` hands it out and `acceptReady` keeps it as
`prevSoftSt`). The server's `softStateIs` has this form, so it can be defined over it. -/
def softStateRO (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ (lead : w64) (rs : StateType),
    structFieldRef SoftState go!"Lead" p ↦□ lead ∗ structFieldRef SoftState go!"RaftState" p ↦□ rs)




end anonHeap534

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap560
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance softStateRO_persistent (p : Loc) : Persistent (softStateRO (GF := GF) p) := by
  unfold softStateRO; infer_instance




end anonHeap560

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap549
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-01, durability stage I-3) **A `Ready`'s `SoftState` is `ss`**: `nil` (`none`), or a
`*SoftState` whose `Lead` and `RaftState` are `ss`'s, read-only: what the receive's `roleAfter`
reads. -/
def softStateIs (p : Loc) : Option (w64 × StateType) → IProp GF
  | none => iprop(⌜p = null⌝)
  | some (lead, rs) => iprop(⌜p ≠ null⌝ ∗ structFieldRef SoftState go!"Lead" p ↦□ lead ∗
      structFieldRef SoftState go!"RaftState" p ↦□ rs)




end anonHeap549

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap591
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance softStateIs_persistent (p : Loc) (ss : Option (w64 × StateType)) :
    Persistent (softStateIs (GF := GF) p ss) := by
  cases ss with
  | none => unfold softStateIs; infer_instance
  | some x => obtain ⟨a, b⟩ := x; unfold softStateIs; infer_instance




end anonHeap591

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap599
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A soft state at a value is read-only (`softStateRO`). -/
theorem softStateIs_RO (p : Loc) (ss : Option (w64 × StateType)) :
    softStateIs (GF := GF) p ss ⊢ softStateRO p := by
  unfold softStateRO
  cases ss with
  | none => unfold softStateIs; iintro %H; ileft; ipureintro; exact H
  | some x =>
    obtain ⟨lead, rs⟩ := x
    unfold softStateIs
    iintro ⟨-, #H1, #H2⟩
    iright; iexists lead, rs; iframe H1 H2




end anonHeap599

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap613
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-01, durability stage II (m), kvdurable's G21) **A soft state is a non-`nil` pointer.** -/
theorem softStateIs_ne_null (p : Loc) (x : w64 × StateType) :
    softStateIs (GF := GF) p (some x) ⊢ ⌜p ≠ null⌝ := by
  obtain ⟨lead, rs⟩ := x
  unfold softStateIs
  iintro ⟨%H, -⟩; ipureintro; exact H




end anonHeap613

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap590
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (U8 v2, 2026-10-29; until then the right to append, or with a snapshot the storage itself and
its certificate in the storage's registry) **What a `Ready` hands the application for the storage**
(the frozen design's §3): without a snapshot, the right to write its batch `es` (`appendRight`: the
log from the batch's first index on, with the end; nothing for no entries); with a snapshot (its
loan `l`), every range above raft's frozen prefix, from an index at most the snapshot's, with the
end, and the right to install it (`storGiven`, the API's `snapGiven`). -/
def readyOut (st : Storage) (sn : StorNames) (es : List EntryM) : Option SnapLoan → IProp GF
  | none => appendRight st es
  | some l => iprop((∃ (k : Nat) (old : List EntryM), ⌜k ≤ uint.nat l.snap.Metadata'.Index'⌝ ∗
      storLog st k (DFrac.own 1) old ∗ storEnd st (k + old.length)) ∗
      storGiven sn (uint.nat l.snap.Metadata'.Index'))




end anonHeap590

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap604
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (U8 v2, 2026-10-29) **A `Ready`'s committed entries `ce` below its batch, frozen** (the frozen
design's §3, `ceBelow`): after the `n` entries delivered before, the first `m` of `ce` -- all of them,
or those below the batch's first index -- frozen. -/
def ceFrozen (st : Storage) (n : Nat) (ce es : List EntryM) : IProp GF :=
  iprop(∃ m : Nat, storLog st (n + 1) DFrac.discard (ce.take m) ∗
    ⌜m = ce.length ∨ ∃ e0, es.head? = some e0 ∧ n + 1 + m = uint.nat e0.Index'⌝)




end anonHeap604

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap677
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance ceFrozen_pers (st : Storage) (n : Nat) (ce es : List EntryM) :
    Persistent (ceFrozen (GF := GF) st n ce es) := by
  unfold ceFrozen; infer_instance




end anonHeap677

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap619
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (U8 v2, 2026-10-29; until then the storage at the snapshot, with its floor, lists and data)
**The application's receipt of a snapshot `Ready`'s loan**, which `Advance` takes (§3): the half of
the snapshot it was handed, and the storage compacted at the snapshot, its dummy there of the
snapshot's term, frozen, and the entries `es` the `Ready` handed out after it, owned, with the end:
what `MemoryStorage.ApplySnapshot` then `Append` give. -/
def snapReceipt (st : Storage) (l : SnapLoan) (es : List EntryM) : IProp GF :=
  iprop(ownSnapM l.ptr (DFrac.own (1 : Qp).half) l.snap ∗
    storCompacted st (uint.nat l.snap.Metadata'.Index') ∗
    (∃ e : EntryM, ⌜e.Term' = l.snap.Metadata'.Term'⌝ ∗
      storLog st (uint.nat l.snap.Metadata'.Index') DFrac.discard [e]) ∗
    storLog st (uint.nat l.snap.Metadata'.Index' + 1) (DFrac.own 1) es ∗
    storEnd st (uint.nat l.snap.Metadata'.Index' + 1 + es.length))




end anonHeap619

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap634
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (U8 v2, 2026-10-29) The driver's receipt at `Advance` for the `Ready`'s storage hand-out (§3):
its batch `es` back (`appendReceipt`), as a frozen prefix `a` within the committed log delivered
(`n` entries) and an owned rest, or after a snapshot `Ready` the snapshot's receipt. -/
def advReceipt (st : Storage) (n : Nat) (es : List EntryM) : Option SnapLoan → IProp GF
  | none => iprop(∃ a : List EntryM, appendReceipt st es a ∗
      ⌜a ≠ [] → ∀ e0, es.head? = some e0 → uint.nat e0.Index' - 1 + a.length ≤ n⌝)
  | some l => snapReceipt st l es



end anonHeap634

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- The indices a `Ready` hands out are within the node's log at hand-out time (2026-10-18, D19b
stage 5): its last index `L` has a record (`lastRec`, whose time receipt bounds it,
`lastRec_receipt`), the entries to append end at most at `L`, the committed log handed out is
at most `L` long. -/
def readyIdx (γr : RaftNames) (d ce es : List EntryM) : IProp GF :=
  iprop(∃ L : Int, lastRec γr L ∗ ⌜L < 2 ^ 64 ∧
    (∀ e0, es.head? = some e0 → uint.Z e0.Index' + (es.length : Int) ≤ L + 1) ∧
    ((d ++ ce).length : Int) ≤ L⌝)

instance readyIdx_persistent (γr : RaftNames) (d ce es : List EntryM) :
    Persistent (readyIdx (GF := GF) γr d ce es) := by
  unfold readyIdx; infer_instance

end

-- from Proof/go_etcd_io/raft/v3/InvBoot.lean
section
open Iris Iris.BI go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]


end

section anonHeap666
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The `Context` bytes of the peers `pv`, read-only: `ctxs[k]` behind `pv[k].Context`, and an
empty context the `nil` slice. (2026-11-24, tracecheck non-vacuity: `Context` is a proto2 `bytes`
field, present iff the slice is not `nil`, so an empty context's bytes in `proto.Marshal`'s output
depend on which slice it is; `ctxs[k] = []` stands for the absent field, which is what a
`Peer{ID: id}` carries. Until then empty contexts were excluded instead, by `bootMarshal`'s
`⌜∀ c ∈ ctxs, c ≠ []⌝`, which made the trace check's premise, at `[[], [], []]`, false.) -/
def peersCtx (pv : List Peer) (ctxs : List (List w8)) : IProp GF :=
  iprop([∗list] p;ctx ∈ pv;ctxs, p.Context' ↦*□ ctx ∗ ⌜ctx = [] → p.Context' = slice.nil⌝)




end anonHeap666

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap784
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance peersCtx_persistent (pv : List Peer) (ctxs : List (List w8)) :
    Persistent (peersCtx (GF := GF) pv ctxs) := by
  unfold peersCtx; infer_instance




end anonHeap784

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap678
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The `k`-th peer's conf change as raft's `Bootstrap` builds it** (premise fixes 1, 2026-11-10):
`&pb.ConfChange{Type: AddNode.Enum(), NodeId: new(id), Context: ctx}` at `p`, at `dq`: its `Type`
and `NodeId` cells set (non-`nil`) to `m.type` and `m.nodeId`, its `Id` unset (`nil`), its
`Context` holding `m.context`, `nil` (absent) when `m.context` is empty, no unknown fields. Unlike
`ownConfChange`, which forgets which fields are set and the unknown fields, it fixes everything
`proto.Marshal`'s bytes depend on. (2026-11-24) The `nil` for an empty context: `Context` is a
proto2 `bytes` field, so an empty non-`nil` slice is marshalled as present (`0x22 0x00`) and a
`nil` one not at all (see `peersCtx`). -/
def bootConfChange (p : Loc) (dq : DFrac) (m : ConfChangeM) : IProp GF :=
  iprop(∃ (pt pn : Loc) (cs : GoSlice),
    ⌜p ≠ null ∧ pt ≠ null ∧ pn ≠ null ∧ (m.context = [] → cs = slice.nil)⌝ ∗
    p.[raftpb.ConfChange, go!"Type"] ↦{dq} pt ∗ pt ↦□ m.type ∗
    p.[raftpb.ConfChange, go!"NodeId"] ↦{dq} pn ∗ pn ↦□ m.nodeId ∗
    p.[raftpb.ConfChange, go!"Id"] ↦{dq} (null : Loc) ∗
    p.[raftpb.ConfChange, go!"Context"] ↦{dq} cs ∗ cs ↦*□ m.context ∗
    pbMsg raftpb.ConfChange p [])

end anonHeap678

section anonHeap694
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-noax: `raftpb.MarshalConfChangeV1`, which returns no error, in place of `proto.Marshal`)
`proto.Marshal` of the `k`-th peer's conf change returns the bytes of the `k`-th boot entry
(see the file header): for the `*pb.ConfChange` raft's `Bootstrap` builds at `p` (`bootConfChange`:
`Type = AddNode` and `NodeId = ps[k]` set, `Id` unset, `Context = ctxs[k]`, no unknown fields), the
call returns a fresh slice holding `e.Data'` for `bootLog[k] = e`, with a `nil` error, and gives the
message back. An empty context is the absent field (`bootConfChange`: its slice `nil`). Persistent (one call per peer). (Premise fixes 1, 2026-11-10:
until then stated over every `ownConfChange p dq m` with these fields, which also covers `Id`
set to `0`, `Type` unset and unknown fields, which Go marshals to other bytes: the premise attack,
`examples/premisefix/confchange`, `TestBootBytesDependOnPresence`; so no faithful `proto.Marshal`
met it and every closed theorem assuming it held vacuously.) (2026-11-24, tracecheck non-vacuity:
until then also `⌜∀ c ∈ ctxs, c ≠ []⌝`, since an empty context's bytes depend on whether its slice is
`nil`; the trace check's peers have no context, so its premise `bootMarshal _ [[], [], []] _` was
false and `raft_tracecheck_safe`/`_robust` held vacuously. Now `bootConfChange` and `peersCtx` fix
an empty context's slice to `nil`, the bytes Go computes for a `Peer{ID: id}`.) -/
def bootMarshal (ps : List w64) (ctxs : List (List w8)) (bootLog : List EntryM) : IProp GF :=
  iprop(□ ∀ (k : Nat) (p : Loc) (dq : DFrac) (m : ConfChangeM) (e : EntryM)
    (_ : ps[k]? = some m.nodeId ∧ ctxs[k]? = some m.context ∧ bootLog[k]? = some e ∧
      m.type = W32 0 ∧ m.id = W64 0) (Φ : val → IProp GF),
    bootConfChange p dq m -∗
    (∀ (d : GoSlice), bootConfChange p dq m -∗ d ↦* e.Data' -∗ Φ #d) -∗
    WP (App (Val #(functions go_etcd_io.raft.v3.raftpb.MarshalConfChangeV1 [])) (Val #p)) {{ Φ }})




end anonHeap694

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap859
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance bootMarshal_persistent (ps : List w64) (ctxs : List (List w8)) (bootLog : List EntryM) :
    Persistent (bootMarshal (GF := GF) ps ctxs bootLog) := by
  unfold bootMarshal; infer_instance




end anonHeap859

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end

section anonHeap721
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A freshly allocated `*pb.ConfChange` (hidden fields zero, `Id` unset) with its `Type` and
`NodeId` cells set, an empty context `nil`: the conf change `Bootstrap` marshals
(`bootConfChange`). -/
theorem bootConfChange_of_struct (p : Loc) (v : raftpb.ConfChange) (m : ConfChangeM) (E : CoPset)
    (Hu : v.unknownFields' = slice.nil) (Hi : v.Id' = null)
    (Hc : m.context = [] → v.Context' = slice.nil) :
    (p ↦ v ∗ v.Type' ↦□ m.type ∗ v.NodeId' ↦□ m.nodeId ∗ v.Context' ↦*□ m.context : IProp GF) ⊢
      |={E}=> bootConfChange p (DFrac.own 1) m := by
  iintro ⟨Hp, #cT, #cN, #Hcs⟩
  ihave %Hnn := typedPointsto_not_null $$ Hp
  ihave %HnT := typedPointsto_not_null $$ cT
  ihave %HnN := typedPointsto_not_null $$ cN
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨state, Ty, NodeId, Context, Id, unknownFields, sizeCache, -⟩
  rw [Hu]
  rw [Hi]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.ConfChange p v.state' v.sizeCache' slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imodintro
  iunfold bootConfChange
  iexists v.Type', v.NodeId', v.Context'
  isplitr
  · ipureintro; exact ⟨Hnn, HnT, HnN, Hc⟩
  iframe
  iframe cT cN Hcs Hpb



end anonHeap721

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable [CrashGS GF] in
/-- (2026-10-25, T-M M2a) The ghost state a member of a new cluster starts `Bootstrap` with, in the
mode `md` (as `rnInit` for `RestartNode`): statically the bootstrap state `bootPState bootLog`
(`ownRaftGhost_alloc_boot`); dynamically the dynamic model's `rboot c0 bootLog`
(`raft_dyn_alloc_boot`: configuration index `0`), the initial configuration `c0` the peers' `V`,
with no learner. -/
def bootInit (γ : RaftNames) (md : RNMode) (id : w64) (V : GSet w64) (bootLog : List EntryM) :
    IProp GF :=
  match md with
  | .static => iprop(ownRaftGhost γ id (bootPState bootLog) ∗
      cview γ id CrashNames.d (1 : Qp).half RaftState.init)
  | .dyn dec c0 h0 _ => iprop(⌜γ.dyn = some (DynCfg.ofFold dec c0 h0) ∧ c0 = cfgState V ∅⌝ ∗
      ownRaftGhostR γ dec c0 id (rboot c0 bootLog) ∗
      cview γ id CrashNames.d (1 : Qp).half RaftState.init)

end

-- from Spec/go_etcd_io/raft/v3/newRaft.lean
section
open Iris Iris.BI go_etcd_io.raft.v3
variable [GooseExts]

def HsEmpty (hs : HardStateM) : Prop :=
  hs.Term' = W64 0 ∧ hs.Vote' = W64 0 ∧ hs.Commit' = W64 0

end

-- from Spec/go_etcd_io/raft/v3/Config__validate.lean
section
open Iris Iris.BI go_etcd_io.raft.v3
variable [GooseExts]

/-- What `Config.validate` checks, as a proposition over the `Config`. Each conjunct is
exactly the condition Go tests before one of its `return errors.New(...)`s, except
`Logger ≠ nil`: Go substitutes the package default logger (`getLogger`) for a nil one,
and taking the logger as given keeps the default logger out of the trust base. -/
def ConfigValid (cv : Config) : Prop :=
  cv.ID' ≠ W64 0 ∧
  cv.ID' ≠ W64 18446744073709551615 ∧
  cv.ID' ≠ W64 18446744073709551614 ∧
  (0 < sint.Z cv.HeartbeatTick' ∧ sint.Z cv.HeartbeatTick' < sint.Z cv.ElectionTick') ∧
  cv.Storage' ≠ interface.nil ∧
  0 < sint.Z cv.MaxInflightMsgs' ∧
  (cv.MaxInflightBytes' = W64 0 ∨ uint.Z cv.MaxSizePerMsg' ≤ uint.Z cv.MaxInflightBytes') ∧
  cv.Logger' ≠ interface.nil ∧
  (cv.ReadOnlyOption' = W64 0 ∨ cv.CheckQuorum' = true)

end

-- from Spec/go_etcd_io/raft/v3/NewRawNode.lean
section
open Iris Iris.BI go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

variable [CrashGS GF] in
/-- The ghost state a fresh node starts from, in the mode `md` (2026-10-14, reconfiguration stage
B7 part 2): statically the protocol's initial state (`ownRaftGhost_alloc`); dynamically the
dynamic model's (`raft_dyn_alloc`, at `rinit c0`), the initial configuration `c0` the voters `V`
of the persisted `ConfState`, with no learner. -/
def rnInit (γ : RaftNames) (md : RNMode) (id : w64) (V : GSet w64) : IProp GF :=
  match md with
  | .static => ownRaftGhost γ id initPState
  | .dyn dec c0 h0 _ => iprop(⌜γ.dyn = some (DynCfg.ofFold dec c0 h0) ∧ c0 = cfgState V ∅⌝ ∗
      ownRaftGhostR γ dec c0 id (rinit c0))

end

-- from Spec/go_etcd_io/raft/v3/RawNode__ProposeConfChange.lean
section
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- **What `ProposeConfChange` takes for the conf change `o`** (2026-10-27; until then
`CCAllowed`, that the cluster's policy `reCCOk` admitted the change, whose entry then fired the
standing `noopAu`). A conf-change entry is a tracked proposal like a normal one, registered under
its key `entKey ty bs` (`ty` its type, `bs` its bytes), so the caller hands in what `node.Propose`
takes for that key: the key registered with a result predicate `Q` (`propIs`) and the update
`propAu1` for it, which raft deposits with a ticket that travels with the proposal and fires at
most once, when the entry commits (never if a leader refuses the change: its replacement, an empty
normal entry, is a filler). The bytes are known only once `o` is marshaled (`MarshalsConfChange`
is a relation), so this is a ghost step the proposal takes then, at mask `⊤` (the caller may
register the key there, `prop_register`); for bytes that make the entry a filler (`Filler`: an
empty `ConfChangeV2`) the caller may give nothing. (2026-10-29, S1) In a `dup` cluster
(`RaftNames.dup`) the update is persistent (`□?γ.dup`), fired at every committed copy. -/
def ccPropArg (γ : RaftNames) (o : ConfChangeIM) : IProp GF :=
  iprop(∀ bs, ⌜MarshalsConfChange (some o) bs⌝ ={⊤}=∗
    ⌜Filler (confChangeEntryType (some o)) bs⌝ ∨
    ∃ Q : List EntryM → IProp GF, propIs γ (entKey (confChangeEntryType (some o)) bs) Q ∗
      □?γ.dup propAu1 γ (entKey (confChangeEntryType (some o)) bs) Q)

end

/-! ## The `Ready` channel's element type is countable (2026-10-28: from `InvNodeChan.lean`; the
node API states the channel, `isReadyChan_recvAu`) -/

section readyCountable
variable [GooseExts]

instance ready_countable : Pos.Countable Ready :=
  countableOfLeftInverse
    (fun r : Ready => (r.SoftState', r.HardState', r.ReadStates', r.Entries', r.Snapshot',
      r.CommittedEntries', r.Messages', r.MustSync'))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2⟩) (fun _ => rfl)

end readyCountable

end EtcdGrove
end Perennial
