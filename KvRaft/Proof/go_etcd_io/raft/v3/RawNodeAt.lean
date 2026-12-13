-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/RawNodeAt.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Lean-first (#33 S3c step 3, `notes/antithesis-rawnode-design.md` §2.1, §2.5, §2.6). **A `RawNode` at
its protocol state**: `ownRawNodeAt γ rn id rs r qs ip sc` is `ownRawNode γ rn id rs` with the
node's `RState` reading named (`toRState rs fp s = r`; antithesis parity stage 3: until then its
protocol reading `toPState s = ps`), the protocol messages of the queue `Advance` will
step named (`qs`, `PendAbs`), the in-progress boundary named (`ip`: the entries the last `Ready`s
handed out, `unstable.offsetInProgress - 1`), and, at a scope `sc = some md`, the Antithesis
harness's scope (`RnScope`, `storCapF … 0`). Statements only: the two entailments with `ownRawNode` are `.law`s,
proved with the strengthened specs (phase 2).

Deviations from the design's sketch (§2.6 of the design lists them with the reasons):
* the scope `sc : Option RnMode` (antithesis parity, design §2: was a flag `sc : Bool`, `none` its
  `false` and `some {}` its `true`; the design had the scope conjuncts unconditionally): with them unconditional,
  `ownRawNode ⊢ ∃ ps qs, ownRawNodeAt …` is false (an `ownRawNode` with pre-vote on has no
  `ownRawNodeAt`), and so is every corollary `RawNode.<F>.spec_of_abs`; at `sc = none` the entailment
  holds and the strengthened specs have the old ones as corollaries;
* the queue: `ownRawNode`'s `"Hpend"` (`pendList`, each message's state existential) is restated with
  the states named (`pendAt`), not a persistent `pendAbs` beside it: `msgIn` owns the message's
  struct, so no persistent fact pins a queued message's state;
* the no-snapshot conjunct is stated directly (the `nc`/`NoSnapG` machinery of §2.5's option (b) does
  not exist yet): the log's boundary `prev = base0`, no snapshot pending or lent, no queued `MsgSnap`,
  and the storage never compacted past `0` (`storCapF … 0`), which refutes `maybeSendAppend`'s
  snapshot fallback (`prev ≠ 0 ∨ storPast … 1`, `TrNoSnap`'s form);
* the scope conjunct has `s.rd.pend = []` too (no read-index request pending: `LiftScope`'s, which the
  `InputEnd` lifting lemmas need);
* (2026-11-24, the coordinator's decision 3) the in-progress boundary `ip`, which the sketch did not
  have: `Ready`'s first entry is at `ip + 1`, and the binding's "first reported entry is the first
  conflict with the durable log" (B 378, 387) follows from it under the harness's discipline (one
  input from an idle node, where `ip` is the log's length), not of `ps` alone (design §2.6).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvRawnode
public import Proof.go_etcd_io.raft.v3.Protocol.RnMode
import all KvRaft.Proof.go_etcd_io.raft.v3.InvRawnode

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The protocol reading of a physical message's state (`msgAbs`'s, total on the types `mtypeOf`
names): `absMsg` at its type, `absSnap` for a `MsgSnap` with its snapshot; `none` otherwise. -/
def absMsgOf (st : MsgSt) : Option Msg :=
  match mtypeOf st.msg.Type' with
  | none => none
  | some .snap => st.snap.map fun sv => absSnap st.msg sv sv.Metadata'.ConfState'.lists
  | some ty => some (absMsg ty st.msg st.ents st.ctx)

/-- (antithesis parity B1, Q3) **The transfer reading of a physical message's state**: a
`MsgTimeoutNow` or a `MsgTransferLeader` (the two types `absMsgOf` has no reading for) as an `XMsg`
of its sender, destination and term; `none` otherwise. -/
def xmsgOf (st : MsgSt) : Option XMsg :=
  if st.msg.Type' = MsgTimeoutNow then some ⟨.timeoutNow, st.msg.From', st.msg.To', st.msg.Term'⟩
  else if st.msg.Type' = MsgTransferLeader then
    some ⟨.transferLeader, st.msg.From', st.msg.To', st.msg.Term'⟩
  else none

/-- (Q3) A message with a protocol reading has no transfer reading. -/
theorem xmsgOf_none_of_absMsgOf {st : MsgSt} (h : (absMsgOf st).isSome) : xmsgOf st = none := by
  unfold xmsgOf
  by_cases h1 : st.msg.Type' = MsgTimeoutNow
  · unfold absMsgOf at h; rw [h1, show mtypeOf MsgTimeoutNow = none from rfl] at h; simp at h
  · by_cases h2 : st.msg.Type' = MsgTransferLeader
    · unfold absMsgOf at h; rw [h2, show mtypeOf MsgTransferLeader = none from rfl] at h; simp at h
    · rw [if_neg h1, if_neg h2]

/-- A protocol role as Go's `StateType` (`Ready.SoftState.RaftState`): what the harness reports. -/
def roleGo : Role → StateType
  | .follower => StateFollower
  | .candidate => StateCandidate
  | .leader => StateLeader

/-- (antithesis parity B1, item 5; design §4) **A reported role's protocol reading**: Go's `StateType`
(`Ready.SoftState.RaftState`, the `RawNode`'s `prevSoftSt` record `rs.role`) as the protocol role, a
pre-candidate (`StatePreCandidate`) a follower (`toPState`'s `proleRole`); a value raft never reports
a follower too. -/
def roleProto (t : StateType) : Role :=
  if t = StateCandidate then .candidate else if t = StateLeader then .leader else .follower

theorem roleProto_roleGo (ro : Role) : roleProto (roleGo ro) = ro := by
  cases ro <;> simp [roleProto, roleGo, stateW64, proleRole, StateFollower, StateCandidate, StateLeader, StatePreCandidate]

theorem roleProto_stateW64 (ro : PRole) : roleProto (stateW64 ro) = proleRole ro := by
  cases ro <;> simp [roleProto, roleGo, stateW64, proleRole, StateFollower, StateCandidate, StateLeader, StatePreCandidate]

/-- A node whose role reads as `StatePreCandidate` knows no leader at the protocol level. -/
theorem toPState_lead_of_stateW64 (s : NState) (h : stateW64 s.role = StatePreCandidate) :
    (toPState s).lead = W64 0 := by
  have hr : s.role = .preCandidate := by
    cases hr : s.role <;> simp_all [stateW64, StateFollower, StateCandidate, StateLeader, StatePreCandidate]
  simp [toPState, hr]

/-- **The `RState` reading of a node** (antithesis parity, design §1.1; `ownRawNodeAt`'s `"%Hps"`):
the protocol reading `toPState`, raft's `applied`, `pendingConfIndex` as the dynamic model reads it
(`pciR`: the code's at a leader, `0` elsewhere -- Go clears it in `reset`, and the model reads it only at
a leader; design §1.1 has `s.pci`, which would need the code invariant "a non-leader's
`pendingConfIndex` is `0`"), whether a restored snapshot is pending, and the `RawNode`'s configuration
index and configuration (`rs.capplied`, `rs.cfg`) with the ghost prefix `fp`. It is `rOf` at the
`RawNode`'s ghost part (`toRState_eq_rOf`). -/
def toRState (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState := rs.cfg) : RState :=
  { p := toPState s, applied := s.logst.applied, pci := pciR s, snap := s.logst.snap.isSome,
    cidx := rs.capplied, cfg := gc, fp := fp }

theorem toRState_eq_rOf (rs : RNState) (fp : List EntryM) (s : NState) (ds : DecMap) (gc : CCState) :
    toRState rs fp s gc = rOf s ⟨rs.capplied, gc, fp, ds⟩ := rfl

@[simp] theorem toRState_p (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState) :
    (toRState rs fp s gc).p = toPState s := rfl
@[simp] theorem toRState_applied (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState) :
    (toRState rs fp s gc).applied = s.logst.applied := rfl
@[simp] theorem toRState_pci (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState) :
    (toRState rs fp s gc).pci = pciR s := rfl
@[simp] theorem toRState_snap (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState) :
    (toRState rs fp s gc).snap = s.logst.snap.isSome := rfl
@[simp] theorem toRState_cidx (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState) :
    (toRState rs fp s gc).cidx = rs.capplied := rfl
@[simp] theorem toRState_cfg (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState) :
    (toRState rs fp s gc).cfg = gc := rfl
@[simp] theorem toRState_fp (rs : RNState) (fp : List EntryM) (s : NState) (gc : CCState) :
    (toRState rs fp s gc).fp = fp := rfl

/-- **The node constant tied to the raft state** (antithesis parity B1, 2026-11-25; the lead's
decision): the `RawNode`'s `rs.k` is its raft state's `Config` flags (`preVote`, `checkQuorum`,
`stepDownOnRemoval`, which `newRaft` copies and nothing writes). -/
def KTie (rs : RNState) (s : NState) : Prop := NodeK.mk s.prevote s.cq s.sdr = rs.k

/-- **The queue's protocol messages** (design §2.1, F4): `qs` is, in the queue's order, the reading
(`absMsgOf`) of each queued self-addressed response (`Pending.self`: a leader's self-acknowledgement,
a candidate's self-vote), the queued messages' states being `sts`; the storage acknowledgements
(`appendAck`, `applyAck`) carry no protocol message. -/
def PendAbs (sts : List MsgSt) (ps : List Pending) (qs : List Msg) : Prop :=
  sts.length = ps.length ∧
  qs = (sts.zip ps).filterMap fun x =>
    match x.2 with
    | .self _ _ => absMsgOf x.1
    | _ => none

/-- **The Antithesis harness's scope at the mode `md`** (antithesis parity, design §2; each conjunct
is today's, guarded by the mode flag that lifts it): without `confChanges`, no outgoing half in the
dynamic mode (the configuration never changes); without `prevote`/`cq`, the `Config`'s flags off
(copied by `newRaft`, never written); without `reads`, no read-index request pending and a leader's
read-only queue empty (its heartbeats carry no context, `hbCtx`); without `snapshots`, the log's
boundary at `base0` (never compacted), no snapshot pending or lent, no `MsgSnap` queued; without
`transfer`, no transfer request stepped (`NGhost.xs`: every queued message is of a type the model
describes, `XfOk`). (antithesis parity B1, lead-approved) With pre-vote on and no configuration changes, a
pre-candidate's tally not a quorum of its configuration: only `hup` makes a pre-candidate (the tally
reset, its self pre-vote queued, not yet polled) and a won tally campaigns in the same step; what makes
`HandleEnd`'s pre-vote response arm campaign only on a grant (with configuration changes it is false:
`switchToConfig` keeps `trk.Votes`, B3). (antithesis parity B1, lead's decisions 1 and 2, 2026-11-26)
With pre-vote on, a pre-candidate knows no leader (`becomePreCandidate` sets `lead` to `0`, and every
`lead` write changes the role); with non-voters on and no configuration changes, a node past the follower
role in its own progress map (only a promotable node campaigns, `hup`; the configuration never
changes, so a leader, once a candidate, stays one of it). The lifting reads both (`VoteGrant` the
physical `lead`; a step function the node's own `Progress`). `RnScope {}` is the first harness's scope
(`RnScopeBasic`, `RnScope_empty`). -/
def RnScope (md : RnMode) (id : w64) (rs : RNState) (s : NState) : Prop :=
  (md.confChanges = false → rs.mode.isDyn = true → rs.cfg.cfg.outgoing = ∅) ∧
  (md.prevote = false → s.prevote = false) ∧ (md.cq = false → s.cq = false) ∧
  (md.reads = false → s.rd.pend = [] ∧ (s.role = .leader → s.rd.ro.pending = [])) ∧
  (md.snapshots = false → rs.slent = none ∧ s.logst.prev = base0 ∧ s.logst.snap = none ∧
     ∀ m ∈ s.outbox, m.ty ≠ .snap) ∧
  (md.transfer = false → s.gh.xs = false) ∧
  (md.confChanges = false → md.prevote = true → s.role = .preCandidate →
     ¬ JQuorum rs.cfg.cfg (granted s.votes)) ∧
  (md.prevote = true → s.role = .preCandidate → s.lead = W64 0) ∧
  (md.confChanges = false → md.nonVoters = true → s.role ≠ .follower → id ∈ domSet s.prvals)

/-- **The first harness's scope, flat** (`RnScope {}`, `RnScope_empty`; the conjunction the proofs of
the basic scope read by position): a simple configuration (in the dynamic mode no outgoing half),
pre-vote and check-quorum off, no read-index request pending; the log's boundary at `base0`, no
snapshot pending or lent, no `MsgSnap` queued; a leader's read-only queue empty; no transfer request
stepped. -/
def RnScopeBasic (rs : RNState) (s : NState) : Prop :=
  (rs.mode.isDyn = true → rs.cfg.cfg.outgoing = ∅) ∧ s.prevote = false ∧ s.cq = false ∧
  s.rd.pend = [] ∧ rs.slent = none ∧ s.logst.prev = base0 ∧ s.logst.snap = none ∧
  (∀ m ∈ s.outbox, m.ty ≠ .snap) ∧ (s.role = .leader → s.rd.ro.pending = []) ∧ s.gh.xs = false

theorem RnScope_empty {id : w64} (rs : RNState) (s : NState) :
    RnScope {} id rs s ↔ RnScopeBasic rs s := by
  unfold RnScope RnScopeBasic
  simp only [forall_const]
  constructor
  · rintro ⟨h1, h2, h3, ⟨h4, h5⟩, ⟨h6, h7, h8, h9⟩, h10, -, -, -⟩
    exact ⟨h1, h2, h3, h4, h6, h7, h8, h9, h5, h10⟩
  · rintro ⟨h1, h2, h3, h4, h6, h7, h8, h9, h5, h10⟩
    exact ⟨h1, h2, h3, ⟨h4, h5⟩, ⟨h6, h7, h8, h9⟩, h10, fun h _ => (Bool.false_ne_true h).elim,
      fun h _ => (Bool.false_ne_true h).elim, fun h1 => by
        first | exact (Bool.false_ne_true h1).elim | exact fun h2 => (Bool.false_ne_true h2).elim⟩

/-- Two `Progress` maps of the same `Match` values have the same peers. -/
theorem mem_domSet_of_prvalsMatch {a b : GMap w64 Progress} (h : prvalsMatch a = prvalsMatch b)
    {v : w64} (hv : v ∈ domSet b) : v ∈ domSet a := by
  rw [GMap.elem_of_dom] at hv ⊢
  obtain ⟨p, hp⟩ := hv
  have hv' := congrArg (· !! v) h
  simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap, hp] at hv'
  cases ha : a !! v with
  | none => rw [ha] at hv'; simp at hv'
  | some q => exact ⟨q, rfl⟩

/-- `RnScope` across a step that writes only `Progress` values of the same `Match` (and what the scope
does not read). -/
theorem RnScope.with_prvals {md : RnMode} {id : w64} {rs : RNState} {s : NState}
    (pvs : GMap w64 Progress) (hp : prvalsMatch pvs = prvalsMatch s.prvals) (H : RnScope md id rs s) :
    RnScope md id rs { s with prvals := pvs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun a b c => mem_domSet_of_prvalsMatch hp (h9 a b c)⟩

/-- **The first harness's scope as a scope option** (`none` outside the scope, `some {}` in it): the
statements of the basic scope quantify over a `Bool`. -/
abbrev basicScope : Bool → Option RnMode
  | true => some {}
  | false => none

open Classical in
/-- **The length of the longest common prefix of two logs.** An input that truncates the log from
the index `k + 1` and appends keeps `k` entries in common (`unstable.truncateAndAppend` writes from
the first conflict, whose term differs); one that only appends keeps the whole old log. The input
forms state the in-progress boundary after an input with it (`RawNodeAbsSpecs.lean`). -/
def lcpLen : List EntryM → List EntryM → Nat
  | a :: xs, b :: ys => if a = b then lcpLen xs ys + 1 else 0
  | _, _ => 0

end pure

section rawnode_at
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The queue with its messages' states named** (`ownRawNode`'s `"Hpend"`, `lentPend` of
`pendList`, with the states `sts` out of the big separating conjunction): with no snapshot lent, the
queued messages owned at the states `sts`, each with its `pendingRel`, and `qs` their protocol
messages (`PendAbs`); with one lent, `ownRawNode`'s conjunct as it is and `qs` unconstrained (a
snapshot `Ready` is outside the harness's scope, `RnScope`). -/
def pendAt (γ : RaftNames) (id : w64) (W : DurMaps) :
    Option SnapLoan → List Loc → List Pending → List Msg → IProp GF
  | none, steps, ps, qs => iprop(∃ sts : List MsgSt, ⌜PendAbs sts ps qs⌝ ∗
      [∗list] l;x ∈ steps;sts.zip ps, msgIn l DFrac.discard x.1 ∗ pendingRel γ id W x.1 x.2)
  | some lo, steps, ps, _ => lentPend (some lo) (pendList γ id W steps ps)

/-- **The node in the harness's configuration at the mode `md`** (design §2): without `nonVoters`, among
the names' voters; without `confChanges`, in the dynamic mode the configuration's incoming voters
the names' and no learners (so the progress map's ids, `ownTrackerC`'s `CfgM.ids`, are the voters and
a leader's sends go to voters); the cluster untraced (the harness's, `NewRawNode.emptyStartForm`'s
`Cluster.trace γ = none`) and the dynamic mode (`NewRawNode.restartAtSpec`'s); (2026-12-04, raft boot-pending,
session bp6; ledger entry of that date) not boot-pending (`rs.bpend = false`: the protocol reading's
configuration, the ghost one, is the tracker). -/
def RnCfgIn (md : RnMode) (γ : RaftNames) (id : w64) (rs : RNState) : Prop :=
  (md.nonVoters = false → id ∈ γ.reCfg) ∧
  (md.confChanges = false → (rs.mode.isDyn = true → rs.cfg.cfg.incoming = γ.reCfg) ∧
     rs.cfg.cfg.learners = ∅) ∧
  γ.reTrace = none ∧ rs.mode.isDyn = true ∧ rs.bpend = false

/-- **The node in the first harness's configuration, flat** (`RnCfgIn {}`, `RnCfgIn_empty`). -/
def RnCfgInBasic (γ : RaftNames) (id : w64) (rs : RNState) : Prop :=
  id ∈ γ.reCfg ∧ (rs.mode.isDyn = true → rs.cfg.cfg.incoming = γ.reCfg) ∧ γ.reTrace = none ∧
  rs.mode.isDyn = true ∧ rs.cfg.cfg.learners = ∅ ∧ rs.bpend = false

theorem RnCfgIn_empty (γ : RaftNames) (id : w64) (rs : RNState) :
    RnCfgIn {} γ id rs ↔ RnCfgInBasic γ id rs := by
  unfold RnCfgIn RnCfgInBasic
  simp only [forall_const]
  constructor
  · rintro ⟨h1, ⟨h2, h5⟩, h3, h4, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, ⟨h2, h5⟩, h3, h4, h6⟩

/-- `RnCfgIn` reads only the mode and the configuration of the `RNState`. -/
theorem RnCfgIn.keep {md : RnMode} {γ : RaftNames} {id : w64} {rs rs' : RNState}
    (hcf : rs'.mode = rs.mode ∧ rs'.cfg = rs.cfg ∧ (rs.bpend = false → rs'.bpend = false))
    (H : RnCfgIn md γ id rs) : RnCfgIn md γ id rs' := by
  unfold RnCfgIn at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  exact ⟨h1, by rw [hcf.1, hcf.2.1]; exact h2, h3, by rw [hcf.1]; exact h4, hcf.2.2 h5⟩

/-- (antithesis parity B1, Q3 item 2) **The transfer scope's facts**: with non-voters off, the
leader the node knows (`toPState`'s, a pre-candidate's none) none or a member of the names'
configuration (it came from a leader's message, `Step.form`'s `From' ∈ γ.reCfg`, a premise at
non-voters off only); every stamped transfer request (`NGhost.xw`: a follower's forward to its known
leader, at its term) past term `0` and, with non-voters off, to a member; and a known leader only past
term `0`. A `Ready` reads them for the forwarded `MsgTransferLeader`'s term and destination
(`XReadyOk`). -/
def XScopeOk (γ : RaftNames) (md : RnMode) (s : NState) : Prop :=
  (md.nonVoters = false → (toPState s).lead = W64 0 ∨ (toPState s).lead ∈ γ.reCfg) ∧
  (∀ p : w64 × w64, (s.gh.xw !! p).isSome → (md.nonVoters = false → p.1 ∈ γ.reCfg) ∧ p.2 ≠ W64 0) ∧
  ((toPState s).lead ≠ W64 0 → s.term ≠ W64 0) ∧
  -- (antithesis parity B1, transfer source) every forwarded request's sender (`NGhost.xsrc`) one the
  -- cluster's acknowledgement map names (`Step.form`'s and `TransferLeader.form`'s premise): what a
  -- `Ready` reads for a forward's sender (`XReadyOk`)
  (∀ f : w64, (s.gh.xsrc !! f).isSome → (γ.reAcks !! f).isSome)

/-- `XScopeOk` across a step that keeps the known leader, the stamped requests, the term and the
forwarded requests' senders. -/
theorem XScopeOk.keep {γ : RaftNames} {md : RnMode} {s s' : NState} (H : XScopeOk γ md s)
    (hx : (toPState s').lead = (toPState s).lead ∧ s'.gh.xw = s.gh.xw ∧ s'.term = s.term)
    (hf : s'.gh.xsrc = s.gh.xsrc := by first | rfl | simp_all) :
    XScopeOk γ md s' := by
  unfold XScopeOk at *; rw [hx.1, hx.2.1, hx.2.2, hf]; exact H

/-- **The harness's scope, owned part**: at `some md` `RnScope md`, the node in the harness's
configuration (`RnCfgIn md`) and, without `snapshots`, the storage never compacted past `0`
(`storCapF`, persistent), the node constant `rs.k` the raft state's flags (`KTie`: outside the
scope an `ownRawNode`'s `rs.k` is unconstrained, `ownRawNode_at`) and, with `transfer`, the transfer
scope's membership facts (`XScopeOk`); nothing at `none`. -/
def rnScopeAt (γ : RaftNames) (id : w64) (sc : Option RnMode) (rs : RNState) (s : NState) :
    IProp GF :=
  match sc with
  | none => iprop(emp)
  | some md => iprop(⌜RnScope md id rs s ∧ RnCfgIn md γ id rs ∧ KTie rs s ∧
                       (md.transfer = true → XScopeOk γ md s)⌝ ∗
                     □ (⌜md.snapshots = false⌝ -∗ storCapF s.logst.storage 0))

/-- (antithesis parity B2) **The scope's `AsyncStorageWrites`**: the mode's `async` flag in the
harness's scope, `false` outside it (`ownRawNode`'s). -/
def scAsync : Option RnMode → Bool
  | none => false
  | some md => md.async

theorem scAsync_false {sc : Option RnMode} (h : ∀ md, sc = some md → md.async = false) :
    scAsync sc = false := by
  cases sc with
  | none => rfl
  | some md => exact h md rfl

/-- The same from the absSpecs' scope premise (no snapshots, conf changes, forwarding or async
writes). -/
theorem scAsync_of4 {sc : Option RnMode} (h : ∀ md, sc = some md → md.snapshots = false ∧
    md.confChanges = false ∧ md.async = false) : scAsync sc = false :=
  scAsync_false fun md hm => (h md hm).2.2

/-- **A `RawNode` at its protocol state** (see the file header): `ownRawNode`'s body, conjunct for
conjunct, but `"Hpend"` with the queued states named (`pendAt`), and three conjuncts more: the
`RState` reading `toRState rs fp s = r`, the in-progress boundary `ip + 1 = offsetInProgress`, and the
harness's scope at `sc` (`rnScopeAt`). -/
def ownRawNodeAt (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : RState) (qs : List Msg)
    (ip : Nat) (sc : Option RnMode) : IProp GF :=
  iprop(∃ (s : NState) (cf : CfgM) (fp : List EntryM) (ds : DecMap) (rnv : RawNode) (sv : SoftState)
      (hprev : HardStateM) (steps : List Loc) (gc : CCState),
  "Hrn" ∷ rawNodeOwn rn rnv ∗
  "Hphys" ∷ ownRaftPhysCV cf cf.voters rnv.raft' id s ∗
  "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s ∗
  "#Hsdrf" ∷ sdrOk rnv.raft' rs.mode ∗
  "%Hwf" ∷ ⌜NStateWf s⌝ ∗
  "%Hin" ∷ ⌜rs.mode = .static → id ∈ γ.reCfg⌝ ∗
  -- (antithesis parity B2) the node's `AsyncStorageWrites` the scope's mode's (`false` outside it)
  "%Hasync" ∷ ⌜rnv.asyncStorageWrites' = scAsync sc⌝ ∗
  "#Hsoft" ∷ rnv.prevSoftSt' ↦□ sv ∗
  "#Hhard" ∷ prevHS γ rnv.prevHardSt' hprev rs.phs ∗
  "Hsteps" ∷ rnv.stepsOnAdvance' ↦* steps ∗
  "Hsteps_cap" ∷ ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) ∗
  -- (#33 S3c) `ownRawNode`'s `lentPend rs.slent (pendList …)`, the states named
  "Hpend" ∷ pendAt γ id rs.bw rs.slent steps rs.steps qs ∗
  "#Hdeliv" ∷ isCommitted γ rs.delivered ∗
  "#Hstrecs" ∷ ackInv γ rs s ∗
  "#Hloanc" ∷ loanCom γ rs.slent ∗
  "%Hdlen" ∷ ⌜rs.delivered.length = (uint.Z s.logst.applying).toNat⌝ ∗
  "%Hunp" ∷ ⌜rs.unpersisted = s.logst.unpersisted⌝ ∗
  "%Hsnap" ∷ ⌜rs.psnap = false ∧ rs.slent = none → s.logst.snap = none⌝ ∗
  "%Hstok" ∷ ⌜StepsOk s rs.steps⌝ ∗
  "%Htrm" ∷ ⌜rs.term = s.term⌝ ∗
  "%Hstor" ∷ ⌜rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn⌝ ∗
  "%Hpvoff" ∷ ⌜RNPv rs fp s⌝ ∗
  "%Hrs_out" ∷ ⌜rs.outlb = s.gh.outlb⌝ ∗
  "%Hrs_unst" ∷ ⌜rs.unst = s.gh.unst⌝ ∗
  "%Hrs_clb" ∷ ⌜uint.Z rs.clb ≤ uint.Z s.logst.committed⌝ ∗
  "%Hrnfl" ∷ ⌜RNFl rs s⌝ ∗
  "%Hloan" ∷ ⌜LoanOk rs s⌝ ∗
  "#Hsloc" ∷ snapLocOk γ id s.logst.snap ∗
  "#Hhist" ∷ restoredSnapHistory γ id s.logst.ksn ∗
  "Hledger" ∷ restoreLedger γ id rs.sn s ∗
  "%Hsdt" ∷ ⌜SdtTie rs s⌝ ∗
  "%Hrole" ∷ ⌜rs.role = sv.RaftState'⌝ ∗
  "#Hdur" ∷ durTie γ id rs s ∗
  -- (2026-11-30, #66 tier 2, T2 step 2b) as `ownRawNode`'s
  "Hdd" ∷ cview γ id CrashNames.d (1 : Qp).half rs.dur ∗
  "%Hphs" ∷ ⌜PhsOk rs s⌝ ∗
  "%Hgtr" ∷ ⌜s.gh.tr = γ.reTrace⌝ ∗
  "%Hglq" ∷ ⌜s.gh.lq = []⌝ ∗
  -- (2026-12-04, raft boot-pending route (A)) as `ownRawNode`'s
  "%Hcftie" ∷ ⌜RNTie γ rs gc cf s⌝ ∗
  "Hrntr" ∷ rnTrace γ rnv.raft' id cf rs.delivered s ∗
  -- (#33 S3c) the protocol reading, and the harness's scope at `sc`
  "%Hps" ∷ ⌜toRState rs fp s gc = r⌝ ∗
  "%Hip" ∷ ⌜uint.nat s.logst.inprogress = ip + 1⌝ ∗
  "Hsc" ∷ rnScopeAt γ id sc rs s)

/-- **Forgetting the protocol state** (design §2.1, `ownRawNodeAt_ownRawNode`): at any scope with
synchronous storage writes (antithesis parity B2: `ownRawNode` is the synchronous node's).
By unfolding: `pendAt` gives `pendList`, the rest is `ownRawNode`'s body. -/
abbrev ownRawNodeAt_ownRawNode.law : Prop :=
  ∀ (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : RState) (qs : List Msg) (ip : Nat)
    (sc : Option RnMode), scAsync sc = false →
    ownRawNodeAt (GF := GF) γ rn id rs r qs ip sc ⊢ ownRawNode γ rn id rs

/-- **Naming the protocol state** (design §2.1, `ownRawNode_at`): every `ownRawNode` is an
`ownRawNodeAt` outside the harness's scope (`sc = none`), at its node's `RState` reading, its
queue's messages and its in-progress boundary (`offsetInProgress ≥ 1`: `Hipb`'s `offset ≤`). -/
abbrev ownRawNode_at.law : Prop :=
  ∀ (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState),
    ownRawNode (GF := GF) γ rn id rs ⊢
      ∃ (r : RState) (qs : List Msg) (ip : Nat), ownRawNodeAt γ rn id rs r qs ip none

/-- I-R. (W02 `hBF`, stage 2) The scope does not read `NGhost.pe`. -/
theorem rnScopeAt_pe (γ : RaftNames) (id : w64) (sc : Option RnMode) (rs : RNState) (s : NState)
    (q : GMap w64 Unit) :
    rnScopeAt (GF := GF) γ id sc rs s ⊢ rnScopeAt γ id sc rs { s with gh := { s.gh with pe := q } } := by
  cases sc <;> exact .rfl

/-- I-R. (W02 `hBF`, stage 2) **`ownRawNodeAt` with a fact of its state** `φ s` (`"%Hφ"`), the body
otherwise `ownRawNodeAt`'s, copied (as `ownRawNodeWith` is `ownRawNode`'s): what `RawNode.Step`'s proof
destructures after the reply's sender is recorded (`ownRawNodeAt_peRec`). -/
def ownRawNodeAtWith (φ : NState → Prop) (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : RState) (qs : List Msg)
    (ip : Nat) (sc : Option RnMode) : IProp GF :=
  iprop(∃ (s : NState) (cf : CfgM) (fp : List EntryM) (ds : DecMap) (rnv : RawNode) (sv : SoftState)
      (hprev : HardStateM) (steps : List Loc) (gc : CCState),
  "%Hφ" ∷ ⌜φ s⌝ ∗
  "Hrn" ∷ rawNodeOwn rn rnv ∗
  "Hphys" ∷ ownRaftPhysCV cf cf.voters rnv.raft' id s ∗
  "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s ∗
  "#Hsdrf" ∷ sdrOk rnv.raft' rs.mode ∗
  "%Hwf" ∷ ⌜NStateWf s⌝ ∗
  "%Hin" ∷ ⌜rs.mode = .static → id ∈ γ.reCfg⌝ ∗
  -- (antithesis parity B2) the node's `AsyncStorageWrites` the scope's mode's (`false` outside it)
  "%Hasync" ∷ ⌜rnv.asyncStorageWrites' = scAsync sc⌝ ∗
  "#Hsoft" ∷ rnv.prevSoftSt' ↦□ sv ∗
  "#Hhard" ∷ prevHS γ rnv.prevHardSt' hprev rs.phs ∗
  "Hsteps" ∷ rnv.stepsOnAdvance' ↦* steps ∗
  "Hsteps_cap" ∷ ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) ∗
  -- (#33 S3c) `ownRawNode`'s `lentPend rs.slent (pendList …)`, the states named
  "Hpend" ∷ pendAt γ id rs.bw rs.slent steps rs.steps qs ∗
  "#Hdeliv" ∷ isCommitted γ rs.delivered ∗
  "#Hstrecs" ∷ ackInv γ rs s ∗
  "#Hloanc" ∷ loanCom γ rs.slent ∗
  "%Hdlen" ∷ ⌜rs.delivered.length = (uint.Z s.logst.applying).toNat⌝ ∗
  "%Hunp" ∷ ⌜rs.unpersisted = s.logst.unpersisted⌝ ∗
  "%Hsnap" ∷ ⌜rs.psnap = false ∧ rs.slent = none → s.logst.snap = none⌝ ∗
  "%Hstok" ∷ ⌜StepsOk s rs.steps⌝ ∗
  "%Htrm" ∷ ⌜rs.term = s.term⌝ ∗
  "%Hstor" ∷ ⌜rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn⌝ ∗
  "%Hpvoff" ∷ ⌜RNPv rs fp s⌝ ∗
  "%Hrs_out" ∷ ⌜rs.outlb = s.gh.outlb⌝ ∗
  "%Hrs_unst" ∷ ⌜rs.unst = s.gh.unst⌝ ∗
  "%Hrs_clb" ∷ ⌜uint.Z rs.clb ≤ uint.Z s.logst.committed⌝ ∗
  "%Hrnfl" ∷ ⌜RNFl rs s⌝ ∗
  "%Hloan" ∷ ⌜LoanOk rs s⌝ ∗
  "#Hsloc" ∷ snapLocOk γ id s.logst.snap ∗
  "#Hhist" ∷ restoredSnapHistory γ id s.logst.ksn ∗
  "Hledger" ∷ restoreLedger γ id rs.sn s ∗
  "%Hsdt" ∷ ⌜SdtTie rs s⌝ ∗
  "%Hrole" ∷ ⌜rs.role = sv.RaftState'⌝ ∗
  "#Hdur" ∷ durTie γ id rs s ∗
  -- (2026-11-30, #66 tier 2, T2 step 2b) as `ownRawNode`'s
  "Hdd" ∷ cview γ id CrashNames.d (1 : Qp).half rs.dur ∗
  "%Hphs" ∷ ⌜PhsOk rs s⌝ ∗
  "%Hgtr" ∷ ⌜s.gh.tr = γ.reTrace⌝ ∗
  "%Hglq" ∷ ⌜s.gh.lq = []⌝ ∗
  -- (2026-12-04, raft boot-pending route (A)) as `ownRawNode`'s
  "%Hcftie" ∷ ⌜RNTie γ rs gc cf s⌝ ∗
  "Hrntr" ∷ rnTrace γ rnv.raft' id cf rs.delivered s ∗
  -- (#33 S3c) the protocol reading, and the harness's scope at `sc`
  "%Hps" ∷ ⌜toRState rs fp s gc = r⌝ ∗
  "%Hip" ∷ ⌜uint.nat s.logst.inprogress = ip + 1⌝ ∗
  "Hsc" ∷ rnScopeAt γ id sc rs s)

open Iris.ProofMode in
/-- I-R. (W02 `hBF`, stage 2) **A reply's sender recorded before its step**, at `ownRawNodeAt` (as
`ownRawNode_peRec` at `ownRawNode`): the protocol reading `toRState` and the scope do not read
`NGhost.pe`, so the node is at the same `r`, `qs`, `ip`. -/
theorem ownRawNodeAt_peRec (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : RState)
    (qs : List Msg) (ip : Nat) (sc : Option RnMode) (st : MsgSt) :
    ⊢ replyEntered (GF := GF) γ st -∗ ownRawNodeAt γ rn id rs r qs ip sc -∗
      ownRawNodeAtWith (fun s => PeRec id st.msg s) γ rn id rs r qs ip sc := by
  iintro #Hre H
  iunfold ownRawNodeAt at H
  iunfold ownRawNodeAtWith
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, Hrn, Hphys, Hghost, H⟩
  by_cases hk : (st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp) ∧ st.msg.From' ≠ id
  · ihave #Hev : □ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ st.msg.From') $$ []
    · imodintro
      iintro %hb
      iunfold replyEntered at Hre
      iunfold peerEvidence
      ileft
      iapply Hre
      ipureintro
      exact ⟨hb, hk.1⟩
    ihave Hphys := ownRaftPhysC_pe_record (c := cf) (V := cf.voters) rnv.raft' id s st.msg.From' $$ Hphys
    ihave Hghost := ownStepGhost_pe_record γ _ cf id s st.msg.From' $$ Hev Hghost
    iexists { s with gh := { s.gh with pe := insert st.msg.From' s.gh.pe } }, cf, fp, ds, rnv, sv, hprev,
      steps, gc
    isplitr
    · ipureintro
      exact PeRec.insert_from
    isplitl [Hrn]
    · iexact Hrn
    isplitl [Hphys]
    · iexact Hphys
    isplitl [Hghost]
    · iexact Hghost
    iNamed H
    ihave #Hstrecs := ackInv_pe γ rs s (insert st.msg.From' s.gh.pe) $$ Hstrecs
    ihave Hledger := restoreLedger_pe γ id rs.sn s (insert st.msg.From' s.gh.pe) $$ Hledger
    ihave #Hdur := durTie_pe γ id rs s (insert st.msg.From' s.gh.pe) $$ Hdur
    ihave Hrntr := rnTrace_pe γ rnv.raft' id cf rs.delivered s (insert st.msg.From' s.gh.pe) $$ Hrntr
    ihave Hsc := rnScopeAt_pe γ id sc rs s (insert st.msg.From' s.gh.pe) $$ Hsc
    simp only [named]
    iframe Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd Hsc
    ipureintro
    have Hstok' := stepsOk_mono_le s { s with gh := { s.gh with pe := insert st.msg.From' s.gh.pe } }
      rs.steps (Int.le_refl _) ⟨rfl, rfl⟩ (Int.le_refl _) rfl (Int.le_refl _) Hstok
    exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hstok', Htrm, Hstor, Hpvoff, Hrs_out,
      Hrs_unst, Hrs_clb, Hrnfl, Hloan, Hsdt, Hrole, Hphs, Hgtr, Hglq, Hcftie, Hps, Hip⟩
  · iexists s, cf, fp, ds, rnv, sv, hprev, steps, gc
    isplitr
    · ipureintro
      exact fun h1 h2 => absurd ⟨h1, h2⟩ hk
    isplitl [Hrn]
    · iexact Hrn
    isplitl [Hphys]
    · iexact Hphys
    isplitl [Hghost]
    · iexact Hghost
    iexact H

end rawnode_at

end EtcdGrove
end Perennial
