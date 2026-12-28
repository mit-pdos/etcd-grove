-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvRawnode.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/inv_rawnode.v` (at 857d09190), reworked on 2026-10-09.

**Raft v3.7 (2026-10-16, stage R5 of the retarget, `notes/decisions.md`, "The node layer over
pointer messages").** Ported from the old proof's file. What changed: `Pending.applyAck` and
`RNState`'s logs are over `EntryM` (the rename); the hard and soft state records (`HardSt`,
`hsAbs`, `nodeHardstate`, `hardstateVal`, ...) are `InvRaftPhys.lean`'s (stage R4); the two
local acknowledgements are message records (`appendAckM`, `applyAckM : MessageM`; the entries
of an apply acknowledgement are its `MsgSt.ents`); a pending step's message is a pointer
`stepsOnAdvance` holds, **owned** (`msgIn l □ st`, which `Advance` hands to `raft.Step`), with
`pendingRel γ id st p` the pure record (`pendSt`) plus, for a self-addressed response, its
`isMessage`; `pendingOwn` is gone (the apply acknowledgement's `Entries` capacity is inside
`msgIn`); `SelfMsgOk`/`isRaftMsg` are on the message's state; `prevHardSt` is a pointer to a
read-only hard state (`hsRO`, never `nil`); the message types `RawNode.Step` takes
(`netStepTypes`, `NetMsgOk`, now over the message's state), `DynNoSnap` (gone, stage U3c), `DynCCPreOp`/`DynCCPre`
and the records `RawNode.Propose`/`confChangeToMsg` build (`propEntryM`, `propMsgM`,
`ccEntryM`) moved here from the old specs (`RawNode__Step`, `RawNode__ApplyConfChange`,
`RawNode__Propose`), so that `InvNode.lean` and the specs share them.

**The `RawNode`, as its client sees it (2026-10-09)**

`ownRawNode γ rn id rs` is the one predicate for a `RawNode` (`rawnode.go`), and it is
**protocol-free**: its index `rs : RNState` is what the application sees -- the committed
log handed out so far (`delivered`), the entries handed out that it must still append to
storage (`unpersisted`), the local messages `Advance` will step (`steps`, opaque) and the
term. Inside are the struct, the `raft` it points to at some physical state `s`
(`ownRaftPhys`), the node's ghost state at some protocol state `ps` (`ownRaftGhost`,
`NStateRel s ps`), and the facts that tie `rs` to `s`: `isCommitted γ rs.delivered` with
`delivered` as long as `applying`, `rs.unpersisted = s.logst.unpersisted`, `StepsOk` for
the queue, and the term. The scope facts the specs took as premises until then are
conjuncts: the node is a voter of `γ.reCfg`, the configuration `ownRaftPhys` is about; no
snapshot is pending (handing one out is phase 2); synchronous storage writes; and (since
2026-10-17, `RNPv`; from 2026-10-10 pre-vote off; 2026-10-17 to 2026-10-25 pre-vote off in the
dynamic mode) in the dynamic mode a pre-candidate's campaign guard (`PreGuardF`), and
the term ceiling `rs.tc` (`NGhost.tc`): every queued message is of a term at most the node's or
the ceiling (`OutTermOk`), which `readyWithoutAccept` reports of the messages it hands out, and a
pre-candidate's next term is within it; the client raises it (`ownRawNode_raise_tc`) with the
budget before a step that may need more.

Until 2026-10-08 the predicate was `ownRawNode cfg rn id s rs`, indexed by the node's
`NState` and an `RNState` of the previous `SoftState`/`HardState` and the queue, with
the ghost state beside it in every spec; the specs exposed the protocol state
(`NStateRel`, `Step`, `ps.role`, `s.logst.applying`, ...). The previous `SoftState` and
`HardState` are now owned and unconstrained (`prevSoftSt` points to some `SoftState`,
read-only): no spec states them.

With synchronous storage writes `Ready`'s `acceptReady` queues the self-addressed
responses of `msgsAfterAppend`, a `MsgStorageAppendResp` and a `MsgStorageApplyResp`
into `stepsOnAdvance`, and `Advance` steps them. Until 2026-10-10 `Advance` was proved
only for a queue without self-addressed responses (the flag `RNState.advanceable`, which
no client could establish); now `pendingRel` records of each self-addressed response
what `Step`'s spec asks of it, as `ownRaftPhys` keeps it for `msgsAfterAppend`
(`AAMsgOk`, `InvRaftPhys.lean`), and `StepsOk` its term.

**The acknowledgement across a truncation (2026-10-10).** The queued
`MsgStorageAppendResp` acknowledges the last entry `e` of the log of the `Ready`, which
the storage holds once the application appended (`LogState.stored`). Any `Step` may come
between `Ready` and `Advance`; a `MsgApp` may truncate the log below `e` (lowering
`offsetInProgress`), and a later one, from a leader of a higher term that has `e`, may put
`e` back. The acknowledgement then hits, and is right: the log and `stored` both have
`e`, both have records (`logRecs`: `ownRaftGhost` keeps the log's, `ownRawNode` keeps
`stored`'s, `Hstrecs`), so by Log Matching `stored` is the log up to `e`
(`stored_agree`, `stableOk_of_stored`). So `StepsOk` asks only that `e` be the last
entry of `stored` (`PendingOk`), which no network step changes (`NetFrame` keeps `prev`
and `stored`), and `RawNode.Step` takes a `MsgApp` with a `Ready` outstanding. Until then
`PendingOk` asked `e.index < offsetInProgress`, which only the first truncation already
breaks. The log-side notions
`Ready`/`Advance` are proved with -- the next unstable entries, the committed entries to
apply, `acceptUnstable`, `stableTo` -- are pure functions of `LogState` in
`InvReadylog.lean`.

Lean notes: the Rocq records `hardstate.t`, `softstate.t`, `rnstate.t` and the
inductive `pending.t` are `HardSt`, `SoftSt`, `RNState`, `Pending` (`HardSt`/`SoftSt`
after the Go fields `prevHardSt`/`prevSoftSt`: `SoftState` is the Goose type of
`go_etcd_io.raft.v3`, opened here; they are the proofs' now, no spec mentions them); the
constructors `pending.self`, `pending.append_ack`, `pending.apply_ack` are
`Pending.self`, `.appendAck`, `.applyAck`. `hs_abs`, `node_hardstate`,
`node_softstate`, `hardstate_val`, `softstate_val`, `append_ack_msg`, `apply_ack_msg`,
`pending_rel`, `pending_own`, `own_RawNode` are `hsAbs`, `nodeHardstate`,
`nodeSoftstate`, `hardstateVal`, `softstateVal`, `appendAckMsg`, `applyAckMsg`,
`pendingRel`, `pendingOwn`, `ownRawNode`; the `EqDecision` instances are `deriving
DecidableEq`. (`hs_empty_abs`'s port `hsEmptyAbs` had no user and is gone, 2026-10-17.)
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.SnapshotHistory
public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiVocab
public import RaftNoAx.Proof.go_etcd_io.raft.v3.NetMsgOk
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvReadylog
-- (2026-10-14, reconfiguration stage B7 part 2) the ghost modes
public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepGhostMode
public import RaftNoAx.Proof.go_etcd_io.raft.v3.SnapConf
-- (2026-10-16, stage R5) `StepMsg`, `RestMsgOk` for `NetMsgOk`; `ccV2Of` for `DynCCPre`
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
public import RaftNoAx.Proof.go_etcd_io.raft.v3.CCApply
-- (D22l) `phsWit`, `phsNext`
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.CommitWit
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Term0
-- (2026-11-11, trace-check Q8 stage 1 slice 26n) a self-addressed message's token (`selfTok`)
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedRecvTok
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedConfExcl
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.DropWit

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! ## The RawNode's state -/

-- (2026-10-16, stage R5) `HardSt`, `SoftSt` are `InvRaftPhys.lean`'s (stage R4)

-- (2026-10-26, raft's signature, stage 1) `Pending` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `RNMode` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `SnapLoan` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `RNState` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

section defs
variable [GooseExts]

-- (2026-10-26, raft's signature, stage 1) `RNMode.isDyn` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- The ghost mode `raft.Step` keeps for a `RawNode` in mode `md`, with the ghost part `g`. -/
def RNMode.toG : RNMode → RGh → GMode
  | .static, _ => .static
  | .dyn dec c0 h0 _, g => .dyn dec c0 h0 g

theorem RNMode.toG_isDyn (md : RNMode) (g : RGh) : (md.toG g).isDyn = md.isDyn := by
  cases md <;> rfl

-- (2026-10-26, raft's signature, stage 1) `NoConfIn_prefix` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- A step in the mode of a `RawNode` (`RNMode.toG`), with the configuration index `ca`: the
mode afterwards is the node's at some `ca'`, moved only by a `MsgStorageApplyResp`, to at
most the new `applied` (`CidxMove`), and not at all in the static mode. -/
theorem RNMode.stepOut_ca {mode : RNMode} {ca : Nat} {cfg : CCState} {fp : List EntryM}
    {ds : DecMap} {c : CfgM} {id : w64} {m : MessageM} {s s' : NState} {md' : GMode}
    (H : (mode.toG ⟨ca, cfg, fp, ds⟩).StepOut c id m s s' md') (hs : m.Type' ≠ MsgSnap)
    (ha : m.Type' = MsgStorageAppendResp → s'.logst.applied = s.logst.applied) :
    ∃ ca', md' = mode.toG ⟨ca', cfg, fp, ds⟩ ∧ ca ≤ ca' ∧
      ca' ≤ max ca (uint.nat s'.logst.applied) ∧ (mode = .static → ca' = ca) ∧
      (m.Type' ≠ MsgStorageApplyResp → ca' = ca) := by
  cases mode with
  | static =>
    exact ⟨ca, H.1, Nat.le_refl _, Nat.le_max_left _ _, fun _ => rfl, fun _ => rfl⟩
  | dyn dec c0 h0 _ =>
    obtain ⟨g', Hcm, rfl, -⟩ := H
    rcases Hcm with h | h | ⟨hty, h⟩ | ⟨hty, h, -⟩
    · exact absurd h.1 hs
    · subst h
      exact ⟨ca, rfl, Nat.le_refl _, Nat.le_max_left _ _, fun h => (by cases h), fun _ => rfl⟩
    · subst h
      exact ⟨_, rfl, Nat.le_max_left _ _, Nat.le_refl _, fun h => (by cases h),
        fun hm => absurd hty hm⟩
    · exact absurd (ha hty) h

/-- (2026-10-28, stage U3c) A snapshot's step in the mode of a `RawNode`: the mode afterwards is the
node's at the same configuration index and configuration (a restore keeps them, `GMove`), with some
full prefix `fp'` (a restore's), the same at a pre-candidate (which no restore makes). -/
theorem RNMode.stepOut_snap {mode : RNMode} {ca : Nat} {cfg : CCState} {fp : List EntryM}
    {ds : DecMap} {c : CfgM} {id : w64} {m : MessageM} {s s' : NState} {md' : GMode}
    (H : (mode.toG ⟨ca, cfg, fp, ds⟩).StepOut c id m s s' md') (hs : m.Type' = MsgSnap) :
    ∃ fp' ds', md' = mode.toG ⟨ca, cfg, fp', ds'⟩ ∧ (s'.role = .preCandidate → fp' = fp) := by
  cases mode with
  | static => exact ⟨fp, ds, H.1, fun _ => rfl⟩
  | dyn dec c0 h0 _ =>
    obtain ⟨g', Hcm, rfl, -⟩ := H
    rcases Hcm with ⟨-, hci, hcf, -, hpc⟩ | h | ⟨hty, -⟩ | ⟨hty, -⟩
    · refine ⟨g'.fp, g'.decs, ?_, fun h => hpc h⟩
      cases g'
      simp only at hci hcf
      subst hci hcf
      rfl
    · subst h; exact ⟨fp, ds, rfl, fun _ => rfl⟩
    · rw [hs] at hty; simp [MsgSnap, MsgStorageApplyResp] at hty
    · rw [hs] at hty; simp [MsgSnap, MsgStorageAppendResp] at hty


-- (2026-10-16, stage R5) `hsAbs`, `nodeHardstate`, `nodeSoftstate`,
-- `hardstateVal`, `softstateVal` are `InvRaftPhys.lean`'s (stage R4)

/-- The two local messages, as `newStorageAppendRespMsg` and `newStorageApplyRespMsg`
build them (with synchronous writes and no pending snapshot). (2026-10-16, stage R5: the
message's scalars, `MessageM`; until then the Goose values `appendAckMsg`, `applyAckMsg sl`.
The apply acknowledgement's entries are its state's `ents`, `pendSt`.) -/
def appendAckM (id t : w64) (e : entryID) : MessageM :=
  MessageM.mk MsgStorageAppendResp id LocalAppendThread t e.term' e.index' (W64 0) (W64 0) false
    (W64 0)

def applyAckM (id : w64) : MessageM :=
  MessageM.mk MsgStorageApplyResp id LocalApplyThread (W64 0) (W64 0) (W64 0) (W64 0) (W64 0) false
    (W64 0)

/-- A self-addressed response as `Advance` steps it (2026-10-10): what `Step`'s spec asks
of a `MsgVoteResp`, `MsgPreVoteResp` or `MsgAppResp` to the node itself, beyond its
term's bound (`PendingOk`) -- from and to the node, a nonzero term, no entries and no
context (`nil`), and a `MsgAppResp` that does not reject. `AAMsgOk` (`InvRaftPhys.lean`)
of a self-addressed message of `msgsAfterAppend`, without the term bound. (2026-10-16, stage
R5: on the message's state; "no entries and no context" is `st.ents = []`, `st.ctx = []`.) -/
def SelfMsgOk (id : w64) (st : MsgSt) : Prop :=
  (st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgVoteResp ∨ st.msg.Type' = MsgPreVoteResp) ∧
  st.msg.From' = id ∧ st.msg.To' = id ∧ st.msg.Term' ≠ W64 0 ∧ st.ents = [] ∧
  st.ctx = [] ∧ (st.msg.Type' = MsgAppResp → st.msg.Reject' = false)

/-- A self-addressed message of `msgsAfterAppend` is `SelfMsgOk` (2026-10-16, stage R5). -/
theorem AAMsgOk.selfMsgOk {id t : w64} {st : MsgSt} (H : AAMsgOk id t st)
    (Hto : st.msg.To' = id) : SelfMsgOk id st := by
  obtain ⟨Hty, Hfr, Hself⟩ := H
  obtain ⟨H1, H2, H3, H4, -⟩ := Hself Hto
  exact ⟨Hty, Hfr, Hto, H1, H2, H3, H4⟩

/-- The pending step `acceptReady` queues for a self-addressed message. -/
def selfPending (m : MessageM) : Pending :=
  .self (decide (m.Type' = MsgPreVoteResp)) m.Term'

/-- The message state of a pending step (2026-10-16, stage R5): `st` is the message
`acceptReady` queued for `p` -- a self-addressed response `SelfMsgOk` of the term and type
`p` records; or exactly the acknowledgement `newStorageAppendRespMsg`/`newStorageApplyRespMsg`
builds (no snapshot, context or responses; the apply acknowledgement's entries the committed
entries handed out). -/
def pendSt (id : w64) (st : MsgSt) : Pending → Prop
  | .self pv t => SelfMsgOk id st ∧ st.msg.Term' = t ∧ pv = decide (st.msg.Type' = MsgPreVoteResp)
  | .appendAck t _ e sn => st = ⟨appendAckM id t (e.getD (entryID.mk (W64 0) (W64 0))), [], sn, [], []⟩
  | .applyAck ce => st = ⟨applyAckM id, ce, none, [], []⟩

/-! ## The queue `Advance` is proved for

What `Advance` needs of the queue it steps, at the state `s` it is called in, stated so
that `Ready` establishes it and a `Propose`, `Step`, `Tick` or `Campaign` in between
keeps it (`stepsOk_mono_le`). -/

/-- A queued `MsgStorageApplyResp`: its entries end at or below `committed` (`Step`'s
premise, `appliedTo`'s guard) and at or below `applying` (so that its `appliedTo` does
not move `applying`, to which `RNState.delivered` is tied). -/
def ApplyAckOk (s : NState) (p : Pending) : Prop :=
  match p with
  | .applyAck ce => ∀ e, ce.getLast? = some e →
      uint.Z e.Index' ≤ uint.Z s.logst.committed ∧ uint.Z e.Index' ≤ uint.Z s.logst.applying
  | _ => False

/-- One queued message, steppable at `s`: a self-addressed response not from a later
term than `s`'s -- one later for a pre-vote response, which a pre-campaign sends at the
next term -- (2026-10-10; what else `Step` asks of it is `pendingRel`'s); a
`MsgStorageAppendResp` not from a later term that acknowledges the last entry of what
the storage holds (`stored`, 2026-10-10: the log of the `Ready` that queued it); or an
`ApplyAckOk` `MsgStorageApplyResp`. The acknowledgement's `StableOk` is not a fact of
`s` alone: with the records of `stored` (`ownRawNode`'s `Hstrecs`) and of the log
(`ownRaftGhost`), Log Matching gives it whenever the acknowledgement hits
(`stableOk_of_stored`). Until 2026-10-10 the second fact was `e.index < offsetInProgress`
(with nothing unpersisted and no snapshot pending, `StableOk` outright), which a
truncating `MsgApp` breaks, so `RawNode.Step` took a `MsgApp` only with an empty queue. -/
def PendingOk (s : NState) (p : Pending) : Prop :=
  match p with
  | .self pv t => uint.Z t ≤ uint.Z s.term + (if pv then 1 else 0) ∧
      -- (2026-10-17; 2026-10-10 to 2026-10-17: with pre-vote off, not a pre-vote response) a
      -- pre-vote response within the term ceiling (`OutTermOk`)
      (pv = true → uint.Z t ≤ uint.Z s.gh.tc)
  | .appendAck t b e _ => uint.Z t ≤ uint.Z s.term ∧
      -- (D22 S-d3b) the last of what the storage holds after the `Ready`'s boundary `b` (not the
      -- log's current one, which a restore moves), and the term past `0` (the entry's record and
      -- the term bound of the log, at the `Ready`): an acknowledgement of term `0` would be a
      -- local message, of the current term whatever it is
      ∀ x, e = some x → plogLast b s.logst.stored = x ∧ 1 ≤ uint.Z t
  | .applyAck _ => ApplyAckOk s p

/-- The queue, in `acceptReady`'s order: the self-addressed responses (2026-10-10), then
the `MsgStorageAppendResp`, if any, then `ApplyAckOk` ones. Until 2026-10-09
`AdvanceOk`, a premise of `Advance`'s spec; until 2026-10-10 without self-addressed
responses (`RNState.advanceable`). It is stated on `s`'s term, `committed`, `applying`,
`prev` and `stored` only (`stepsOk_mono_le`), so that any step keeps it -- since
2026-10-10 a truncating `MsgApp`'s too (`PendingOk`). -/
def StepsOk (s : NState) : List Pending → Prop
  | [] => True
  | .self pv t :: rest => PendingOk s (.self pv t) ∧ StepsOk s rest
  | .appendAck t b e sn :: rest => PendingOk s (.appendAck t b e sn) ∧ ∀ p ∈ rest, ApplyAckOk s p
  | .applyAck ce :: rest => ∀ p ∈ Pending.applyAck ce :: rest, ApplyAckOk s p

theorem applyAckOk_mono (s s' : NState) (p : Pending)
    (Hc : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (Ha : s'.logst.applying = s.logst.applying) :
    ApplyAckOk s p → ApplyAckOk s' p := by
  cases p with
  | applyAck ce =>
    intro H e He
    have := H e He
    rw [Ha]
    omega
  | _ => intro H; exact H

/-- A queue of `MsgStorageApplyResp`s only. -/
theorem stepsOk_of_applyAcks (s : NState) (l : List Pending)
    (H : ∀ p ∈ l, ApplyAckOk s p) : StepsOk s l := by
  match l, H with
  | [], _ => trivial
  | .self _ _ :: _, H => exact (H _ List.mem_cons_self).elim
  | .appendAck _ _ _ _ :: _, H => exact (H _ List.mem_cons_self).elim
  | .applyAck _ :: _, H => exact H

/-- `StepsOk` survives a step that moves the term up (a campaign, a message of a higher
term: `TermStep`), keeps `applying`, `prev` and `stored` (`NetFrame`, `LocalFrame`) and
does not move `committed` back: a queued `MsgStorageAppendResp` of an older term is still
not from a later one, and a queued self-addressed response neither. (Until 2026-10-10 it
also asked that `offsetInProgress` not move back, which a truncating `MsgApp` does.) -/
theorem stepsOk_mono_le (s s' : NState) (steps : List Pending)
    (Ht : uint.Z s.term ≤ uint.Z s'.term)
    (Hst : s'.logst.prev = s.logst.prev ∧ s'.logst.stored = s.logst.stored)
    (Hc : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (Ha : s'.logst.applying = s.logst.applying)
    (Htc : uint.Z s.gh.tc ≤ uint.Z s'.gh.tc) :
    StepsOk s steps → StepsOk s' steps := by
  have Hall : ∀ l : List Pending, (∀ p ∈ l, ApplyAckOk s p) → ∀ p ∈ l, ApplyAckOk s' p :=
    fun l H p Hp => applyAckOk_mono s s' p Hc Ha (H p Hp)
  induction steps with
  | nil => intro _; trivial
  | cons p rest IH =>
    cases p with
    | self pv t =>
      intro ⟨⟨H1, H1'⟩, H2⟩
      exact ⟨⟨by omega, fun h => Int.le_trans (H1' h) Htc⟩, IH H2⟩
    | appendAck t b e sn =>
      intro ⟨⟨H1, H2⟩, Hr⟩
      refine ⟨⟨by omega, ?_⟩, Hall rest Hr⟩
      rw [Hst.2]; exact H2
    | applyAck ce =>
      intro H; exact Hall _ H

/-- `StepsOk` survives a step that keeps the term, `applying`, `prev` and `stored` and
does not move `committed` back -- a `Propose`'s (`LocalStepOk`, `Step.commit_mono`), or
the application's append (`ownRawNode_appended`). -/
theorem stepsOk_mono (s s' : NState) (steps : List Pending)
    (Ht : s'.term = s.term)
    (Hst : s'.logst.prev = s.logst.prev ∧ s'.logst.stored = s.logst.stored)
    (Hc : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (Ha : s'.logst.applying = s.logst.applying)
    (Htc : uint.Z s.gh.tc ≤ uint.Z s'.gh.tc) :
    StepsOk s steps → StepsOk s' steps :=
  stepsOk_mono_le s s' steps (by rw [Ht]; exact Int.le_refl _) Hst Hc Ha Htc

/-- (2026-10-17) The term ceiling of a step that keeps the ghost state (`stepsOk_mono_le`). -/
theorem tc_le_of_gh {s s' : NState} (h : s'.gh = s.gh) : uint.Z s.gh.tc ≤ uint.Z s'.gh.tc := by
  simp [h]

/-- What the storage holds agrees with the log up to an entry both have (2026-10-10):
Log Matching between two logs with records (`RecsAgree`, `logRecs_agree`), one of
which -- `L`, the log of the last `Ready`, which the storage holds -- ends at `e`. This
is why an acknowledgement of `e` that hits (`StableHit`: the log has `e.term` at
`e.index`) moves stable only entries the storage has, even after `MsgApp`s truncated
the log below `e` and put `e` back. -/
theorem stored_agree (b : entryID) (L F : List EntryM) (e : entryID)
    (HL : PlogWf b L) (HF : PlogWf b F) (HRA : RecsAgree b L b F)
    (Hlast : plogLast b L = e) (Ht : plogTermAt b F e.index' = some e.term') :
    L = F.take (uint.Z e.index' - uint.Z b.index').toNat := by
  have Hli := plogLast_index b L HL
  rw [Hlast] at Hli
  unfold plogLastIndexZ at Hli
  have Hn : (uint.Z e.index' - uint.Z b.index').toNat = L.length := by omega
  rw [Hn]
  have HtL : plogTermAt b L e.index' = some e.term' := by
    cases Hl : L.getLast? with
    | none =>
      have HL0 : L = [] := List.getLast?_eq_none_iff.mp Hl
      subst HL0
      simp only [plogLast, List.getLast?_nil] at Hlast
      subst Hlast
      exact plogTermAt_base _ _
    | some x =>
      have Hk := getLast?_some_getElem? L x Hl
      have He : e = entId x := by rw [← Hlast]; simp [plogLast, Hl]
      subst He
      have Hx := HL _ _ Hk
      have Hpos : 0 < L.length := by
        cases L with
        | nil => simp at Hl
        | cons _ _ => simp
      exact plogTermAt_lookup b L _ _ x Hk (by simp only [entId]; push_cast at Hx ⊢; omega)
  have Hm := plog_match_down b L b F e.index' (PlogWf_wfR _ _ HL) (PlogWf_wfR _ _ HF) HRA
    (by rw [HtL]; rfl) (by rw [HtL, Ht])
  apply List.ext_getElem?
  intro k
  by_cases hk : k < L.length
  · obtain ⟨y, Hy⟩ : ∃ y, L[k]? = some y := ⟨_, List.getElem?_eq_getElem hk⟩
    have Hyi := HL k y Hy
    push_cast at Hyi
    have := uint_Z_lt e.index'
    have Hj := Hm y.Index' (by omega) (by omega) (by omega)
    rw [plogTermAt_lookup b L _ k y Hy (by push_cast; omega)] at Hj
    obtain ⟨z, Hz, Hzi, Hzt⟩ := plogTermAt_some_entry b F _ _ (PlogWf_wfR _ _ HF) Hj.symm
      (by omega)
    have Hkz : (uint.Z y.Index' - uint.Z b.index' - 1).toNat = k := by omega
    rw [Hkz] at Hz
    obtain ⟨Hyz, -⟩ := HRA k k y z Hy Hz (by omega) (by omega) Hzt.symm Hzi.symm
    rw [Hy, List.getElem?_take_of_lt hk, Hz, Hyz]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- The head of a `StepsOk` queue is steppable now, and the rest is `StepsOk`. -/
theorem stepsOk_cons (s : NState) (p : Pending) (rest : List Pending) :
    StepsOk s (p :: rest) → PendingOk s p ∧ StepsOk s rest := by
  cases p with
  | self pv t => exact id
  | appendAck t b e sn =>
    intro ⟨Hh, Hr⟩
    exact ⟨Hh, stepsOk_of_applyAcks s rest Hr⟩
  | applyAck ce =>
    intro H
    exact ⟨H _ List.mem_cons_self,
      stepsOk_of_applyAcks s rest (fun q Hq => H q (List.mem_cons_of_mem _ Hq))⟩

/-- After a storage acknowledgement, the queue holds no self-addressed response. -/
theorem stepsOk_ack_noself (s : NState) (p : Pending) (rest : List Pending)
    (Hp : ∀ pv t, p ≠ .self pv t) :
    StepsOk s (p :: rest) → ∀ pv t, Pending.self pv t ∉ rest := by
  cases p with
  | self pv t => exact absurd rfl (Hp pv t)
  | appendAck t b e sn =>
    intro ⟨_, Hr⟩ pv t' Hm
    exact Hr _ Hm
  | applyAck ce =>
    intro H pv t' Hm
    exact H _ (List.mem_cons_of_mem _ Hm)


/-- (D22 S-d3b, 2026-10-21) `StepsOk` across a step that need not keep the log's boundary (a
restore's): it is stated on `stored`, not on `prev` (`PendingOk`). -/
theorem stepsOk_mono_st (s s' : NState) (steps : List Pending)
    (Ht : uint.Z s.term ≤ uint.Z s'.term)
    (Hsd : s'.logst.stored = s.logst.stored)
    (Hc : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (Ha : s'.logst.applying = s.logst.applying)
    (Htc : uint.Z s.gh.tc ≤ uint.Z s'.gh.tc) :
    StepsOk s steps → StepsOk s' steps := by
  have Hall : ∀ l : List Pending, (∀ p ∈ l, ApplyAckOk s p) → ∀ p ∈ l, ApplyAckOk s' p :=
    fun l H p Hp => applyAckOk_mono s s' p Hc Ha (H p Hp)
  induction steps with
  | nil => intro _; trivial
  | cons p rest IH =>
    cases p with
    | self pv t =>
      intro ⟨⟨H1, H1'⟩, H2⟩
      exact ⟨⟨by omega, fun h => Int.le_trans (H1' h) Htc⟩, IH H2⟩
    | appendAck t b e sn =>
      intro ⟨⟨H1, H2⟩, Hr⟩
      refine ⟨⟨by omega, ?_⟩, Hall rest Hr⟩
      rw [Hsd]; exact H2
    | applyAck ce =>
      intro H; exact Hall _ H

/-- (D22 S-d3b) A queued storage acknowledgement of a `StepsOk` queue is `PendingOk` (there is at
most one, and it is followed by apply acknowledgements only). -/
theorem stepsOk_ack {s : NState} {steps : List Pending} {t : w64} {b : entryID}
    {e : Option entryID} {sn : Option SnapshotM} (H : StepsOk s steps)
    (hm : Pending.appendAck t b e sn ∈ steps) : PendingOk s (.appendAck t b e sn) := by
  induction steps with
  | nil => cases hm
  | cons p rest IH =>
    cases p with
    | self pv t' =>
      rcases List.mem_cons.1 hm with h | h
      · cases h
      · exact IH H.2 h
    | appendAck t' b' e' sn' =>
      rcases List.mem_cons.1 hm with h | h
      · cases h; exact H.1
      · exact (H.2 _ h).elim
    | applyAck ce =>
      exact (H _ hm).elim

/-- (D22 S-d3b) The term of a queued storage acknowledgement, after a step that does not move the
term back, is the term before when it is the term after. -/
theorem ack_term_back {t : w64} {s s' : NState} (h1 : uint.Z t ≤ uint.Z s.term)
    (h2 : uint.Z s.term ≤ uint.Z s'.term) (h3 : s'.term = t) : s.term = t := by
  rw [h3] at h2
  exact uint_Z_inj.mp (by omega)

/-! ## The messages of the `RawNode`/`node` API (2026-10-16, stage R5)

Moved here from the old specs (`RawNode__Step.lean`, `RawNode__ApplyConfChange.lean`,
`RawNode__Propose.lean`, `node`'s): `InvNode.lean` and the specs share them. -/

-- (2026-10-26, raft's signature, stage 1) `netStepTypes` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `UnstampedType` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `NetMsgOk` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `NetMsgOk.resps` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

omit [GooseExts] in
theorem netStepTypes_nonneg {t : w32} (h : t ∈ netStepTypes) : 0 ≤ sint.Z t := by
  simp only [netStepTypes, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

omit [GooseExts] in
theorem netStepTypes_ne_prop {t : w32} (h : t ∈ netStepTypes) : t ≠ MsgProp := by
  intro he
  rw [he] at h
  simp [netStepTypes, MsgProp, MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat,
    MsgHeartbeatResp, MsgReadIndex, MsgReadIndexResp, MsgTimeoutNow, MsgTransferLeader,
    MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgPreVote, MsgPreVoteResp, MsgSnap] at h

theorem netStepTypes_stepMsg {m : MessageM} (h : m.Type' ∈ netStepTypes) : StepMsg m := by
  simp only [StepMsg, stepMsgTypes]
  simp only [netStepTypes, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]


/-! ### What a sender in the no-snapshot mode promises the receiver (2026-10-19, D21 M2r)

A message a `Ready` hands out in the cluster's no-snapshot mode is `SentMsgOk` (`isRaftMsg`'s
clause, `InvRaftPhys.lean`): at the node it is addressed to, every clause of `NetMsgOk` but for a
forwarded proposal, which `node.Step` takes as `fwdP` (D21g (A)). -/


-- (2026-10-26, raft's signature, stage 1) `SentMsgOk.ne_timeoutNow` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `SentMsgOk.ne_transferLeader` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `NetMsgOk.of_sent` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- (2026-12-01, #66 T3, helper s) An append request or a snapshot from the network is addressed to
the node (what its F3's acknowledgement names). -/
theorem NetMsgOk.to_app_snap {id : w64} {st : MsgSt} (h : NetMsgOk id st)
    (ht : st.msg.Type' = MsgApp ∨ st.msg.Type' = MsgSnap) : st.msg.To' = id := by
  refine (h.2.1 ?_).1
  intro hu
  rcases ht with ht | ht <;> rw [ht] at hu <;>
    rcases hu with hu | hu | hu | hu | hu <;>
    simp [MsgApp, MsgSnap, MsgReadIndex, MsgTransferLeader, MsgForgetLeader, MsgUnreachable,
      MsgSnapStatus] at hu

/-- What `raft.Step` takes of the types it was extended to last (`RestMsgOk`), from
`NetMsgOk` and the bound on the terms of a `MsgTimeoutNow`. -/
theorem NetMsgOk.restMsgOk {id : w64} {s : NState} {st : MsgSt}
    (h : NetMsgOk id st)
    (ht : st.msg.Type' = MsgTimeoutNow →
      uint.Z s.term + 1 < 2 ^ 64 ∧ uint.Z st.msg.Term' + 1 < 2 ^ 64 ∧
      uint.Z s.logst.fl ≤ uint.Z s.logst.applied) :
    -- (raft-final, 2026-10-29, U9: until then also a transfer request only with leader transfer
    -- on, `hx`)
    RestMsgOk s st.msg st.ents st.ctx := by
  obtain ⟨-, -, Hun, -, -, -, Htl, -⟩ := h
  refine ⟨fun h' => Hun ?_ ?_, ht, fun h' => Htl h'⟩
  · rcases h' with h' | h' | h'
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr (.inl h')))
    · exact .inr (.inr (.inr (.inr h')))
  · rcases h' with h' | h' | h' <;> rw [h'] <;> simp [MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTransferLeader]

-- (2026-10-28, stage U3c) `DynNoSnap` (the dynamic mode took no snapshot message, from 2026-10-14,
-- stage B7 part 2) is gone: `RawNode.Step` takes a `MsgSnap` in either mode.

-- (2026-10-26, raft's signature, stage 1) `DynCCPreOp` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- The dynamic mode's premises of `ApplyConfChange` (2026-10-14, stage B7 part 2), at the change
`o` the application passes: it is the decoded change (`dec`, from the entry and the log before
it) of the next conf-change entry `e` of the committed log handed out, at position `k` (log index
`k + 1`), past every applied one (`capplied ≤ k`, none in between: in order, once); it applies to
the configuration in use (`ccStepB`: no `confchange` error, fewer than `2^62` tracked ids -- Go
panics otherwise). (Until 2026-10-29, stage U5, also its result no auto-leave joint configuration:
`appliedTo`'s automatic leave was out of `raft.Step`'s scope.) -/
def DynCCPre (dec : CCDec) (rs : RNState) (o : ConfChangeIM) (k : Nat) (e : EntryM)
    (cs' : CCState) : Prop :=
  DynCCPreOp dec rs.delivered rs.capplied rs.cfg (ccV2Of o) k e cs'

-- (2026-10-26, raft's signature, stage 1) `propEntryM` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (U8 v2, 2026-10-29) `propMsgM` and `ccEntryM` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`
-- (`confChangeToMsg`'s spec, raft's level, names them).

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

-- (2026-10-16, stage R5) `pendingOwn` (the capacity of a `MsgStorageApplyResp`'s `Entries`)
-- is gone: a pending step's message is owned (`msgIn`, `ownRawNode`'s `Hpend`), capacity
-- included.

-- (U8 v2, 2026-10-29) `ownRaftLog_last_bound` moved to `InvRaftPhys.lean` (`raft.appliedTo`'s).

/-- The in-progress part of the log is a prefix of what the storage will hold
(`LogPersistRel`): the log and `stored` agree below `offsetInProgress`. -/
theorem persistRel_agree {prev : entryID} {sents uents stored : List EntryM} {ip : w64}
    (H : LogPersistRel sents uents
      (uint.Z ip - (uint.Z prev.index' + (sents.length : Int) + 1)) stored)
    (Hip1 : uint.Z prev.index' + (sents.length : Int) + 1 ≤ uint.Z ip)
    (Hip2 : uint.Z ip ≤ uint.Z prev.index' + (sents.length : Int) + 1 + (uents.length : Int))
    (j : w64) (hj1 : uint.Z prev.index' < uint.Z j) (hj2 : uint.Z j < uint.Z ip) :
    plogTermAt prev (sents ++ uents) j = plogTermAt prev stored j := by
  obtain ⟨Hpre, -⟩ := H
  have h1 : ¬ uint.Z j < uint.Z prev.index' := by omega
  have h2 : ¬ uint.Z j = uint.Z prev.index' := by omega
  unfold plogTermAt
  simp only [h1, h2, ↓reduceIte]
  congr 1
  generalize hk : (uint.Z j - uint.Z prev.index' - 1).toNat = k
  generalize hn : (uint.Z ip - (uint.Z prev.index' + (sents.length : Int) + 1)).toNat = n at Hpre
  have Hkl : k < (sents ++ uents.take n).length := by
    simp only [List.length_append, List.length_take]
    omega
  have H1 : (sents ++ uents)[k]? = (sents ++ uents.take n)[k]? := by
    by_cases hks : k < sents.length
    · rw [List.getElem?_append_left hks, List.getElem?_append_left hks]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_take_of_lt (by simp only [List.length_append, List.length_take] at Hkl; omega)]
  rw [H1]
  obtain ⟨tl, htl⟩ := Hpre
  rw [← htl, List.getElem?_append_left Hkl]

/-- (D22 S-d3b, 2026-10-21) The log and what the storage will hold agree below
`offsetInProgress`, with no snapshot pending or one in progress (`Hpersist`, `SipOk`:
`LogPersistRel`, `persistRel_agree`); and the boundary is at most the commit index. -/
theorem ownRaftLog_persistRel (l : Loc) (ls : LogState) :
    ⊢ ownRaftLog (GF := GF) l ls -∗
      ⌜uint.Z ls.prev.index' ≤ uint.Z ls.committed ∧
        ((ls.snap = none ∨ ls.sip = true) →
          ∀ j : w64, uint.Z ls.prev.index' < uint.Z j → uint.Z j < uint.Z ls.inprogress →
            plogTermAt ls.prev (ls.sents ++ ls.uents) j = plogTermAt ls.prev ls.stored j)⌝ ∗
      ownRaftLog l ls := by
  iintro H0
  iNamed H0
  isplitr
  · ipureintro
    refine ⟨Happlied.1, fun Hc j h1 h2 => ?_⟩
    have Hrel : LogPersistRel ls.sents ls.uents
        (uint.Z ls.inprogress - uint.Z lv.unstable'.offset') ls.stored := by
      rcases Hc with Hc | Hc
      · exact (Hpersist Hc).rel
      · exact Hprel.1 Hc
    rw [Hoffset] at Hrel Hipb
    exact persistRel_agree Hrel Hipb.1 Hipb.2 j h1 h2
  · iapply ownRaftLog_intro (sn := ls.sn) l lv lv.storage' σ _ _ ls rfl Hcm Hap Hidx Hnowrap Hstore Hoffset
      Happlied Hpapplied Hcommitted Hapg Hip Hipb Hpersist Happlying
      Hpaused Hasz Hamx Hstor Hpend Hfl Hsip Hsipn Hlent Hq Hprel Hsat Hfr rfl rfl rfl rfl rfl $$ Hl HisStorage HStorage Husnap Hpksn Hkcert Huents
      Huents_cap Hl_logger Hu_logger

/-- ... read through the struct. -/
theorem ownRaftPhysC_persistRel (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed ∧
        ((s.logst.snap = none ∨ s.logst.sip = true) →
          ∀ j : w64, uint.Z s.logst.prev.index' < uint.Z j →
            uint.Z j < uint.Z s.logst.inprogress →
            plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) j =
              plogTermAt s.logst.prev s.logst.stored j)⌝ ∗
      ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_persistRel _ _ $$ Hlog with ⟨%Hb, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro; exact Hb

/-- The in-progress boundary is at least `1` (`Hipb`: at least `offset`, past the log's boundary). -/
theorem ownRaftPhysC_inprogress_pos (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜1 ≤ uint.nat s.logst.inprogress⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_ready_wf _ _ $$ Hlog with ⟨%Hw, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro
  have h0 : (0 : Int) ≤ uint.Z s.logst.prev.index' := by word
  have := Hw.1.1
  have h1 : (1 : Int) ≤ uint.Z s.logst.inprogress := by omega
  unfold uint.nat; unfold uint.Z at h1; omega

/-- (2026-12-01, #66 T3b) ... read through the struct: a pending snapshot is the log's boundary. -/
theorem ownRaftPhysC_snapPrev (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜∀ y, s.logst.snap = some y → s.logst.prev = y⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_snap_facts _ _ $$ Hlog with ⟨%Hb, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro; exact fun y hy => (Hb.2.2.2 y hy).1

/-- (2026-10-28, stage U4a) ... read through the struct: `applying` at most the commit index. -/
theorem ownRaftPhysC_applying (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜uint.Z s.logst.applying ≤ uint.Z s.logst.committed⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hb, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro; exact Hb.2.1

/-- (2026-11-01, durability stage II (i)) **What a `Ready` cuts from**: with no snapshot pending, the
log's in-progress prefix (`offsetInProgress - offset` unstable entries after the stable ones) is a
prefix of what the storage will hold, all of it when everything is in progress (`LogPersistRel`),
`offsetInProgress` between the offset and the end, the entries numbered from the boundary. What makes
the batch of the unstable entries not yet handed out, appended to the recorded durable state, the
full log (`durFull_cut`); `ownRawNodeReady` keeps it of the state before the hand-out. -/
def PersistCut (ls : LogState) : Prop :=
  ls.snap = none →
    LogPersistRel ls.sents ls.uents (uint.Z ls.inprogress - logOffset ls) ls.stored ∧
    logOffset ls ≤ uint.Z ls.inprogress ∧
    uint.Z ls.inprogress ≤ logOffset ls + (ls.uents.length : Int) ∧
    LogIndicesOk ls.prev (ls.sents ++ ls.uents)

/-- (durability stage II (i)) The log's `PersistCut`, from the persistence invariant (`Hpersist`). -/
theorem ownRaftLog_persistCut (l : Loc) (ls : LogState) :
    ⊢ ownRaftLog (GF := GF) l ls -∗ ⌜PersistCut ls⌝ ∗ ownRaftLog l ls := by
  iintro H0
  iNamed H0
  isplitr
  · ipureintro
    intro Hc
    have Hrel := (Hpersist Hc).rel
    rw [Hoffset] at Hrel Hipb
    exact ⟨Hrel, Hipb.1, Hipb.2, Hidx⟩
  · iapply ownRaftLog_intro (sn := ls.sn) l lv lv.storage' σ _ _ ls rfl Hcm Hap Hidx Hnowrap Hstore Hoffset
      Happlied Hpapplied Hcommitted Hapg Hip Hipb Hpersist Happlying
      Hpaused Hasz Hamx Hstor Hpend Hfl Hsip Hsipn Hlent Hq Hprel Hsat Hfr rfl rfl rfl rfl rfl $$ Hl HisStorage HStorage Husnap Hpksn Hkcert Huents
      Huents_cap Hl_logger Hu_logger

/-- ... read through the struct. -/
theorem ownRaftPhysC_persistCut (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ⌜PersistCut s.logst⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_persistCut _ _ $$ Hlog with ⟨%Hb, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro; exact Hb

/-- (2026-11-30, #66 tier 2, T2 stage 2: F2) A leader's `LastTermOk` from its last entry's term (the
caller's ghost state, `ownStepGhost_lastTerm`), the log well-formed. -/
theorem ownRaftPhysC_lastTerm (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState)
    (H : s.role = .leader → (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)).term' = s.term) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.role = .leader → LastTermOk s.logst s.term⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro Hp
  icases ownRaftPhysC_log_same c r id s $$ Hp with ⟨Hlog, Hback⟩
  icases ownRaftLog_wf _ _ $$ Hlog with ⟨%Hw, Hlog⟩
  ihave Hp := Hback $$ Hlog
  iframe Hp
  ipureintro; exact fun hl => LastTermOk.of_plogLast Hw (H hl)

theorem ownRaftPhys_lastTerm (cfg : GSet w64) (r : Loc) (id : w64) (s : NState)
    (H : s.role = .leader → (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)).term' = s.term) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ⌜s.role = .leader → LastTermOk s.logst s.term⌝ ∗ ownRaftPhys cfg r id s := by
  iintro Hp
  icases ownRaftPhys_log_same cfg r id s $$ Hp with ⟨Hlog, Hback⟩
  icases ownRaftLog_wf _ _ $$ Hlog with ⟨%Hw, Hlog⟩
  ihave Hp := Hback $$ Hlog
  iframe Hp
  ipureintro; exact fun hl => LastTermOk.of_plogLast Hw (H hl)

-- (U8 v2, 2026-10-29) `ownRaftPhysC_last_bound` moved to `InvRaftPhys.lean` (`raft.appliedTo`'s).

/-- The log's `applied ≤ applying ≤ committed`, read through the struct. -/
theorem ownRaftPhysC_logwf (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜uint.Z s.logst.applied ≤ uint.Z s.logst.applying ∧
        uint.Z s.logst.applying ≤ uint.Z s.logst.committed⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_ready_wf _ _ $$ Hlog with ⟨%Hw, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro; exact Hw.2

/-- (D19i part 1) The floor and `applied` (`RNState.flw`): the floor is at most `applied` unless
raised; and `applied` lags `applying` only while an apply acknowledgement up to `applying` is
queued for `Advance` (so `Advance` leaves `applied` at least `applying`, at least the floor). -/
def RNFl (rs : RNState) (s : NState) : Prop :=
  (rs.flw = false → uint.Z s.logst.fl ≤ uint.Z s.logst.applied) ∧
  (uint.Z s.logst.applied < uint.Z s.logst.applying →
    ∃ ce e, Pending.applyAck ce ∈ rs.steps ∧ ce.getLast? = some e ∧
      uint.Z s.logst.applying ≤ uint.Z e.Index')

/-- `RNFl` across a step that keeps the floor, `applying`, the queue and the flag, and does not
move `applied` back. -/
theorem RNFl.keep {rs rs' : RNState} {s s' : NState} (h : RNFl rs s)
    (hfl : s'.logst.fl = s.logst.fl) (hap : uint.Z s.logst.applied ≤ uint.Z s'.logst.applied)
    (hag : s'.logst.applying = s.logst.applying)
    (hw : rs'.flw = rs.flw := by rfl) (hst : rs'.steps = rs.steps := by rfl) : RNFl rs' s' := by
  refine ⟨fun hf => ?_, fun hlt => ?_⟩
  · have := h.1 (hw ▸ hf); rw [hfl]; omega
  · rw [hag] at hlt ⊢; rw [hst]; exact h.2 (by omega)

/-- (2026-10-28, stage U0) A node with a snapshot pending is a follower. -/
def SnapFol (s : NState) : Prop := s.logst.snap ≠ none → s.role = .follower

/-- `SnapFol` across a step that, if it ends at a non-follower with a snapshot pending, started at
one (`SnapRoleBack`). -/
theorem SnapFol.step {s s' : NState} (H : SnapFol s) (h : SnapRoleBack s s') : SnapFol s' :=
  fun hsn => Classical.byContradiction fun hr => (h hr hsn).1 (H (h hr hsn).2)

/-- (2026-10-17) The pre-vote scope and the term ceiling, as `ownRawNode` keeps them: (2026-10-25,
T-M M2b; from 2026-10-17 pre-vote off in the dynamic mode) in the dynamic mode a pre-candidate's
campaign guard (`PreGuardF`, at the ghost part's full prefix `fp`); the ceiling `rs.tc` the
struct's (`NGhost.tc`), at least the term, and one past it at a pre-candidate (a won pre-vote
campaigns at `term + 1`: the pre-campaign's budget). -/
def RNPv (rs : RNState) (fp : List EntryM) (s : NState) : Prop :=
  (rs.mode.isDyn = true → PreGuardF fp s) ∧ rs.tc = s.gh.tc ∧
  uint.Z s.term ≤ uint.Z s.gh.tc ∧
  (s.role = .preCandidate → uint.Z s.term + 1 ≤ uint.Z s.gh.tc) ∧
  -- (2026-10-28, stage U0) a node with a snapshot pending is a follower (`SnapFol`): `hup` checks
  -- `promotable`, and a restore makes a follower (`SnapRoleBack`); `appliedSnap`'s rebuild needs it
  SnapFol s

/-- The guard as the mode's (`GMode.Guard`), at the ghost part over `fp`. -/
theorem RNPv.guard {rs : RNState} {fp : List EntryM} {s : NState} (H : RNPv rs fp s) (ca : Nat)
    (cfg : CCState) {ds : DecMap} : (rs.mode.toG ⟨ca, cfg, fp, ds⟩).Guard s := by
  have H1 := H.1
  revert H1
  cases rs.mode with
  | static => intro _; trivial
  | dyn dec c0 h0 _ => intro H1; exact H1 rfl

set_option hygiene false in
/-- A premise of `raft.Step` about a type a network message is not (`Hty`): vacuous. -/
local macro "not_net" : tactic => `(tactic| (intro h; first
  | (obtain h | h := h <;> (first | exact h.elim | (rw [h] at Hty; simp [netStepTypes,
  MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgHup,
  MsgPreVote, MsgPreVoteResp, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
  MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hty)))
  | (first | exact h.elim | (rw [h] at Hty; simp [netStepTypes,
  MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgHup,
  MsgPreVote, MsgPreVoteResp, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
  MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hty))))

/-- A stamped type is not one of the unstamped ones. -/
local macro "ty_ne" : tactic => `(tactic| (simp [UnstampedType, MsgApp, MsgAppResp, MsgVote,
  MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp, MsgPreVote, MsgPreVoteResp, MsgReadIndex, MsgReadIndexResp,
  MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader, MsgSnap]))

/-- **`raft.Step`'s premises of a message from the network** (`NetMsgOk`) at a `RawNode`'s
state (`RNPv rs s`, the term `rs.term = s.term`; the ceiling covering the message's term and a
transfer's campaign, a pre-vote request only past term `0`): every premise up to `RestMsgOk`,
vacuous at a type the network does not deliver. `k` is `raft.Step`'s spec at the message (what it
takes after `RestMsgOk` is left in `X`). Shared by `RawNode.Step` (`RawNode__Step.lean`) and
`run`'s step (`InvNodeRun.lean`, `wp_rn_raft_Step_net`). -/
theorem NetMsgOk.raftStep {γ : RaftNames} {id : w64} {rs : RNState} {s : NState} {md : GMode} {m : MessageM}
    {ents : List EntryM} {sn : Option SnapshotM} {ctx : List w8} {rsp : List Loc} {X : Prop}
    (Hok : NetMsgOk id ⟨m, ents, sn, ctx, rsp⟩) {fp : List EntryM} (Hpv : RNPv rs fp s) (Htrm : rs.term = s.term)
    (Hmtc : uint.Z m.Term' ≤ uint.Z rs.tc)
    (Htn : m.Type' = MsgTimeoutNow → max (uint.Z rs.term) (uint.Z m.Term') + 1 ≤ uint.Z rs.tc)
    -- (2026-10-29, stage U4) at term `0` the log is empty (`ownStepGhost_term0`): a pre-vote request
    -- is granted there; until then `m.Type' = MsgPreVote → 1 ≤ uint.Z s.term`, from a bootstrap log
    (Hb1 : s.term = W64 0 → plogLast s.logst.prev (s.logst.sents ++ s.logst.uents) = base0)
    -- (D19i part 1) the floor at most `applied` (a `MsgTimeoutNow` campaigns)
    (Hfla : uint.Z s.logst.fl ≤ uint.Z s.logst.applied)
    -- (raft-final, 2026-10-29, U9: until then a transfer request only with leader transfer on, `Hxo`)
    (k : StepMsg m →
      (m.Type' = MsgHup → m.Term' = W64 0 ∧ uint.Z s.term + 1 < 2 ^ 64 ∧
        (s.prevote = true → uint.Z s.term + 1 ≤ uint.Z s.gh.tc) ∧
        uint.Z s.logst.fl ≤ uint.Z s.logst.applied) →
      (m.Type' = MsgVote → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0) →
      (m.Type' = MsgVoteResp → m.To' = id ∧ m.Term' ≠ W64 0) →
      (m.Type' = MsgPreVote → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id ∧
        (s.term = W64 0 → plogUpToDate s.logst.prev (s.logst.sents ++ s.logst.uents)
          (entryID.mk m.LogTerm' m.Index') = true) ∧
        (uint.Z m.Term' ≤ uint.Z s.term ∨ uint.Z m.Term' ≤ uint.Z s.gh.tc)) →
      (m.Type' = MsgPreVoteResp → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧
        (s.role = .preCandidate → uint.Z s.term + 1 < 2 ^ 64)) →
      (m.Type' = MsgApp → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id) →
      (m.Type' = MsgHeartbeat → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id) →
      (m.Type' = MsgAppResp → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧
        (m.Reject' = true → m.From' ≠ id)) →
      (m.Type' = MsgHeartbeatResp → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧
        m.From' ≠ id) →
      (m.Type' = MsgSnap → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id) →
      (m.Type' = MsgBeat ∨ m.Type' = MsgCheckQuorum → m.Term' = W64 0) →
      -- (2026-11-28, #44, `raft.Step.spec`'s; until then also `From = 0 ∨ From = id`)
      (m.Type' = MsgProp → m.Term' = W64 0) →
      (m.Type' = MsgStorageAppendResp →
        (∀ sv, sn = some sv →
          snapHit s.logst.snap sv.Metadata'.Index' = s.logst.sat ∧
          uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.prev.index' ∧
          s.role = .follower ∧ ((md.isDyn = false ∧ SnapAckOk γ id sv) ∨ SnapAckDyn md s sv) ∧
          (s.logst.snap ≠ none → s.logst.lent = false →
            uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.sxt) ∧
          (∀ k, s.gh.snp = some k → uint.Z k.sid.index' ≤ uint.Z sv.Metadata'.Index')) ∧
        uint.Z m.Term' ≤ uint.Z s.term ∧
        (m.Term' = W64 0 ∨ m.Term' = s.term → m.Index' ≠ W64 0 →
          StableOk (ackLog s.logst sn) (entryID.mk m.LogTerm' m.Index')) ∧ s.gh.unst = false) →
      (m.Type' = MsgStorageApplyResp → m.Term' = W64 0) →
      (m.Type' = MsgReadIndex → m.Term' = W64 0) →
      (m.Type' = MsgReadIndexResp → m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧
        m.From' ≠ id) →
      RestMsgOk s m ents ctx → X) : X := by
  have Hok0 := Hok
  simp only [NetMsgOk] at Hok0
  obtain ⟨Hty, Hnri, Hri, -, Hself, Hrej, -, Hpvf, -⟩ := Hok0
  have Hnr : ∀ {t : w32}, m.Type' = t → ¬ UnstampedType t →
      m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 :=
    fun h ht => Hnri (h ▸ ht)
  have Htcb : uint.Z s.gh.tc < 2 ^ 64 := by word
  refine k (netStepTypes_stepMsg Hty) (by not_net) (fun h => Hnr h (by ty_ne))
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1⟩)
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2, Hpvf h,
      fun hz => plogUpToDate_base0 _ _ _ (Hb1 hz),
      .inr (by rw [← Hpv.2.1]; exact Hmtc)⟩)
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2,
      fun hp => by have := Hpv.2.2.2.1 hp; omega⟩)
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2,
      Hself (.inl h)⟩)
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2,
      Hself (.inr (.inl h))⟩)
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2, Hrej h⟩)
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2,
      Hself (.inr (.inr (.inl h)))⟩)
    -- (2026-10-20, D22 S-c) a leader's snapshot, from another node
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2,
      Hself (.inr (.inr (.inr (.inr h))))⟩)
    (by not_net) (by not_net) (by not_net) (by not_net) (fun h => Hri (.inl h) (by rw [h]; simp [MsgReadIndex, MsgTransferLeader]))
    (fun h => ⟨(Hnr h (by ty_ne)).1, (Hnr h (by ty_ne)).2.1, (Hnr h (by ty_ne)).2.2,
      Hself (.inr (.inr (.inr (.inl h))))⟩)
    (Hok.restMsgOk (st := ⟨m, ents, sn, ctx, rsp⟩) (fun h => by
      have := Htn h; rw [Hpv.2.1, Htrm] at this
      have := Int.le_max_left (uint.Z s.term) (uint.Z m.Term')
      have := Int.le_max_right (uint.Z s.term) (uint.Z m.Term')
      simp only at h ⊢
      exact ⟨by omega, by omega, Hfla⟩))

/-- The mode's guard from the guard in the dynamic mode. -/
theorem RNMode.guard_of {mode : RNMode} {fp : List EntryM} {s : NState}
    (h : mode.isDyn = true → PreGuardF fp s) (ca : Nat) (cfg : CCState) {ds : DecMap} :
    (mode.toG ⟨ca, cfg, fp, ds⟩).Guard s := by
  cases mode with
  | static => trivial
  | dyn dec c0 h0 _ => exact h rfl

/-- In the static mode `RNPv` does not depend on the full prefix. -/
theorem RNPv.static_fp {rs : RNState} {fp fp' : List EntryM} {s : NState} (H : RNPv rs fp s)
    (hm : rs.mode = .static) : RNPv rs fp' s :=
  ⟨fun h => (by rw [hm] at h; cases h), H.2⟩

/-- `RNPv` after a step of `raft.Step` (`PreCandStep`): the guard kept (`PreGuardF.pc`), the ceiling
kept, the term within the ceiling, and a pre-campaign (`MsgHup`) only with the ceiling one past the
term. -/
theorem RNPv.step [GoGlobalContext] [GoSemanticsFunctions] {rs rs' : RNState} {fp : List EntryM}
    {s s' : NState} {m : MessageM}
    (H : RNPv rs fp s)
    (hmd : rs'.mode = rs.mode) (htc : rs'.tc = rs.tc) (_hpv : s'.prevote = s.prevote)
    (hgh : s'.gh = s.gh) (ht : uint.Z s'.term ≤ uint.Z s.gh.tc) (hpc : PreCandStep m s s')
    (hhup : m.Type' = MsgHup → uint.Z s.term + 1 ≤ uint.Z s.gh.tc) : RNPv rs' fp s' := by
  obtain ⟨H1, H2, -, H4, H5⟩ := H
  refine ⟨fun h => PreGuardF.pc hpc (H1 (hmd ▸ h)), by rw [htc, hgh]; exact H2,
    by rw [hgh]; exact ht, fun h => ?_, H5.step hpc.2.1⟩
  obtain ⟨Ht, Hor⟩ := hpc.1 h
  rw [hgh, Ht]
  rcases Hor with ⟨Hr, -⟩ | ⟨Hh, -⟩
  · exact H4 Hr
  · exact hhup Hh

/-- `RNPv` across a step that keeps the term, the role and the ghost bounds, and the guard
(`hg`). -/
theorem RNPv.keep {rs rs' : RNState} {fp : List EntryM} {s s' : NState} (H : RNPv rs fp s)
    (hmd : rs'.mode = rs.mode) (htc : rs'.tc = rs.tc) (_hpv : s'.prevote = s.prevote)
    (hgh : s'.gh = s.gh) (ht : s'.term = s.term) (hr : s'.role = s.role)
    (hsn : s'.logst.snap = s.logst.snap)
    (hg : PreGuardF fp s → PreGuardF fp s') : RNPv rs' fp s' := by
  obtain ⟨H1, H2, H3, H4, H5⟩ := H
  refine ⟨fun h => hg (H1 (hmd ▸ h)), by rw [htc, hgh]; exact H2,
    by rw [hgh, ht]; exact H3, fun h => by rw [hgh, ht]; exact H4 (hr ▸ h),
    fun h => by rw [hr]; exact H5 (hsn ▸ h)⟩

/-- (2026-10-28, stage U3c) `RNPv` at another full prefix, the same at a pre-candidate (the guard
reads the prefix only there). -/
theorem RNPv.fp_pc {rs : RNState} {fp fp' : List EntryM} {s : NState} (H : RNPv rs fp s)
    (h : s.role = .preCandidate → fp' = fp) : RNPv rs fp' s := by
  refine ⟨fun hd hl hr => ?_, H.2⟩
  obtain rfl := h hr
  exact H.1 hd hl hr

/-- `RNPv.keep` in the static mode, where the guard is not kept. -/
theorem RNPv.keepS {rs rs' : RNState} {fp : List EntryM} {s s' : NState} (H : RNPv rs fp s)
    (hmd : rs'.mode = rs.mode) (htc : rs'.tc = rs.tc) (_hpv : s'.prevote = s.prevote)
    (hgh : s'.gh = s.gh) (ht : s'.term = s.term) (hr : s'.role = s.role)
    (hsn : s'.logst.snap = s.logst.snap)
    (hm : rs.mode = .static) : RNPv rs' fp s' := by
  obtain ⟨-, H2, H3, H4, H5⟩ := H
  refine ⟨fun h => (by rw [hmd, hm] at h; cases h), by rw [htc, hgh]; exact H2,
    by rw [hgh, ht]; exact H3, fun h => by rw [hgh, ht]; exact H4 (hr ▸ h),
    fun h => by rw [hr]; exact H5 (hsn ▸ h)⟩

/-- (2026-11-02, stage II (u)) **The configuration index below a snapshot** (`RNState.capplied`):
at most the commit index; while a snapshot is lent, at most its index; while one is pending and none
lent, at most its index, as is the committed log handed out (`delivered`). `RestartNode` starts a
node at a configuration index above the committed log it hands out (the storage's `ConfState`'s
point, up to the stored commit); a snapshot raft restores afterwards is past the commit index
(`raft.restore`), so past the configuration index, and `run`'s view of the configuration moves to a
snapshot's index only upward (`advance_complete`). -/
def CapOk (rs : RNState) (s : NState) : Prop :=
  (rs.capplied : Int) ≤ uint.Z s.logst.committed ∧
  (∀ l, rs.slent = some l → rs.capplied ≤ l.dlv.length) ∧
  (rs.slent = none → ∀ p, s.logst.snap = some p →
    (rs.capplied : Int) ≤ uint.Z p.index' ∧ (rs.delivered.length : Int) ≤ uint.Z p.index')

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- `CapOk` across a step that keeps what it reads (the commit index not moved back). -/
theorem CapOk.keep {rs rs' : RNState} {s s' : NState} (H : CapOk rs s)
    (hsn : s'.logst.snap = s.logst.snap)
    (hcm : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (hsl : rs'.slent = rs.slent := by rfl) (hd : rs'.delivered = rs.delivered := by rfl)
    (hca : rs'.capplied = rs.capplied := by rfl) : CapOk rs' s' := by
  obtain ⟨H1, H2, H3⟩ := H
  refine ⟨by rw [hca]; omega, fun l h => by rw [hca]; exact H2 l (hsl ▸ h),
    fun h p hp => by rw [hca, hd]; exact H3 (hsl ▸ h) p (hsn ▸ hp)⟩

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- `CapOk` across a step that may restore a snapshot past the commit index (`raft.restore`). -/
theorem CapOk.restore {rs rs' : RNState} {s s' : NState} (H : CapOk rs s)
    (hsn : s'.logst.snap = s.logst.snap ∨ ∃ s2, s'.logst.snap = some s2 ∧
      uint.Z s.logst.committed < uint.Z s2.index' ∧
      (rs.delivered.length : Int) ≤ uint.Z s.logst.committed)
    (hcm : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (hsl : rs'.slent = rs.slent := by rfl) (hd : rs'.delivered = rs.delivered := by rfl)
    (hca : rs'.capplied = rs.capplied := by rfl) : CapOk rs' s' := by
  rcases hsn with hsn | ⟨s2, h2, hlt, hdl⟩
  · exact H.keep hsn hcm hsl hd hca
  obtain ⟨H1, H2, H3⟩ := H
  refine ⟨by rw [hca]; omega, fun l h => by rw [hca]; exact H2 l (hsl ▸ h),
    fun _ p hp => ?_⟩
  rw [h2] at hp; cases hp
  rw [hca, hd]; omega

/-- (D22 S-d3a, 2026-10-21) **A snapshot `Ready`'s loan, as the node keeps it** (`RNState.slent`):
the ghost mirror of the lent storage (`NGhost.slent`, `SnpOk`) and of the snapshot handed out
(`NGhost.snp`); with a loan, the snapshot still pending or (D22 S-d3b, 2026-10-21) a later one
restored past it (`RawNode.Step` takes a `MsgSnap` with a loan since S-d3b: the restore found the
log without the later snapshot's last entry, `ackBaseW`), the lent snapshot at most the commit
index, the floor the storage was lent at, what the storage will hold the batch handed out
(`stored = unpersisted`), `applying` at most the snapshot's index, the committed log up to the
snapshot extending `delivered`, and its acknowledgement queued last, after the node's own
responses (a snapshot `Ready` hands out no committed entries), at the snapshot as its boundary.
(Until S-d3b: the snapshot still pending, `psnap` off, and `psnap → steps = []`.) (2026-11-02,
stage II (u)) And the configuration index below a snapshot (`CapOk`). -/
def LoanOk (rs : RNState) (s : NState) : Prop :=
  s.gh.slent = rs.slent.isSome ∧
  (rs.slent = none → s.gh.snp = none ∧ ∀ t b e sv, Pending.appendAck t b e (some sv) ∉ rs.steps) ∧
  (∀ l, rs.slent = some l →
    s.gh.snp = some (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) ∧
    (s.logst.snap = some (snapId l.snap) ∨
      ∃ s2, s.logst.snap = some s2 ∧ uint.Z l.snap.Metadata'.Index' < uint.Z s2.index' ∧
        rs.psnap = true) ∧
    uint.Z l.snap.Metadata'.Index' ≤ uint.Z s.logst.committed ∧
    l.fl = s.logst.fl ∧
    s.logst.stored = s.logst.unpersisted ∧
    -- (2026-10-28, stage U3c) strictly (`SnapRdy`, `SipOk`): `appliedSnap` moves `applied`
    uint.Z s.logst.applying < uint.Z l.snap.Metadata'.Index' ∧
    rs.delivered <+: l.dlv ∧ l.dlv.length = (uint.Z l.snap.Metadata'.Index').toNat ∧
    ∃ pre t e, rs.steps = pre ++ [Pending.appendAck t (snapId l.snap) e (some l.snap)] ∧
      ∀ p ∈ pre, ∃ pv t', p = .self pv t') ∧
  CapOk rs s

/-- (U8 v2, 2026-10-29; until then, stage U4a, the record of the storage's terms `stb`/`sdt` tied
to `delivered`) **Raft certified the terms of the committed log handed out, and no more**: the
log's certified height (`LogState.dtk`, every key of `sn.gd` at most it) is `delivered`'s length.
So a `Ready` certifies its committed entries' terms afresh (`ownRaftLog_certify`), which the driver
keeps with the committed log delivered (the API's `deliveredLogLb`, the storage contract's `DL`).
(Phase 2, 2026-10-29) While a snapshot's loan is out, the snapshot's committed log (`l.dlv`, which
its `Ready` certified and its `Advance` delivers): `sdtLen`; until then `delivered`'s length always,
which a snapshot `Ready` breaks. -/
def sdtLen (rs : RNState) : Nat :=
  match rs.slent with
  | some l => l.dlv.length
  | none => rs.delivered.length

def SdtTie (rs : RNState) (s : NState) : Prop :=
  sdtLen rs ≤ s.logst.dtk ∧
  -- (2026-11-02, stage II (p)) above the committed log handed out, only the attach record's terms
  -- (`rawNodeAt`: a restarted node certified the stored committed log, up to the stored commit,
  -- beyond the applied index it hands out from); `acceptReady` hands them out again
  -- (`ownRaftLog_certify_gap`, the record's terms the committed log's: `ctCommitted`)
  ∀ i, sdtLen rs < i → i ≤ s.logst.dtk → i ≤ rs.sn.c0 ∧ ∃ t, (i, t) ∈ rs.sn.ct

/-- `SdtTie` at the exact height. -/
theorem SdtTie.of_eq {rs : RNState} {s : NState} (h : s.logst.dtk = sdtLen rs) : SdtTie rs s :=
  ⟨by omega, fun i h1 h2 => by omega⟩

/-- `SdtTie` without a loan. -/
theorem SdtTie.of_none {rs : RNState} {s : NState}
    (h : s.logst.dtk = rs.delivered.length) (hsl : rs.slent = none := by rfl) : SdtTie rs s := by
  apply SdtTie.of_eq; unfold sdtLen; rw [hsl]; exact h

/-- (2026-11-02, stage II (p)) `SdtTie` across a step that keeps the certified height, the height
handed out (`sdtLen`) and the storage names. -/
theorem SdtTie.of_sdtLen {rs rs' : RNState} {s s' : NState} (H : SdtTie rs s)
    (hk : s'.logst.dtk = s.logst.dtk) (hl : sdtLen rs' = sdtLen rs)
    (hsn : rs'.sn = rs.sn := by rfl) : SdtTie rs' s' := by
  unfold SdtTie at H ⊢; rw [hk, hl, hsn]; exact H

/-- `SdtTie` across a step that keeps the certified height, `delivered`'s length and the loan. -/
theorem SdtTie.keep {rs rs' : RNState} {s s' : NState} (H : SdtTie rs s)
    (hk : s'.logst.dtk = s.logst.dtk)
    (hdl : rs'.delivered.length = rs.delivered.length)
    (hsl : rs'.slent = rs.slent := by rfl) (hsn : rs'.sn = rs.sn := by rfl) : SdtTie rs' s' := by
  apply SdtTie.of_sdtLen H hk _ hsn
  unfold sdtLen; rw [hsl]
  cases rs.slent with
  | none => exact hdl
  | some l => rfl

/-- `SdtTie` across a frame step (`NetFrame`, `LocalFrame`: the record kept, `delivered`
unchanged). -/
theorem SdtTie.ofRec {rs rs' : RNState} {s s' : NState} (H : SdtTie rs s)
    (_hsn : s'.logst.snap = s.logst.snap) (hr : logStoreRec s'.logst = logStoreRec s.logst)
    (hdl : rs'.delivered = rs.delivered := by rfl) (hsl : rs'.slent = rs.slent := by rfl)
    (hsn : rs'.sn = rs.sn := by rfl) :
    SdtTie rs' s' :=
  SdtTie.keep H (logStoreRec_dtk hr) (by rw [hdl]) hsl hsn

/-- `SdtTie` across a `MsgSnap`'s step (`SnapLogStep`: the certified height kept). -/
theorem SdtTie.snap {rs rs' : RNState} {s s' : NState} {sv : SnapshotM} {m : MessageM}
    (H : SdtTie rs s)
    (_Hdag : ∀ k t, (logTermsTo s.logst)[k]? = some t →
      (rs.delivered.map (·.Term'))[uint.nat s.logst.prev.index' + k]? = some t)
    (Hsl : SnapLogStep sv m s s') (hdl : rs'.delivered = rs.delivered := by rfl)
    (hsl : rs'.slent = rs.slent := by rfl) (hsn : rs'.sn = rs.sn := by rfl) :
    SdtTie rs' s' := by
  apply SdtTie.keep H _ (by rw [hdl]) hsl hsn
  rcases Hsl with h | h
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1

/-- No loan, no snapshot acknowledgement queued. -/
theorem LoanOk.none_noack {rs : RNState} {s : NState} (H : LoanOk rs s) (h : rs.slent = none) :
    s.gh.snp = none ∧ ∀ t b e sv, Pending.appendAck t b e (some sv) ∉ rs.steps := H.2.1 h

/-- An empty queue: no loan. -/
theorem LoanOk.none_of_nil {rs : RNState} {s : NState} (H : LoanOk rs s) (h : rs.steps = []) :
    rs.slent = none := by
  cases hl : rs.slent with
  | none => rfl
  | some l =>
    obtain ⟨-, -, -, -, -, -, -, -, pre, t, e, Hst, -⟩ := H.2.2.1 l hl
    rw [h] at Hst; simp at Hst

/-- `LoanOk` across a step that keeps what it reads (the commit index not moved back). -/
theorem LoanOk.keep {rs rs' : RNState} {s s' : NState} (H : LoanOk rs s)
    (hgh : s'.gh = s.gh) (hsn : s'.logst.snap = s.logst.snap) (hfl : s'.logst.fl = s.logst.fl)
    (hsd : s'.logst.stored = s.logst.stored) (hu : s'.logst.unpersisted = s.logst.unpersisted)
    (hap : s'.logst.applying = s.logst.applying)
    (hcm : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (hsl : rs'.slent = rs.slent := by rfl) (hst : rs'.steps = rs.steps := by rfl)
    (hd : rs'.delivered = rs.delivered := by rfl) (hps : rs'.psnap = rs.psnap := by rfl)
    (hca : rs'.capplied = rs.capplied := by rfl) :
    LoanOk rs' s' := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨by rw [hgh, hsl]; exact H1, fun h => ?_, fun l h => ?_, H4.keep hsn hcm hsl hd hca⟩
  · rw [hgh, hst]; exact H2 (hsl ▸ h)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H3 l (hsl ▸ h)
    rw [hgh, hsn, hfl, hsd, hu, hap, hd, hst, hps]
    exact ⟨a1, a2, Int.le_trans a3 hcm, a4, a5, a6, a7, a8, a9⟩

/-- `LoanOk` across `RawNode.Step`: the ghost state kept, and with a loan what it reads of the log,
but for the pending snapshot, which (D22 S-d3b) a restore past the commit index replaces. -/
theorem LoanOk.step {rs : RNState} {s s' : NState} {b : Bool} (t : w64) (H : LoanOk rs s)
    (hgh : s'.gh = s.gh)
    (hkeep : rs.slent ≠ none →
      (s'.logst.snap = s.logst.snap ∨
        ∃ s2, s'.logst.snap = some s2 ∧ uint.Z s.logst.committed < uint.Z s2.index' ∧
          b = true) ∧
      s'.logst.fl = s.logst.fl ∧
      s'.logst.stored = s.logst.stored ∧ s'.logst.unpersisted = s.logst.unpersisted ∧
      s'.logst.applying = s.logst.applying ∧
      uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    -- (2026-11-02, stage II (u)) the pending snapshot kept or restored past the commit index
    -- (`CapOk`)
    (hcap : (s'.logst.snap = s.logst.snap ∨ ∃ s2, s'.logst.snap = some s2 ∧
        uint.Z s.logst.committed < uint.Z s2.index' ∧
        (rs.delivered.length : Int) ≤ uint.Z s.logst.committed) ∧
      uint.Z s.logst.committed ≤ uint.Z s'.logst.committed) :
    LoanOk { rs with term := t, psnap := rs.psnap || b } s' := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨by rw [hgh]; exact H1, fun h => ?_, fun l h => ?_, H4.restore hcap.1 hcap.2⟩
  · rw [hgh]; exact H2 h
  · have hl : rs.slent = some l := h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H3 l hl
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hkeep (by rw [hl]; simp)
    refine ⟨by rw [hgh]; exact a1, ?_, Int.le_trans a3 k6, by rw [k2]; exact a4,
      by rw [k3, k4]; exact a5, by rw [k5]; exact a6, a7, a8, a9⟩
    rcases k1 with k1 | ⟨s2, h2, hgt, hb⟩
    · rw [k1]
      rcases a2 with a2 | ⟨s2, h2, hlt, hps⟩
      · exact .inl a2
      · exact .inr ⟨s2, h2, hlt, by simp [hps]⟩
    · exact .inr ⟨s2, h2, by omega, by simp [hb]⟩

/-- (D22 S-d3b) The queue's snapshot acknowledgement is the loan's (it holds at most one storage
acknowledgement, after the node's own responses). -/
theorem LoanOk.ack_eq {rs : RNState} {s : NState} (H : LoanOk rs s) {t : w64} {b : entryID}
    {e : Option entryID} {sv : SnapshotM} (hm : Pending.appendAck t b e (some sv) ∈ rs.steps) :
    ∃ l, rs.slent = some l ∧ sv = l.snap ∧ b = snapId l.snap := by
  cases hl : rs.slent with
  | none => exact absurd hm ((H.none_noack hl).2 t b e sv)
  | some l =>
    obtain ⟨-, -, -, -, -, -, -, -, pre, t', e', Hst, Hpre⟩ := H.2.2.1 l hl
    rw [Hst] at hm
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨pv, t'', h'⟩ := Hpre _ h; cases h'
    · simp only [List.mem_singleton, Pending.appendAck.injEq] at h
      exact ⟨l, rfl, Option.some.inj h.2.2.2, h.2.1⟩

/-- (2026-12-01, #66 T3b) Under `durTie`'s condition the log's in-progress part agrees with the
storage (`ownRaftPhysC_persistRel`'s premise): no snapshot pending, or the lent one, in progress. -/
theorem snapCond_sip {rs : RNState} {s : NState} (H : LoanOk rs s) (Hsn : SnpOk s.gh s.logst) :
    (s.logst.snap = none ∨ ∃ l, rs.slent = some l ∧ s.logst.snap = some (snapId l.snap)) →
      s.logst.snap = none ∨ s.logst.sip = true := by
  rintro (h | ⟨l, hl, hsn⟩)
  · exact .inl h
  · obtain ⟨a1, -⟩ := H.2.2.1 l hl
    exact .inr ((Hsn.2.1 _ a1).1 hsn).1

/-- (D22 S-d3b) With a storage acknowledgement queued and no restore since its `Ready` (the boundary
and the pending snapshot the `Ready`'s), no snapshot is pending or one is in progress (the loan's,
`SnpOk`): the log's persistence relation holds (`ownRaftPhysC_persistRel`). -/
theorem ack_snap_sip {rs : RNState} {s : NState} (H : LoanOk rs s) (Hsn : SnpOk s.gh s.logst) :
    (∃ t b e sn, Pending.appendAck t b e sn ∈ rs.steps ∧ s.logst.prev = b ∧
      s.logst.snap = sn.map snapId) → s.logst.snap = none ∨ s.logst.sip = true := by
  rintro ⟨t, b, e, sn, hm, -, hsn⟩
  cases sn with
  | none => exact .inl hsn
  | some sv =>
    obtain ⟨l, hl, rfl, -⟩ := H.ack_eq hm
    obtain ⟨a1, -⟩ := H.2.2.1 l hl
    exact .inr ((Hsn.2.1 _ a1).1 hsn).1

/-- What `GMode.Pre` needs of the node, for any message but a snapshot or a storage-apply
acknowledgement (2026-10-14, stage B7 part 2): (2026-10-25, T-M M2b; until then no pre-candidate in
the dynamic mode) the mode's campaign guard (`GMode.Guard`), and room in the log. -/
def PreFacts (md : GMode) (s : NState) : Prop :=
  md.Guard s ∧
  plogLastIndexZ (toPState s).base (toPState s).log + 2 ^ 61 < 2 ^ 64

/-- (2026-10-20, D22 S-c) `GMode.Pre` for any message but a storage-apply acknowledgement, a
snapshot's included (`GMode.Pre` asks nothing of one). -/
theorem RNMode.pre_net {mode : RNMode} {g : RGh} {c : CfgM} {m : MessageM} {ents : List EntryM}
    {s : NState} (h : PreFacts (mode.toG g) s)
    (h3 : m.Type' ≠ MsgStorageApplyResp) (ht : (mode.toG g).Tie c s) :
    (mode.toG g).Pre c m ents s := by
  cases mode with
  | static => trivial
  | dyn dec c0 h0 _ =>
    exact ⟨ht, h.1, fun h' => absurd h' h3, fun _ => h.2⟩

/-- (2026-12-04, route (A)) The premises from the facts and the configuration tie (`GMode.Tie`). -/
theorem GMode.Pre.of_facts {md : GMode} {c : CfgM} {m : MessageM} {ents : List EntryM}
    {s : NState} (h : PreFacts md s) (h1 : m.Type' ≠ MsgSnap)
    (h3 : m.Type' ≠ MsgStorageApplyResp) (ht : md.Tie c s) :
    md.Pre c m ents s := by
  cases md with
  | static => trivial
  | dyn dec c0 h0 g => exact ⟨ht, h.1, fun h' => absurd h' h3, fun _ => h.2⟩

/-- ... read off the struct, with the mode's guard (2026-10-25, T-M M2b: until then at a node with
pre-vote off in the dynamic mode). -/
theorem ownRaftPhysC_preFacts (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState)
    {md : GMode} (Hg : md.Guard s) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ⌜PreFacts md s⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_last_bound c r id s $$ H with ⟨%Hb, H⟩
  iframe H
  ipureintro
  exact ⟨Hg, Hb⟩

end proof

section replyEntered
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- I-R. A released replication response in a bootstrapped cluster certifies
the positive-term entry of the member named by its From field. (W02 `hBF`, stage 2: moved, name and
statement unchanged, from `InvRawnodeReady`, for `RawNode.Step.spec`'s `"#Hreply"`.) -/
def replyEntered (γ : RaftNames) (st : MsgSt) : IProp GF :=
  iprop(□ (⌜γ.reBoot ≠ [] ∧ (st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp)⌝ -∗
    enteredPositive γ st.msg.From'))

instance replyEntered_pers (γ : RaftNames) (st : MsgSt) :
    Persistent (replyEntered (GF := GF) γ st) := by
  unfold replyEntered
  infer_instance

end replyEntered

section rawnode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
-- `hlc := HasLC.hasLC`: the predicate holds the ghost state (`ownRaftGhost`), as in
-- `Spec/raft__Step.lean`
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-11, slice 26n, plan Q26 (a)) **A self-addressed message's token**, at a traced cluster
(`recvTokOf` at no entries and no context, the abstraction `pendingRel` reads); nothing untraced.
(2026-11-12, trace-check step 4, `hAdv`) With its type one a traced node hands out (`TrSent`, which the
`Ready`'s `readyTok` carries): the traced `Advance` steps it over `raft.Step.traced`, whose bundle
covers no `MsgPreVoteResp` (`StepEndTy`). -/
def selfTok (γ : RaftNames) (st : MsgSt) : IProp GF :=
  match γ.reTrace with
  | none => iprop(True)
  | some γd => iprop(⌜TrSent st⌝ ∗ recvTokOf γd st.msg [] [])

theorem selfTok_none (γ : RaftNames) (st : MsgSt) (h : γ.reTrace = none) : ⊢ selfTok (GF := GF) γ st := by
  unfold selfTok; rw [h]; exact BI.true_intro

/-- `selfTok` untraced, of every message of a list. -/
theorem selfToks_none {A : Type} (γ : RaftNames) (f : A → MsgSt) (l : List A) (h : γ.reTrace = none) :
    ⊢ [∗list] x ∈ l, selfTok (GF := GF) γ (f x) := by
  induction l with
  | nil => exact BigSepL.bigSepL_nil.2
  | cons x l ih =>
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iapply selfTok_none γ (f x) h
    · iapply ih

/-- The message queued for a pending step. A self-addressed response
(2026-10-10): `SelfMsgOk`, its term and type as `Pending.self` records them, and its
abstraction legitimately sent (`isMessage`, from the outbox `Ready` drained) -- what
`Step`'s spec asks of it besides the term bound (`PendingOk`); it has no entries and no
context, so the abstraction is at `[]`, `[]`. (Until 2026-10-10 `msgAbs m a ∗ ⌜m.To' = id⌝`,
which `Step`'s spec could not use.) (2026-10-16, stage R5: on the message's state `st`, whose
pointer `ownRawNode` holds (`msgIn`); the pure part is `pendSt`; the apply acknowledgement's
entries are `st.ents`, read through `msgIn`, rather than a slice `sl ↦*□ ents`.) (2026-11-11,
trace-check Q8 stage 1 slice 26n, plan Q26 (a)) A self-addressed message also carries its token at a
traced cluster (`selfTok`: `True` untraced), which the `Ready` line hands out with the others' and
`Advance`'s step of it consumes; so the relation is no longer persistent (`pendingRel_pure`,
`pendingRel_msg` read its persistent parts). -/
def pendingRel (γ : RaftNames) (id : w64) (W : DurMaps) (st : MsgSt) (p : Pending) : IProp GF :=
  iprop(⌜pendSt id st p⌝ ∗
    match p with
    -- (2026-11-01, durability stage II (k), fix C) behind the fragments of the maps `W` of the
    -- batch the `Ready` cut (`RNState.bw`): a response is legitimate once its promise is entered
    -- (2026-11-12, trace-check step 4, `hAdv`) the message's `isRaftMsg` (until then the `isMessage`
    -- of its abstraction, which it gives, `isRaftMsg_isMessage`): at a traced cluster its numbers and
    -- certificate (`isRaftMsg_trRecv`), which the traced `raft.Step` takes
    | .self _ _ => iprop(□ (durFrags γ id W -∗ isRaftMsg γ id st) ∗ selfTok γ st)
    | _ => iprop(True))

-- (2026-10-26, raft's signature, stage 1) `msgDat` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `msgDat_pers` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `isRaftMsg` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `isRaftMsg_pers` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `isRaftMsg_dat` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- The records of what the storage holds (2026-10-10): `L` (after `b`) is a log with
records (`logRecs`), as `ownLogGhost` keeps of the node's log; `ownRawNode` keeps it of
`stored`, which a `Ready` sets to the log (`ownRaftGhost_storedRecs`), so that a later
log with records can be matched against it (`stableOk_of_stored`). -/
def storedRecs (γ : RaftNames) (b : entryID) (L : List EntryM) : IProp GF :=
  iprop(⌜PlogWf b L⌝ ∗ logRecs γ b L)

instance storedRecs_pers (γ : RaftNames) (b : entryID) (L : List EntryM) :
    Persistent (storedRecs (GF := GF) γ b L) := by
  unfold storedRecs; infer_instance

/-- The node's own log has records. -/
theorem ownRaftGhost_storedRecs (γ : RaftNames) (id : w64) (ps : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id ps md ⊢ storedRecs γ ps.base ps.log := by
  iintro H
  unfold ownRaftGhost
  icases H with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, Hlg⟩
  iNamed Hlg
  unfold storedRecs
  isplitr
  · ipureintro; exact Hfull.2.1
  iexact Hrecs

/-- ... read out without consuming the ghost state. -/
theorem ownRaftGhost_storedRecs_keep (γ : RaftNames) (id : w64) (ps : PState) {md : Bool} :
    ⊢ ownRaftGhost (GF := GF) γ id ps md -∗ ownRaftGhost γ id ps md ∗ storedRecs γ ps.base ps.log :=
  entails_wand (persistent_entails_left (ownRaftGhost_storedRecs γ id ps))

/-- A queued acknowledgement of the last entry `e` of what the storage holds is
`StableOk` (2026-10-10), once nothing is unpersisted and with no snapshot pending: if
it hits, the log has `e`'s term at `e`'s index, and Log Matching between the records of
`stored` and of the log (`stored_agree`) makes `stored` the log up to `e`. -/
theorem stableOk_of_stored (γ : RaftNames) (id : w64) (s : NState) {md : Bool}
    (e : entryID)
    (He : plogLast s.logst.prev s.logst.stored = e)
    (Hsn : s.logst.snap = none) (Hun : s.logst.unpersisted = []) :
    ⊢ storedRecs γ s.logst.prev s.logst.stored -∗ ownRaftGhost (GF := GF) γ id (toPState s) md -∗
      ⌜StableOk s.logst e⌝ ∗ ownRaftGhost γ id (toPState s) md := by
  iintro #Hst Hg
  icases ownRaftGhost_storedRecs_keep γ id (toPState s) $$ Hg with ⟨Hg, #Hlr⟩
  unfold storedRecs
  icases Hst with ⟨%HwL, #HrL⟩
  icases Hlr with ⟨%HwF, #HrF⟩
  icases logRecs_agree γ _ _ _ _ $$ HrL HrF with %HRA
  isplitr
  · ipureintro
    intro Hhit
    exact ⟨.inl Hsn, Hun, stored_agree _ _ _ _ HwL HwF HRA He Hhit.2⟩
  iexact Hg

/-- (D22 S-d3a) `stableOk_of_stored` for a log state `ls` with the node's log and records' base
and what it holds (the acknowledgement's `ackLog`), the storage holding the pending snapshot
(`sapp`) or none pending. -/
theorem stableOk_of_stored_ls (γ : RaftNames) (id : w64) (s : NState) {md : Bool}
    (ls : LogState) (e : entryID)
    (Hls : ls.prev = s.logst.prev ∧ ls.stored = s.logst.stored ∧
      ls.sents ++ ls.uents = s.logst.sents ++ s.logst.uents)
    (He : plogLast s.logst.prev s.logst.stored = e)
    (Hsn : ls.snap = none ∨ ls.sapp = true) (Hun : ls.unpersisted = []) :
    ⊢ storedRecs γ s.logst.prev s.logst.stored -∗ ownRaftGhost (GF := GF) γ id (toPState s) md -∗
      ⌜StableOk ls e⌝ ∗ ownRaftGhost γ id (toPState s) md := by
  iintro #Hst Hg
  icases ownRaftGhost_storedRecs_keep γ id (toPState s) $$ Hg with ⟨Hg, #Hlr⟩
  unfold storedRecs
  icases Hst with ⟨%HwL, #HrL⟩
  icases Hlr with ⟨%HwF, #HrF⟩
  icases logRecs_agree γ _ _ _ _ $$ HrL HrF with %HRA
  isplitr
  · ipureintro
    intro Hhit
    obtain ⟨Hp, Hs, Hl⟩ := Hls
    refine ⟨Hsn, Hun, ?_⟩
    have Ht : plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) e.index' = some e.term' := by
      have := Hhit.2; rw [Hp, Hl] at this; exact this
    rw [Hs, Hl, Hp]
    exact stored_agree _ _ _ _ HwL HwF HRA He Ht
  iexact Hg

/-- Nothing stored has records. -/
theorem storedRecs_nil (γ : RaftNames) (b : entryID) : ⊢ storedRecs (GF := GF) γ b [] := by
  unfold storedRecs logRecs
  isplitr
  · ipureintro; intro k e h; simp at h
  · iapply (BigSepL.bigSepL_nil).2; iempintro

/-- The records of `stored`, at a state with the same `prev` and `stored`. -/
theorem storedRecs_eq (γ : RaftNames) (b b' : entryID) (L L' : List EntryM)
    (Hb : b' = b) (HL : L' = L) :
    ⊢ storedRecs (GF := GF) γ b L -∗ storedRecs γ b' L' := by
  subst Hb HL; iintro H; iexact H

-- (D22 S-d3b, 2026-10-21) `storedRecsP` (the records gated by `RNState.psnap`, D22 S-c to S-d3a) is
-- gone: the records are kept at the queued acknowledgement's boundary (`ackInv`).

/-! ### The acknowledgement across a restore (D22 S-d3b, 2026-10-21)

A `MsgSnap` may come between a `Ready` and its `Advance` (`node.go` steps the network while the
application persists the `Ready`). Its restore moves the log's boundary past the commit index, so
the queued `MsgStorageAppendResp` acknowledges entries of a log with another boundary: what the
storage holds after the `Ready`'s boundary `b` (`LogState.stored`). Its `stableTo` must then miss
(had it hit, the storage, at `b`, would be shadowed by the restored snapshot with a stable part
after it, and the next `Ready`'s `ApplySnapshot` then `Append` would panic on the gap). It does:
a hit at the acknowledged entry, by Log Matching between `stored` and the log (both with records),
puts `stored`'s entry at the restored boundary `p` at `p`'s term -- which the restore excluded.

That is a fact of the restore's moment, carried to the `Advance` (`ackBaseW`): the restore saw the
log without `p`'s last entry (`restore`'s `!matchTerm`, `SnapLogStep`), and `stored` agreed with
the log up to `offsetInProgress` (`LogPersistRel`); above it, a `MsgApp` of the acknowledgement's
term had cut the batch, at an entry the term's leader's log has and `stored` has not
(`ackLostW`, `AppTrunc`); the restored snapshot is in that leader's log too (`isMessage`'s
`snap`), so `stored` agreeing with it at `p` would agree with it below, at the cut, against the
cut. A later restore carries the fact on: the new boundary's snapshot is in the same leader's log,
which has `p`'s entry. All of it only while the term is the acknowledgement's: after a term change
the acknowledgement is stale (`raft.Step`'s lower-term arm: no `stableTo`). -/

/-- (D22 S-d3b) The term of a leader's entry is past `0`: its campaign does not wrap the term
(`CampOk`). -/
theorem isLeader_term_nz (γ : RaftNames) (id term : w64) :
    ⊢ isLeader (GF := GF) γ id term -∗ ⌜term ≠ W64 0⌝ := by
  unfold isLeader isWin isWinCore
  iintro ⟨%q, %c, ⟨%γw, %F0, %k, %M, -, #HcK, -, -, -⟩, -⟩
  icases isCampK_ok γ id term F0 k $$ HcK with %H
  ipureintro; exact H.term_nz

/-- (D22 S-d3b) A record's term is past `0`: a leader's (`isLeader_term_nz`) or a boot entry's
(`1`). -/
theorem isEntryR_term_nz (γ : RaftNames) (e : EntryM) (pt : w64) :
    ⊢ isEntryR (GF := GF) γ e pt -∗ ⌜e.Term' ≠ W64 0⌝ := by
  unfold isEntryR
  iintro (⟨%ldr, %_, %_, %_, %_, #Hl, -, -, -, -, -⟩ | ⟨%Hb, -⟩)
  · iapply isLeader_term_nz γ ldr e.Term' $$ Hl
  · ipureintro
    obtain ⟨-, -, Ht, -⟩ := Hb
    rw [Ht]; word

omit [GooseSemantics] go_gctx [StorageModel GF] sem package_sem in
/-- (Lean helper, as `StepGhost.lean`'s.) -/
private theorem ite_pos_elim' {PROP : Type _} [BI PROP] {c : Prop} [Decidable c] (P Q : PROP)
    (h : c) : (if c then P else Q) ⊢ P := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]

/-- (Lean helper, as `StepGhost.lean`'s `logRecs_lookup_b`.) One entry's record. -/
private theorem logRecs_lookup_b' (γ : RaftNames) (b : entryID) (es : List EntryM)
    (k : Nat) (e : EntryM) :
    es[k]? = some e → uint.Z b.index' + (k : Int) + 1 < 2 ^ 64 →
    ⊢ logRecs (GF := GF) γ b es -∗
      ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR γ e pt := by
  intro He Hr
  unfold logRecs
  iintro #H
  ihave #He' := BigSepL.bigSepL_lookup He $$ H
  iapply ite_pos_elim' _ _ Hr $$ He'

/-- (D22 S-d3b) The last entry of a non-empty log with records has a term past `0`. -/
theorem storedRecs_last_term (γ : RaftNames) (b : entryID) (L : List EntryM) (hne : L ≠ [])
    (Hnw : uint.Z b.index' + (L.length : Int) < 2 ^ 64) :
    ⊢ storedRecs (GF := GF) γ b L -∗
      ⌜(plogLast b L).term' ≠ W64 0 ∧
        plogTermAt b L (plogLast b L).index' = some (plogLast b L).term'⌝ := by
  iintro #H
  unfold storedRecs
  icases H with ⟨%Hwf, #Hr⟩
  obtain ⟨x, Hx⟩ : ∃ x, L.getLast? = some x := by
    cases h : L.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some x => exact ⟨x, rfl⟩
  have Hk := getLast?_some_getElem? L x Hx
  have Hlen : 0 < L.length := List.length_pos_iff.2 hne
  have Hxi := Hwf _ _ Hk
  have Hpl : plogLast b L = entId x := by simp [plogLast, Hx]
  rw [Hpl]
  icases logRecs_lookup_b' γ b L _ x Hk (by omega) $$ Hr with ⟨%pt, -, #He⟩
  icases isEntryR_term_nz γ x pt $$ He with %Ht
  ipureintro
  refine ⟨Ht, ?_⟩
  exact plogTermAt_lookup b L _ _ x Hk (by simp only [entId]; push_cast at Hxi ⊢; omega)

/-- (D22 S-d3b) No term of a node's log is above the node's term (`TermsLe`, `ownLogGhost`). -/
theorem ownRaftGhost_terms_le (γ : RaftNames) (id : w64) (ps : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id ps md ⊢
      ⌜∀ j x, plogTermAt ps.base ps.log j = some x → uint.Z x ≤ uint.Z ps.term⌝ ∗
        ownRaftGhost γ id ps md := by
  apply persistent_entails_right
  iintro H
  unfold ownRaftGhost
  icases H with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, Hlg⟩
  iNamed Hlg
  ipureintro
  intro j x Hx
  obtain ⟨Hfo, -, Htl⟩ := Hfull
  have hj := (plogTermAt_some_range _ _ _ _ Hx).1
  rw [← full_term_at ps.base fp ps.log j Hfo hj] at Hx
  exact (Htl j x Hx).1

/-- (D22 S-d3b) **The batch a `MsgApp` of term `t` cut** from what the storage holds after `b`
(`es`), above `offsetInProgress` `ip`: nothing (all of `es` is in progress), or an index `c`,
between the boundary and `ip`, at which a log of the leader of `t` (`leadFull`) has an entry and
`es` has another or none -- the cut (`AppTrunc`). -/
def ackLostW (γ : RaftNames) (t : w64) (b : entryID) (es : List EntryM) (ip : w64) : IProp GF :=
  iprop(⌜plogLastIndexZ b es < uint.Z ip⌝ ∨
    ∃ (c : w64) (G : List EntryM), ⌜uint.Z b.index' < uint.Z c ∧ uint.Z c ≤ uint.Z ip ∧
      (plogTermAt base0 G c).isSome ∧ plogTermAt base0 G c ≠ plogTermAt b es c⌝ ∗
      leadFull γ t G)

instance ackLostW_pers (γ : RaftNames) (t : w64) (b : entryID) (es : List EntryM) (ip : w64) :
    Persistent (ackLostW (GF := GF) γ t b es ip) := by
  unfold ackLostW; infer_instance

/-- (D22 S-d3b) **A restore's mark** on what the storage holds after `b` (`es`), at the restored
boundary `p`: `es` has no entry of `p`'s term at `p`'s index (what the acknowledgement's miss
needs), and a log of the leader of `t` has `p` (what a later restore needs). -/
def ackBaseW (γ : RaftNames) (t : w64) (b : entryID) (es : List EntryM) (p : entryID) :
    IProp GF :=
  iprop(⌜plogTermAt b es p.index' ≠ some p.term'⌝ ∗
    ∃ G, leadFull γ t G ∗ ⌜plogTermAt base0 G p.index' = some p.term'⌝)

instance ackBaseW_pers (γ : RaftNames) (t : w64) (b : entryID) (es : List EntryM) (p : entryID) :
    Persistent (ackBaseW (GF := GF) γ t b es p) := by
  unfold ackBaseW; infer_instance

/-- (D22 S-d3b) A queued acknowledgement of term `t` of the log up to `e` after the `Ready`'s
boundary `b`, at the node's state `s`: no restore since the `Ready` (the boundary and the pending
snapshot the `Ready`'s; at the term `t`, the cut, `ackLostW`), or a restore past `b` (at the term
`t`, with an entry acknowledged, its mark, `ackBaseW`). -/
abbrev ackArm (γ : RaftNames) (t : w64) (b : entryID) (e : Option entryID) (sn : Option SnapshotM)
    (s : NState) : IProp GF :=
  iprop((⌜s.logst.prev = b ∧ s.logst.snap = sn.map snapId⌝ ∗
          (∀ (_ : s.term = t), ackLostW γ t b s.logst.stored s.logst.inprogress)) ∨
        (⌜uint.Z b.index' < uint.Z s.logst.prev.index'⌝ ∗
          (∀ (_ : e ≠ none ∧ s.term = t), ackBaseW γ t b s.logst.stored s.logst.prev)))

instance ackArm_pers (γ : RaftNames) (t : w64) (b : entryID) (e : Option entryID)
    (sn : Option SnapshotM) (s : NState) : Persistent (ackArm (GF := GF) γ t b e sn s) := by
  unfold ackArm; infer_instance

/-- (D22 S-d3b, 2026-10-21) **What the node keeps for its queued storage acknowledgement** (`ownRawNode`'s
`Hstrecs`): the records of what the storage holds after the `Ready`'s boundary (`storedRecs`, for
Log Matching), and the acknowledgement's arm (`ackArm`). (Until S-d3b `storedRecsP γ psnap prev
stored`: the records at the log's boundary, while no restore since the `Ready`; with a restore
nothing, and `RawNode.Step` took a `MsgSnap` only with an empty queue.) -/
abbrev ackInv (γ : RaftNames) (rs : RNState) (s : NState) : IProp GF :=
  iprop(∀ (t : w64) (b : entryID) (e : Option entryID) (sn : Option SnapshotM)
      (_ : Pending.appendAck t b e sn ∈ rs.steps),
    storedRecs γ b s.logst.stored ∗ ackArm γ t b e sn s)

instance ackInv_pers (γ : RaftNames) (rs : RNState) (s : NState) :
    Persistent (ackInv (GF := GF) γ rs s) := by
  unfold ackInv; infer_instance

/-- No storage acknowledgement queued: nothing to keep. -/
theorem ackInv_none (γ : RaftNames) (rs : RNState) (s : NState)
    (h : ∀ t b e sn, Pending.appendAck t b e sn ∉ rs.steps) :
    ⊢ ackInv (GF := GF) γ rs s := by
  unfold ackInv
  iintro %t %b %e %sn %hm
  exact absurd hm (h t b e sn)

theorem ackLostW_mono (γ : RaftNames) (t : w64) (b : entryID) (es : List EntryM) {ip ip' : w64}
    (h : uint.Z ip ≤ uint.Z ip') :
    ackLostW (GF := GF) γ t b es ip ⊢ ackLostW γ t b es ip' := by
  unfold ackLostW
  iintro (%H | ⟨%c, %G, %Hc, #HG⟩)
  · ileft; ipureintro; omega
  · iright; iexists c, G; iframe HG; ipureintro
    exact ⟨Hc.1, by omega, Hc.2.2.1, Hc.2.2.2⟩

/-- **`ackInv` across a step that keeps the boundary, the pending snapshot and what the storage
holds**, does not move the term back nor `offsetInProgress` (every step but a `MsgSnap`'s and a
truncating `MsgApp`'s), with the queue unchanged. -/
theorem ackInv_keep (γ : RaftNames) {rs rs' : RNState} {s s' : NState}
    (hst : rs'.steps = rs.steps) (Hstok : StepsOk s rs.steps)
    (hterm : uint.Z s.term ≤ uint.Z s'.term)
    (hpv : s'.logst.prev = s.logst.prev) (hsn : s'.logst.snap = s.logst.snap)
    (hsd : s'.logst.stored = s.logst.stored)
    (hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress) :
    ackInv (GF := GF) γ rs s ⊢ ackInv γ rs' s' := by
  iintro #H
  unfold ackInv
  iintro %t %b %e %sn %hm
  rw [hst] at hm
  have Hpo := stepsOk_ack Hstok hm
  icases H $$ %t %b %e %sn %hm with ⟨#Hr, #Ha⟩
  unfold ackArm
  rw [hsd, hpv, hsn]
  iframe Hr
  icases Ha with (⟨%Hp, #Hl⟩ | ⟨%Hp, #Hb⟩)
  · ileft
    isplitr
    · ipureintro; exact Hp
    iintro %ht
    ihave #Hl' := Hl $$ %(ack_term_back Hpo.1 hterm ht)
    iapply ackLostW_mono γ t b _ hip $$ Hl'
  · iright
    isplitr
    · ipureintro; exact Hp
    iintro %ht
    iapply Hb $$ %(And.intro ht.1 (ack_term_back Hpo.1 hterm ht.2))

/-- (D22 S-d3b) **A restore's mark, established** (`ackBaseW`, the pure core): with what the
storage holds after `b` (`es`) agreeing with a log `G2` of the leader of `t` that has the restored
snapshot `p`'s entry, down from `p` (Log Matching, `RecsAgree`), `es` agrees with the node's log
below `offsetInProgress` `ip` (`persistRel_agree`), and the cut above it (`ackLostW`: `G` agrees
with `G2`, `leadFull_agree`), `es` having `p`'s term at `p` would make the log have it, against the
restore's `!matchTerm`. -/
theorem nobase_core {b p : entryID} {es R G2 : List EntryM} {ip : w64}
    (HwE : PlogWf b es) (HwG : PlogWfR base0 G2) (HRA : RecsAgree b es base0 G2)
    (HG2 : plogTermAt base0 G2 p.index' = some p.term')
    (Hbp : uint.Z b.index' < uint.Z p.index')
    (Hagree : ∀ j : w64, uint.Z b.index' < uint.Z j → uint.Z j < uint.Z ip →
      plogTermAt b R j = plogTermAt b es j)
    (Hnm : ¬ PlogMatches b R p)
    (Hcut : plogLastIndexZ b es < uint.Z ip ∨
      ∃ (c : w64), uint.Z b.index' < uint.Z c ∧ uint.Z c ≤ uint.Z ip ∧
        ((plogTermAt base0 G2 c).isSome → plogTermAt base0 G2 c ≠ plogTermAt b es c)) :
    plogTermAt b es p.index' ≠ some p.term' := by
  intro Hes
  have Hmd := plog_match_down b es base0 G2 p.index' (PlogWf_wfR _ _ HwE) HwG HRA
    (by rw [Hes]; rfl) (by rw [Hes, HG2])
  have Hrange := plogTermAt_some_range _ _ _ _ Hes
  by_cases hlt : uint.Z p.index' < uint.Z ip
  · apply Hnm
    unfold PlogMatches
    rw [Hagree _ Hbp hlt]; exact Hes
  · rcases Hcut with Hc | ⟨c, Hc1, Hc2, Hc3⟩
    · omega
    · have hG2c : (plogTermAt base0 G2 c).isSome := by
        apply full_term_at_some G2 c p.index' (by rw [HG2]; rfl) (by omega)
      apply Hc3 hG2c
      exact (Hmd c (by omega) (by rw [base0_index]; exact uint_Z_nonneg _) (by omega)).symm

/-- (D22 S-d3b) **The acknowledgement misses after a restore**: an entry `x` of what the storage
holds after `b` (or `b` itself) is not where the log (at a later boundary `p`, `es` without `p`'s
entry) would hit, by Log Matching between the two logs' records (`stored_agree`'s, across
boundaries). -/
theorem stableHit_miss {b : entryID} {es : List EntryM} {ls : LogState}
    (HwE : PlogWf b es) (HwR : PlogWf ls.prev (ls.sents ++ ls.uents))
    (HRA : RecsAgree b es ls.prev (ls.sents ++ ls.uents))
    (Hbp : uint.Z b.index' < uint.Z ls.prev.index')
    (Hnb : plogTermAt b es ls.prev.index' ≠ some ls.prev.term') :
    ¬ StableHit ls (plogLast b es) := by
  rintro ⟨⟨Ho, -⟩, Ht⟩
  unfold logOffset at Ho
  have Hli := plogLast_index b es HwE
  have HtE : plogTermAt b es (plogLast b es).index' = some (plogLast b es).term' := by
    cases Hl : es.getLast? with
    | none =>
      have : es = [] := List.getLast?_eq_none_iff.mp Hl
      subst this
      simp only [plogLast, List.getLast?_nil] at Ho ⊢
      exfalso; omega
    | some x =>
      have Hk := getLast?_some_getElem? es x Hl
      have He : plogLast b es = entId x := by simp [plogLast, Hl]
      have Hpos : 0 < es.length := by
        cases es with
        | nil => simp at Hl
        | cons _ _ => simp
      have Hx := HwE _ _ Hk
      rw [He]
      exact plogTermAt_lookup b es _ _ x Hk (by simp only [entId]; push_cast at Hx ⊢; omega)
  have Hmd := plog_match_down b es ls.prev (ls.sents ++ ls.uents) (plogLast b es).index'
    (PlogWf_wfR _ _ HwE) (PlogWf_wfR _ _ HwR) HRA (by rw [HtE]; rfl) (by rw [HtE, Ht])
  have := Hmd ls.prev.index' (by omega) (Int.le_refl _) (by omega)
  rw [plogTermAt_base] at this
  exact Hnb this

/-- (D22 S-d3b) A restore's mark carried to a later restore (the pure core): `es` without the
boundary `p`'s term at `p`, and logs of the leader of the term with `p` (`Gp`) and with the new
boundary `q` (`G2`, past `p`): `es` with `q`'s term at `q` would agree with `G2` down to `p`, where
`G2` agrees with `Gp`. -/
theorem nobase_core2 {b p q : entryID} {es G2 : List EntryM}
    (HwE : PlogWf b es) (HwG : PlogWfR base0 G2) (HRA : RecsAgree b es base0 G2)
    (HG2 : plogTermAt base0 G2 q.index' = some q.term')
    (Hbp : uint.Z b.index' < uint.Z p.index') (Hpq : uint.Z p.index' ≤ uint.Z q.index')
    (HGp : (plogTermAt base0 G2 p.index').isSome → plogTermAt base0 G2 p.index' = some p.term')
    (Hnb : plogTermAt b es p.index' ≠ some p.term') :
    plogTermAt b es q.index' ≠ some q.term' := by
  intro Hes
  have Hmd := plog_match_down b es base0 G2 q.index' (PlogWf_wfR _ _ HwE) HwG HRA
    (by rw [Hes]; rfl) (by rw [Hes, HG2])
  have hG2p : (plogTermAt base0 G2 p.index').isSome :=
    full_term_at_some G2 p.index' q.index' (by rw [HG2]; rfl) Hpq
  apply Hnb
  rw [Hmd p.index' (by omega) (by rw [base0_index]; exact uint_Z_nonneg _) Hpq]
  exact HGp hG2p

/-- (D22 S-d3b) A `MsgApp`'s entries are in its leader's log (`isMessage`'s `app`, as a full log
from the start, `leadFull`). -/
theorem isMessage_app_leadFull (γ : RaftNames) (m : MessageM) (ents : List EntryM) :
    isMessage (GF := GF) γ (absMsg .app m ents) ⊢
      □ (∀ e, ⌜e ∈ ents⌝ -∗ ∃ G, leadFull γ m.Term' G ∗
          ⌜plogTermAt base0 G e.Index' = some e.Term'⌝) := by
  unfold isMessage absMsg absMsgFrom
  iintro ⟨%Hpay, -, ⟨%bL, %l, %fp, #Hlp, %Hpure, #Hfull, -⟩, -⟩
  imodintro
  iintro %e %He
  iexists fp ++ l
  isplitr
  · iapply leadFull_intro γ m.From' m.Term' bL l fp $$ Hlp Hfull
  icases lpfull_fp γ m.From' m.Term' bL l fp $$ Hfull with ⟨-, %Hfp⟩
  ipureintro
  obtain ⟨Hwf, Hnw⟩ := Hpay
  simp only [Msg.mkV] at Hwf Hnw Hpure
  obtain ⟨k, Hk⟩ := List.getElem?_of_mem He
  have Hki := Hwf k e Hk
  have Hkl : k < ents.length := (List.getElem?_eq_some_iff.1 Hk).1
  have Hb := plog_prefix_batch bL l (entryID.mk m.LogTerm' m.Index') ents Hnw Hpure.1 Hpure.2
    e.Index' (by simp only at Hki ⊢; push_cast at Hki; omega)
    (by simp only at Hki ⊢; push_cast at Hki; omega)
  have Hr := (plogTermAt_some_range _ _ _ _ Hpure.1).1
  rw [full_term_at bL fp l _ Hfp.1 (by simp only at Hki Hr; push_cast at Hki; omega), Hb]
  exact plogTermAt_lookup _ ents _ k e Hk (by simp only at Hki ⊢; exact Hki)

/-- (D22 S-d3b) A `MsgSnap`'s snapshot is in its leader's log (`isMessage`'s `snap`). -/
theorem isMessage_snap_leadFull (γ : RaftNames) (m : MessageM) (sv : SnapshotM)
    (voters : CSLists) :
    isMessage (GF := GF) γ (absSnap m sv voters) ⊢
      ∃ G, leadFull γ m.Term' G ∗
        ⌜plogTermAt base0 G (snapId sv).index' = some (snapId sv).term'⌝ := by
  unfold isMessage absSnap absSnapFrom
  iintro ⟨-, -, ⟨%bL, %l, %fp, #Hlp, %Hpure, #Hfull, -⟩, -⟩
  iexists fp ++ l
  isplitr
  · iapply leadFull_intro γ m.From' m.Term' bL l fp $$ Hlp Hfull
  icases lpfull_fp γ m.From' m.Term' bL l fp $$ Hfull with ⟨-, %Hfp⟩
  ipureintro
  simp only [Msg.mkS] at Hpure
  have Hr := (plogTermAt_some_range _ _ _ _ Hpure).1
  show plogTermAt base0 (fp ++ l) sv.Metadata'.Index' = some sv.Metadata'.Term'
  rw [full_term_at bL fp l _ Hfp.1 Hr]
  exact Hpure

/-- (2026-12-01, #66 T3b) A `MsgSnap`'s snapshot is in its leader's log, with the leader's commit
certificate at its index (`isMessage`'s `snap`). -/
theorem isMessage_snap_cert (γ : RaftNames) (m : MessageM) (sv : SnapshotM) (voters : CSLists) :
    isMessage (GF := GF) γ (absSnap m sv voters) ⊢
      ∃ G, leadFull γ m.Term' G ∗
        ⌜plogTermAt base0 G (snapId sv).index' = some (snapId sv).term'⌝ ∗
        commitIn γ G (snapId sv).index' m.Term' := by
  unfold isMessage absSnap absSnapFrom
  iintro ⟨-, -, ⟨%bL, %l, %fp, #Hlp, %Hpure, #Hfull, #Hc, -⟩, -⟩
  iexists fp ++ l
  isplitr
  · iapply leadFull_intro γ m.From' m.Term' bL l fp $$ Hlp Hfull
  icases lpfull_fp γ m.From' m.Term' bL l fp $$ Hfull with ⟨-, %Hfp⟩
  isplitr
  · ipureintro
    simp only [Msg.mkS] at Hpure
    have Hr := (plogTermAt_some_range _ _ _ _ Hpure).1
    show plogTermAt base0 (fp ++ l) sv.Metadata'.Index' = some sv.Metadata'.Term'
    rw [full_term_at bL fp l _ Hfp.1 Hr]
    exact Hpure
  iExactEq Hc
  all_goals rfl

/-- (D22 S-d3b) **`ackInv` across a `MsgApp`'s step**: as `ackInv_keep`, but for `offsetInProgress`,
which a truncation moves back (`AppTrunc`) -- to a cut, an entry of the message's batch, which its
leader's log has (`isMessage_app_leadFull`) and the log, which agreed with `stored` there
(`persistRel_agree`), did not have. -/
theorem ackInv_app (γ : RaftNames) {rs rs' : RNState} {s s' : NState} {m : MessageM}
    {ents : List EntryM} (hst : rs'.steps = rs.steps) (Hstok : StepsOk s rs.steps)
    (hterm : uint.Z s.term ≤ uint.Z s'.term)
    (hpv : s'.logst.prev = s.logst.prev) (hsn : s'.logst.snap = s.logst.snap)
    (hsd : s'.logst.stored = s.logst.stored) (Htr : AppTrunc m ents s s')
    (Hrel : (∃ t b e sn, Pending.appendAck t b e sn ∈ rs.steps ∧ s.logst.prev = b ∧
        s.logst.snap = sn.map snapId) →
      ∀ j : w64, uint.Z s.logst.prev.index' < uint.Z j →
      uint.Z j < uint.Z s.logst.inprogress →
      plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) j =
        plogTermAt s.logst.prev s.logst.stored j)
    (Hcm : uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed) :
    ⊢ ackInv (GF := GF) γ rs s -∗
      □ (∀ e, ⌜e ∈ ents⌝ -∗ ∃ G, leadFull γ m.Term' G ∗
          ⌜plogTermAt base0 G e.Index' = some e.Term'⌝) -∗
      ackInv γ rs' s' := by
  iintro #H #Hents
  by_cases hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress
  · iapply ackInv_keep γ hst Hstok hterm hpv hsn hsd hip $$ H
  have hlt : uint.Z s'.logst.inprogress < uint.Z s.logst.inprogress := by omega
  obtain ⟨Htm, Hcm', e, He, Hei, Hnm⟩ := Htr.1 hlt
  unfold ackInv
  iintro %t %b %e0 %sn %hm
  rw [hst] at hm
  have Hpo := stepsOk_ack Hstok hm
  icases H $$ %t %b %e0 %sn %hm with ⟨#Hr, #Ha⟩
  unfold ackArm
  rw [hsd, hpv, hsn]
  iframe Hr
  icases Ha with (⟨%Hp, -⟩ | ⟨%Hp, #Hb⟩)
  · ileft
    isplitr
    · ipureintro; exact Hp
    iintro %ht
    have Hrel' := Hrel ⟨t, b, e0, sn, hm, Hp⟩
    obtain ⟨Hpb, -⟩ := Hp
    icases Hents $$ %e %He with ⟨%G, #HG, %HGe⟩
    rw [← ht, Htm]
    unfold ackLostW
    iright
    iexists s'.logst.inprogress, G
    iframe HG
    ipureintro
    have Hlt0 : uint.Z s.logst.prev.index' < uint.Z s'.logst.inprogress := by omega
    rw [← Hei] at Hlt0 ⊢
    refine ⟨by rw [← Hpb]; exact Hlt0, Int.le_refl _, by rw [HGe]; rfl, ?_⟩
    rw [HGe, ← Hpb, ← Hrel' _ Hlt0 (by rw [Hei]; exact hlt)]
    intro Hc
    exact Hnm Hc.symm
  · iright
    isplitr
    · ipureintro; exact Hp
    iintro %ht
    iapply Hb $$ %(And.intro ht.1 (ack_term_back Hpo.1 hterm ht.2))

/-- (D22 S-d3b) **`ackInv` across a `MsgSnap`'s step**: kept (`ackInv_keep`) if the log is (a stale
snapshot, or one the log has), and otherwise -- a restore past the commit index, of a snapshot the
message's leader's log has (`isMessage_snap_leadFull`) and the log had not -- the restored arm,
its mark established (`nobase_core`, from the cut, `ackLostW`; `nobase_core2`, from a mark). -/
theorem ackInv_snap (γ : RaftNames) {rs rs' : RNState} {s s' : NState} {m : MessageM}
    {sv : SnapshotM} (hst : rs'.steps = rs.steps) (Hstok : StepsOk s rs.steps)
    (hterm : uint.Z s.term ≤ uint.Z s'.term) (hsd : s'.logst.stored = s.logst.stored)
    (Hsl : SnapLogStep sv m s s')
    (Hrel : (∃ t b e sn, Pending.appendAck t b e sn ∈ rs.steps ∧ s.logst.prev = b ∧
        s.logst.snap = sn.map snapId) →
      ∀ j : w64, uint.Z s.logst.prev.index' < uint.Z j →
      uint.Z j < uint.Z s.logst.inprogress →
      plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) j =
        plogTermAt s.logst.prev s.logst.stored j)
    (Hcm : uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed) :
    ⊢ ackInv (GF := GF) γ rs s -∗
      (∃ G, leadFull γ m.Term' G ∗
        ⌜plogTermAt base0 G (snapId sv).index' = some (snapId sv).term'⌝) -∗
      ackInv γ rs' s' := by
  iintro #H #HG2
  rcases Hsl with ⟨hpv, hsn, -, hip, -⟩ | ⟨Htm, hpv, hsn, -, Hgt, Hnm, -⟩
  · iapply ackInv_keep γ hst Hstok hterm hpv hsn hsd (by rw [hip]; exact Int.le_refl _) $$ H
  icases HG2 with ⟨%G2, #HG2, %HG2p⟩
  ihave ⟨%HwG2, #HrG2⟩ := leadFull_wf γ m.Term' G2 $$ HG2
  unfold ackInv
  iintro %t %b %e0 %sn %hm
  rw [hst] at hm
  have Hpo := stepsOk_ack Hstok hm
  icases H $$ %t %b %e0 %sn %hm with ⟨#Hr, #Ha⟩
  unfold ackArm
  rw [hsd, hpv]
  iframe Hr
  iunfold storedRecs at Hr
  icases Hr with ⟨%HwE, #HrE⟩
  icases logRecs_agree γ _ _ _ _ $$ HrE HrG2 with %HRA
  iright
  icases Ha with (⟨%Hp, #Hl⟩ | ⟨%Hp, #Hb⟩)
  · have Hrel' := Hrel ⟨t, b, e0, sn, hm, Hp⟩
    obtain ⟨Hpb, -⟩ := Hp
    isplitr
    · ipureintro
      show uint.Z b.index' < uint.Z sv.Metadata'.Index'
      rw [← Hpb]; omega
    iintro %ht
    have Ht0 : s.term = t := ack_term_back Hpo.1 hterm ht.2
    have HmT : m.Term' = t := Htm.symm.trans ht.2
    unfold ackBaseW
    isplitr
    · ihave #Hl' := Hl $$ %Ht0
      unfold ackLostW
      icases Hl' with (%Hc | ⟨%c, %G, %Hc, #HG⟩)
      · ipureintro
        rw [Hpb] at Hnm
        exact nobase_core HwE (PlogWf_wfR _ _ HwG2.1) HRA HG2p
          (by rw [← Hpb]; show _ < uint.Z sv.Metadata'.Index'; omega)
          (fun j h1 h2 => by rw [← Hpb]; exact Hrel' j (by rw [Hpb]; exact h1) h2) Hnm (.inl Hc)
      · rw [← HmT]
        ihave %Hag : ⌜(plogTermAt base0 G2 c).isSome →
            plogTermAt base0 G c = plogTermAt base0 G2 c⌝ $$ []
        · by_cases hs : (plogTermAt base0 G2 c).isSome
          · icases leadFull_agree γ m.Term' G G2 c Hc.2.2.1 hs $$ HG HG2 with %Hq
            ipureintro; exact fun _ => Hq
          · ipureintro; exact fun h => absurd h hs
        ipureintro
        rw [Hpb] at Hnm
        refine nobase_core HwE (PlogWf_wfR _ _ HwG2.1) HRA HG2p
          (by rw [← Hpb]; show _ < uint.Z sv.Metadata'.Index'; omega)
          (fun j h1 h2 => by rw [← Hpb]; exact Hrel' j (by rw [Hpb]; exact h1) h2) Hnm
          (.inr ⟨c, Hc.1, Hc.2.1, fun hs => ?_⟩)
        rw [← Hag hs]; exact Hc.2.2.2
    · iexists G2; rw [← HmT]; iframe HG2; ipureintro; exact HG2p
  · isplitr
    · ipureintro
      show uint.Z b.index' < uint.Z sv.Metadata'.Index'
      omega
    iintro %ht
    have Ht0 : s.term = t := ack_term_back Hpo.1 hterm ht.2
    have HmT : m.Term' = t := Htm.symm.trans ht.2
    ihave #Hb' := Hb $$ %(And.intro ht.1 Ht0)
    iunfold ackBaseW at Hb'
    icases Hb' with ⟨%Hnb, %Gp, #HGp, %HGpp⟩
    unfold ackBaseW
    isplitr
    · ihave %Hag : ⌜(plogTermAt base0 G2 s.logst.prev.index').isSome →
          plogTermAt base0 G2 s.logst.prev.index' = some s.logst.prev.term'⌝ $$ []
      · by_cases hs : (plogTermAt base0 G2 s.logst.prev.index').isSome
        · ihave #HGp' : leadFull γ m.Term' Gp $$ []
          · rw [HmT]; iexact HGp
          icases leadFull_agree γ m.Term' Gp G2 s.logst.prev.index' (by rw [HGpp]; rfl) hs
            $$ HGp' HG2 with %Hq
          ipureintro; exact fun _ => by rw [← Hq]; exact HGpp
        · ipureintro; exact fun h => absurd h hs
      ipureintro
      exact nobase_core2 HwE (PlogWf_wfR _ _ HwG2.1) HRA HG2p Hp
        (by show _ ≤ uint.Z sv.Metadata'.Index'; omega) Hag Hnb
    · iexists G2; rw [← HmT]; iframe HG2; ipureintro; exact HG2p

/-! ## The `RawNode` struct, with `raft` shared (2026-10-10)

The `AccessStrict` instances for `rawNodeOwn` are scoped (`open RawNodeOwnAccess`): the
`AccessStrict` classes' last parameters are `outParam`s, so a global instance would be
tried for a field of a whole-struct points-to as well (`NewRawNode`'s) and win.

`rawNodeOwn l v` is `l ↦ v` with the field nobody writes after `NewRawNode` -- `raft`, the
pointer to the raft struct -- persistent: `node.go`'s `Tick` reads `n.rn.raft` while `run`
owns the node (`raftOwn`, `InvRaftPhys.lean`, for the raft struct's own fields). (2026-10-16,
stage R5: `prevHardSt` is a `*pb.HardState`, `stepsOnAdvance` a `[]*pb.Message`.) -/
def rawNodeOwn (l : Loc) (v : RawNode) : IProp GF :=
  iprop("#H_raft" ∷ l.[RawNode, go!"raft"] ↦□ v.raft' ∗
    "H_asyncStorageWrites" ∷ l.[RawNode, go!"asyncStorageWrites"] ↦ v.asyncStorageWrites' ∗
    "H_prevSoftSt" ∷ l.[RawNode, go!"prevSoftSt"] ↦ v.prevSoftSt' ∗
    "H_prevHardSt" ∷ l.[RawNode, go!"prevHardSt"] ↦ v.prevHardSt' ∗
    "H_stepsOnAdvance" ∷ l.[RawNode, go!"stepsOnAdvance"] ↦ v.stepsOnAdvance')

theorem rawNodeOwn_of_pts (l : Loc) (v : RawNode) :
    ⊢ (l ↦ v : IProp GF) ==∗ rawNodeOwn l v := by
  iintro Hl
  rw [typedPointsto_unseal_eq l v]
  icases Hl with ⟨Hf, -⟩
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hf
  ipersist raft
  imodintro
  unfold rawNodeOwn
  simp only [named]
  iframe
  try iframe #

theorem rawNodeOwn_raft (l : Loc) (v : RawNode) :
    ⊢ rawNodeOwn (GF := GF) l v -∗ l.[RawNode, go!"raft"] ↦□ v.raft' := by
  iintro H; unfold rawNodeOwn; iNamed H; iexact H_raft

local macro "rawNodeOwn_access " f:ident : tactic =>
  `(tactic| (constructor
             unfold rawNodeOwn
             iintro H
             iNamed H
             isplitl [$f:ident]
             · iexact $f:ident
             iintro $f:ident
             simp only [named]
             iframe
             try iframe #))

namespace RawNodeOwnAccess

scoped instance (priority := high) rawNodeOwn_access_load_raft (l : Loc) (v : RawNode) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"raft"] ↦□ v.raft')
      (l.[RawNode, go!"raft"] ↦□ v.raft') (rawNodeOwn l v) (rawNodeOwn l v) := by
  constructor
  unfold rawNodeOwn
  iintro H
  iNamed H
  iframe H_raft
  iintro -
  iframe
  try iframe #

scoped instance (priority := high) rawNodeOwn_access_load_asyncStorageWrites (l : Loc) (v : RawNode) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"asyncStorageWrites"] ↦ v.asyncStorageWrites') (l.[RawNode, go!"asyncStorageWrites"] ↦ v.asyncStorageWrites')
      (rawNodeOwn l v) (rawNodeOwn l v) := by
  rawNodeOwn_access H_asyncStorageWrites

scoped instance (priority := high) rawNodeOwn_access_store_asyncStorageWrites (l : Loc) (v : RawNode) (x : Bool) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"asyncStorageWrites"] ↦ v.asyncStorageWrites') (l.[RawNode, go!"asyncStorageWrites"] ↦ x)
      (rawNodeOwn l v) (rawNodeOwn l { v with asyncStorageWrites' := x }) := by
  rawNodeOwn_access H_asyncStorageWrites

scoped instance (priority := high) rawNodeOwn_access_load_prevSoftSt (l : Loc) (v : RawNode) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"prevSoftSt"] ↦ v.prevSoftSt') (l.[RawNode, go!"prevSoftSt"] ↦ v.prevSoftSt')
      (rawNodeOwn l v) (rawNodeOwn l v) := by
  rawNodeOwn_access H_prevSoftSt

scoped instance (priority := high) rawNodeOwn_access_store_prevSoftSt (l : Loc) (v : RawNode) (x : Loc) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"prevSoftSt"] ↦ v.prevSoftSt') (l.[RawNode, go!"prevSoftSt"] ↦ x)
      (rawNodeOwn l v) (rawNodeOwn l { v with prevSoftSt' := x }) := by
  rawNodeOwn_access H_prevSoftSt

scoped instance (priority := high) rawNodeOwn_access_load_prevHardSt (l : Loc) (v : RawNode) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"prevHardSt"] ↦ v.prevHardSt') (l.[RawNode, go!"prevHardSt"] ↦ v.prevHardSt')
      (rawNodeOwn l v) (rawNodeOwn l v) := by
  rawNodeOwn_access H_prevHardSt

scoped instance (priority := high) rawNodeOwn_access_store_prevHardSt (l : Loc) (v : RawNode) (x : Loc) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"prevHardSt"] ↦ v.prevHardSt') (l.[RawNode, go!"prevHardSt"] ↦ x)
      (rawNodeOwn l v) (rawNodeOwn l { v with prevHardSt' := x }) := by
  rawNodeOwn_access H_prevHardSt

scoped instance (priority := high) rawNodeOwn_access_load_stepsOnAdvance (l : Loc) (v : RawNode) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"stepsOnAdvance"] ↦ v.stepsOnAdvance') (l.[RawNode, go!"stepsOnAdvance"] ↦ v.stepsOnAdvance')
      (rawNodeOwn l v) (rawNodeOwn l v) := by
  rawNodeOwn_access H_stepsOnAdvance

scoped instance (priority := high) rawNodeOwn_access_store_stepsOnAdvance (l : Loc) (v : RawNode) (x : GoSlice) :
    AccessStrict (PROP := IProp GF) (l.[RawNode, go!"stepsOnAdvance"] ↦ v.stepsOnAdvance') (l.[RawNode, go!"stepsOnAdvance"] ↦ x)
      (rawNodeOwn l v) (rawNodeOwn l { v with stepsOnAdvance' := x }) := by
  rawNodeOwn_access H_stepsOnAdvance

end RawNodeOwnAccess

/-- In the dynamic mode, a committed log no longer than the node's commit index -- the committed
log a `RawNode` handed out, `delivered` -- is a prefix of the node's full log (2026-10-14,
stage B7 part 2): both are prefixes of the global committed log (`isCommitted_agree`), and the
node's full prefix is its ghost part's (`FullOk_unique`). -/
theorem ownStepGhost_deliv (γ : RaftNames) (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0)
    (g : RGh) (c : CfgM) (id : w64) (s : NState) (D : List EntryM)
    (Hlen : (D.length : Int) ≤ uint.Z s.logst.committed) :
    ⊢ isCommitted γ D -∗ ownStepGhost (GF := GF) γ (.dyn dec c0 h0 g) c id s -∗
      ⌜D <+: (rOf s g).full⌝ ∗ ownStepGhost γ (.dyn dec c0 h0 g) c id s := by
  iintro #HD H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hr⟩
  icases (entails_wand (persistent_entails_left (ownRaftGhost_cmt γ id (toPState s)))) $$ Hg
    with ⟨Hg, %fp', %Hf', #Hfr', #Hc⟩
  iunfold ghostRest at Hr
  iunfold ghostRestM at Hr
  icases Hr with ⟨%Hnl, ⟨%HC, #HM, #Hfr⟩, #Hcl⟩
  icases FullOk_unique γ (toPState s).base fp' g.fp Hf' HC.2.full $$ Hfr' Hfr with %He
  icases isCommitted_agree γ _ _ $$ HD Hc with %Hag
  isplitr
  · ipureintro
    unfold cprefix at Hag
    have Hfull : (rOf s g).full = fp' ++ (toPState s).log := by
      simp only [RState.full, rOf.proj_fp, rOf.proj_p]; rw [He]
    have Hfl := HC.2.full_length
    have Hcl := HC.2.commit_last
    rw [Hfull] at Hfl
    simp only [rOf.proj_p] at Hcl Hfl
    have hn : (uint.Z (toPState s).commit).toNat ≤ (fp' ++ (toPState s).log).length := by
      have := uint_Z_nonneg (toPState s).commit; omega
    have hPl : ((fp' ++ (toPState s).log).take (uint.Z (toPState s).commit).toNat).length =
        (uint.Z (toPState s).commit).toNat := by
      rw [List.length_take]; omega
    rw [Hfull]
    rcases Hag with h | h
    · exact h.trans (List.take_prefix _ _)
    · have hc' : D.length ≤ (uint.Z (toPState s).commit).toNat := by
        show D.length ≤ (uint.Z s.logst.committed).toNat; omega
      have heq := h.eq_of_length (by have := h.length_le; omega)
      rw [← heq]; exact List.take_prefix _ _
  iunfold ownStepGhost
  iframe Hg
  iunfold ghostRest
  iunfold ghostRestM
  isplitr
  · ipureintro; exact Hnl
  isplitr
  · isplitr
    · ipureintro; exact HC
    iframe HM
    iexact Hfr
  iexact Hcl

/-! ## The one predicate for a `RawNode` -/

/-- The persistent `stepDownOnRemoval` field (2026-10-14, stage B7 part 2): nobody writes it
after `newRaft`. (2026-10-14 to 2026-10-25 also on in the dynamic mode, so that a leader an
`ApplyConfChange` removes steps down; since T-M M2c either way: without it the leader stays
leader outside the configuration, `switchToConfig`.) -/
def sdrOk (r : Loc) (_md : RNMode) : IProp GF :=
  iprop(∃ b : Bool, r.[raft, go!"stepDownOnRemoval"] ↦□ b)

instance sdrOk_pers (r : Loc) (md : RNMode) : Persistent (sdrOk (GF := GF) r md) := by
  unfold sdrOk; infer_instance

/-- The pending queue's messages, owned, with their records (2026-10-16, stage R5): `ownRawNode`'s
`Hpend`. -/
abbrev pendList (γ : RaftNames) (id : w64) (W : DurMaps) (steps : List Loc) (ps : List Pending) :
    IProp GF :=
  iprop([∗list] _k ↦ l;p ∈ steps;ps, ∃ st, msgIn l DFrac.discard st ∗ pendingRel γ id W st p)

/-- The empty queue. -/
theorem pendList_nil (γ : RaftNames) (id : w64) (W : DurMaps) :
    ⊢ pendList (GF := GF) γ id W [] [] := by
  iapply (BigSepL2.bigSepL2_nil (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗
    pendingRel γ id W st p))).2
  iempintro

/-- (D22l) `prevHardSt`: a pointer to a read-only hard state `h` (`hsRO`), the record `ph`
(`RNState.phs`), with its witness (`phsWit`: the hard state of an earlier `Ready`, or zero). -/
def prevHS (γ : RaftNames) (p : Loc) (h ph : HardStateM) : IProp GF :=
  iprop(hsRO p h ∗ ⌜h = ph⌝ ∗ phsWit γ h)

instance prevHS_persistent (γ : RaftNames) (p : Loc) (h ph : HardStateM) :
    Persistent (prevHS (GF := GF) γ p h ph) := by
  unfold prevHS; infer_instance

theorem prevHS_hsRO (γ : RaftNames) (p : Loc) (h ph : HardStateM) :
    prevHS (GF := GF) γ p h ph ⊢ hsRO p h := by
  unfold prevHS; iintro ⟨#H, -, -⟩; iexact H

theorem prevHS_eq (γ : RaftNames) (p : Loc) (h ph : HardStateM) :
    prevHS (GF := GF) γ p h ph ⊢ ⌜h = ph⌝ := by
  unfold prevHS; iintro ⟨-, %H, -⟩; ipureintro; exact H

theorem prevHS_wit (γ : RaftNames) (p : Loc) (h ph : HardStateM) :
    prevHS (GF := GF) γ p h ph ⊢ phsWit γ ph := by
  unfold prevHS; iintro ⟨-, %H, #W⟩; subst H; iexact W

theorem prevHS_of_zero (γ : RaftNames) (p : Loc) (h : HardStateM) (Hz : h = hsZero) :
    hsRO (GF := GF) p h ⊢ prevHS γ p h hsZero := by
  unfold prevHS; iintro #H; iframe H; subst Hz
  isplitr; · ipureintro; rfl
  iapply phsWit_zero

theorem prevHS_intro (γ : RaftNames) (p : Loc) (h : HardStateM) :
    ⊢ hsRO (GF := GF) p h -∗ phsWit γ h -∗ prevHS γ p h h := by
  unfold prevHS; iintro #H #W; iframe H W; ipureintro; rfl

/-- (D22 S-d3a, 2026-10-21) The queue while a snapshot is lent (`RNState.slent`): half of the
snapshot handed out (the other half is the application's, `rd.Snapshot`), and the queue once the
whole snapshot is back -- its acknowledgement shares the pointer (`newStorageAppendRespMsg`). -/
abbrev lentPend (o : Option SnapLoan) (P : IProp GF) : IProp GF :=
  match o with
  | none => P
  | some l => iprop(ownSnapM l.ptr (DFrac.own (1 : Qp).half) l.snap ∗
      (ownSnapM l.ptr (DFrac.own 1) l.snap -∗ P))

/-- (2026-10-28, the conf-change decision switch) **A loan's decisions** (`SnapLoan.decs`): recorded
(`decLb`), and the loan's committed log folds over them to the snapshot's configuration in the
dynamic mode (its certificate's, `raftSnapCert_decs`): what `Advance` installs (`RNMode.foldCfg`). -/
def loanDec (γ : RaftNames) (l : SnapLoan) : IProp GF :=
  iprop(decLb γ l.decs ∗ ⌜∀ D, γ.dyn = some D →
    D.fold l.decs l.dlv = some (snapTrip l.snap l.snap.Metadata'.ConfState'.lists).cfgM⌝)

instance loanDec_pers (γ : RaftNames) (l : SnapLoan) : Persistent (loanDec (GF := GF) γ l) := by
  unfold loanDec; infer_instance

/-- (2026-10-28, the decision switch) A lower bound of the decisions joins the ghost part, in
either mode (`ownStepGhost_absorb`). -/
theorem ownStepGhost_absorbM (γ : RaftNames) (mode : RNMode) (g : RGh) (c : CfgM) (id : w64)
    (s : NState) (M : DecMap) :
    decLb (GF := GF) γ M ∗ ownStepGhost γ (mode.toG g) c id s ⊢
      ⌜M ⊆ g.decs ∪ M ∨ mode.isDyn = false⌝ ∗
        ownStepGhost γ (mode.toG { g with decs := g.decs ∪ M }) c id s := by
  cases mode with
  | static =>
    have e : ∀ g' : RGh, RNMode.static.toG g' = GMode.static := fun _ => rfl
    rw [e, e]
    iintro ⟨-, H⟩
    isplitr
    · ipureintro; right; rfl
    iexact H
  | dyn dec c0 h0 h1 =>
    iintro ⟨#HM, H⟩
    simp only [RNMode.toG]
    icases (ownStepGhost_dyn γ dec c0 h0 g c id s).1 $$ H with ⟨%Hp, #Hg, Hr, #Hl⟩
    icases decLb_compat γ g.decs M $$ [Hg HM] with %Hc
    · iframe Hg HM
    ihave H := (ownStepGhost_dyn γ dec c0 h0 g c id s).2 $$ [Hr]
    · iframe Hg Hr Hl; ipureintro; exact Hp
    isplitr
    · ipureintro; left; exact DecCompat.sub_right Hc
    iapply ownStepGhost_absorb γ dec c0 h0 g c id s M
    iframe HM H

/-- (2026-11-24, option D of `notes/raft-restart-confpoint.md`) **The ghost configuration index jumps**
to `b` (within the commit index) over entries that keep the configuration (`RInv_cidxJump`): only the
invariant reads it. -/
theorem ownStepGhost_cidxJump (γ : RaftNames) (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (g : RGh)
    (c : CfgM) (id : w64) (s : NState) (b : Nat) (hb1 : g.cidx ≤ b)
    (hb2 : b ≤ uint.nat (rOf s g).p.commit)
    (hk : CfgKeep (effDec dec g.decs) (rOf s g).full g.cidx b g.cfg) :
    ownStepGhost (GF := GF) γ (.dyn dec c0 h0 g) c id s ⊢
      ownStepGhost γ (.dyn dec c0 h0 { g with cidx := b }) c id s := by
  iintro H
  icases (ownStepGhost_dyn γ dec c0 h0 g c id s).1 $$ H with ⟨%Hp, #Hg, Hr, Hl⟩
  iapply (ownStepGhost_dyn γ dec c0 h0 { g with cidx := b } c id s).2
  iunfold ownRaftGhostR at Hr
  icases Hr with ⟨Hr, %HI, #Hfr⟩
  iframe Hg Hl
  isplitr
  · ipureintro; exact Hp
  iunfold ownRaftGhostR
  isplitl [Hr]
  · iExactEq Hr; rfl
  isplitr
  · ipureintro
    exact RInv_cidxJump b HI hb1 hb2 hk
  iExactEq Hfr; rfl

/-- (2026-10-28, the conf-change decision switch) **A1 over the client's decisions**: in the dynamic
mode, the configuration `cfg` is kept over the positions `[lo, hi)` of `D` by the mode's decoder over
some decisions recorded (`CfgKeep`, `decLb`). (Until 2026-11-24 `undecFree`, every conf entry there
rejected, `NoUndecConfIn`: etcd's replayed conf entries after a restart are decided `.apply` and
skipped, `notes/raft-restart-confpoint.md`, option D; until 2026-10-28 no conf entry at all,
`NoConfIn`.) Nothing in the static mode. Persistent. -/
def cfgKeepIn (γ : RaftNames) (md : RNMode) (D : List EntryM) (lo hi : Nat) (cfg : CCState) :
    IProp GF :=
  iprop(∃ M : DecMap, decLb γ M ∗ ⌜∀ dec c0 h0 h1, md = .dyn dec c0 h0 h1 →
    CfgKeep (effDec dec M) D lo hi cfg⌝)

instance cfgKeepIn_pers (γ : RaftNames) (md : RNMode) (D : List EntryM) (lo hi : Nat)
    (cfg : CCState) : Persistent (cfgKeepIn (GF := GF) γ md D lo hi cfg) := by
  unfold cfgKeepIn; infer_instance

/-- Over an empty range. -/
theorem cfgKeepIn_le (γ : RaftNames) (md : RNMode) (D : List EntryM) {lo hi : Nat} (cfg : CCState)
    (h : hi ≤ lo) : ⊢ cfgKeepIn (GF := GF) γ md D lo hi cfg := by
  unfold cfgKeepIn
  iexists ∅
  isplitr; · iapply decLb_empty
  ipureintro; intro _ _ _ _ _; exact CfgKeep.of_le h

/-- (2026-11-27) Over a range with no conf entry (`CfgKeep.of_noConf`). -/
theorem cfgKeepIn_noConf (γ : RaftNames) (md : RNMode) {D : List EntryM} {lo hi : Nat} (cfg : CCState)
    (h : NoConfIn D lo hi) : ⊢ cfgKeepIn (GF := GF) γ md D lo hi cfg := by
  unfold cfgKeepIn
  iexists ∅
  isplitr; · iapply decLb_empty
  ipureintro; intro _ _ _ _ _; exact CfgKeep.of_noConf h

theorem cfgKeepIn_static (γ : RaftNames) {md : RNMode} (h : md.isDyn = false) (D : List EntryM)
    (lo hi : Nat) (cfg : CCState) : ⊢ cfgKeepIn (GF := GF) γ md D lo hi cfg := by
  unfold cfgKeepIn
  iexists ∅
  isplitr; · iapply decLb_empty
  ipureintro; intro _ _ _ _ hm; rw [hm] at h; cases h

theorem cfgKeepIn_prefix (γ : RaftNames) (md : RNMode) {D D' : List EntryM} {lo hi : Nat}
    {cfg : CCState} (hp : D <+: D') (hh : hi ≤ D.length) :
    cfgKeepIn (GF := GF) γ md D lo hi cfg ⊢ cfgKeepIn γ md D' lo hi cfg := by
  unfold cfgKeepIn
  iintro ⟨%M, #HM, %H⟩
  iexists M
  iframe HM
  ipureintro; intro dec c0 h0 h1 hm; exact (H dec c0 h0 h1 hm).prefix hp hh

theorem cfgKeepIn_of_prefix (γ : RaftNames) (md : RNMode) {D D' : List EntryM} {lo hi : Nat}
    {cfg : CCState} (hp : D <+: D') (hh : hi ≤ D.length) :
    cfgKeepIn (GF := GF) γ md D' lo hi cfg ⊢ cfgKeepIn γ md D lo hi cfg := by
  unfold cfgKeepIn
  iintro ⟨%M, #HM, %H⟩
  iexists M
  iframe HM
  ipureintro; intro dec c0 h0 h1 hm; exact (H dec c0 h0 h1 hm).of_prefix hp hh

/-- With more decisions recorded (`M`, which joins the witness). -/
theorem cfgKeepIn_join (γ : RaftNames) (md : RNMode) (D : List EntryM) (lo hi : Nat)
    (cfg : CCState) (M : DecMap) :
    decLb (GF := GF) γ M ∗ cfgKeepIn γ md D lo hi cfg ⊢
      ∃ M' : DecMap, decLb γ M' ∗ ⌜M ⊆ M'⌝ ∗
        ⌜∀ dec c0 h0 h1, md = .dyn dec c0 h0 h1 → CfgKeep (effDec dec M') D lo hi cfg⌝ := by
  unfold cfgKeepIn
  iintro ⟨#HM, %M2, #HM2, %H⟩
  icases decLb_compat γ M M2 $$ [HM HM2] with %Hc
  · iframe HM HM2
  ihave #Hu := decLb_union γ M M2 $$ [HM HM2]
  · iframe HM HM2
  iexists M ∪ M2
  iframe Hu
  ipureintro
  refine ⟨DecCompat.sub_left M M2, fun dec c0 h0 h1 hm => ?_⟩
  exact (H dec c0 h0 h1 hm).mono_dec (effDec_mono dec (DecCompat.sub_right Hc))

theorem cfgKeepIn_trans (γ : RaftNames) (md : RNMode) (D : List EntryM) (a b c : Nat)
    (cfg : CCState) (hab : a ≤ b) (hbc : b ≤ c) :
    cfgKeepIn (GF := GF) γ md D a b cfg ∗ cfgKeepIn γ md D b c cfg ⊢ cfgKeepIn γ md D a c cfg := by
  iintro ⟨H1, H2⟩
  ihave ⟨%M1, #HM1, %H1p⟩ : iprop(∃ M : DecMap, decLb γ M ∗ ⌜∀ dec c0 h0 h1, md = .dyn dec c0 h0 h1 →
      CfgKeep (effDec dec M) D a b cfg⌝) $$ [H1]
  · unfold cfgKeepIn; iexact H1
  icases cfgKeepIn_join γ md D b c cfg M1 $$ [HM1 H2] with ⟨%M', #HM', %Hsub, %H2p⟩
  · iframe HM1 H2
  unfold cfgKeepIn
  iexists M'
  iframe HM'
  ipureintro; intro dec c0 h0 h1 hm
  exact ((H1p dec c0 h0 h1 hm).mono_dec (effDec_mono dec Hsub)).trans (H2p dec c0 h0 h1 hm) hab hbc

/-- `loanDec` of a loan, if any (what the driver holds of a `Ready`'s loan, `nodeDriverBusy`). -/
def loanDecO (γ : RaftNames) : Option SnapLoan → IProp GF
  | none => iprop(True)
  | some l => loanDec γ l

instance loanDecO_pers (γ : RaftNames) (o : Option SnapLoan) : Persistent (loanDecO (GF := GF) γ o) := by
  cases o <;> unfold loanDecO <;> infer_instance

/-- (D22 S-d3a) The committed log up to a lent snapshot (`SnapLoan.dlv`); (2026-10-28, stage U0)
and the snapshot's `ConfState` naming a node (the pending one's, `pendKsn`): what makes its
certificate's facts hold when `Advance` applies it (`raft.Step`'s `SnapAckOk`); (stage U3c) and the
committed log ending at the snapshot's id (`ownRawNodeReady_loanLast`), so that it is the full prefix
the certificate's dynamic clause speaks of (`SnapAckDyn`); (2026-10-28) and its decisions
(`loanDec`). -/
abbrev loanCom (γ : RaftNames) (o : Option SnapLoan) : IProp GF :=
  match o with
  | none => iprop(True)
  | some l => iprop(isCommitted γ l.dlv ∗ loanDec γ l ∗ ⌜(∃ x, l.snap.Metadata'.ConfState'.lists.Has x) ∧
      plogLast base0 l.dlv = snapId l.snap⌝)

instance loanCom_pers (γ : RaftNames) (o : Option SnapLoan) :
    Persistent (loanCom (GF := GF) γ o) := by
  cases o <;> unfold loanCom <;> infer_instance

/-- The largest snapshot index restored by this node since attachment. -/
def maxRestored [GooseExts] : List SnapTrip → Nat
  | [] => 0
  | k :: ks => max (uint.nat k.sid.index') (maxRestored ks)

theorem maxRestored_append [GooseExts] (ks ls : List SnapTrip) :
    maxRestored (ks ++ ls) = max (maxRestored ks) (maxRestored ls) := by
  induction ks with
  | nil => simp [maxRestored]
  | cons k ks ih => simp [maxRestored, ih, Nat.max_assoc]

theorem maxRestored_le [GooseExts] (ks : List SnapTrip) (base : w64)
    (hb : ∀ k ∈ ks, uint.Z k.sid.index' ≤ uint.Z base) :
    maxRestored ks ≤ uint.nat base := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    apply Nat.max_le.mpr
    exact ⟨by have := hb k (.head _); word,
      ih (fun x hx => hb x (.tail k hx))⟩

/-- The observation was issued on the very incoming message which installed
this snapshot. The local Raft term equals the foreign leader's sending term. -/
def timedRestore (γ : RaftNames) (id : w64) (sn : StorNames) (k : SnapTrip) : IProp GF :=
  iprop(∃ (m : Msg) (front : Nat),
    ⌜m.ty = .snap ∧ m.src ≠ id ∧ m.index = k.sid.index' ∧ m.logterm = k.sid.term' ∧
      uint.nat k.sid.index' ≤ front⌝ ∗ isMessage γ m ∗ snapHistoryMark sn (uint.nat m.term) front)

instance (γ : RaftNames) (id : w64) (sn : StorNames) (k : SnapTrip) :
    Persistent (timedRestore (GF := GF) γ id sn k) := by unfold timedRestore; infer_instance

/-- The authority follows the node term and the largest restored index. -/
def restoreClock (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) : IProp GF :=
  iprop(snapHistoryOwn sn.history (uint.nat s.term) (maxRestored s.logst.ksn) ∗
    (∀ k : SnapTrip, ⌜k ∈ s.logst.ksn⌝ -∗ timedRestore γ id sn k))

theorem restoreClock_fresh (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState)
    (hf : s.logst.ksn = []) :
    snapHistoryOwn (GF := GF) sn.history 0 0 ⊢ restoreClock γ id sn s := by
  unfold restoreClock; rw [hf]
  iintro Ha; isplitl [Ha]
  · iapply snapHistory_raise sn.history 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) $$ Ha
  · iintro %k %hk; cases hk

theorem restoreClock_keep (γ : RaftNames) (id : w64) (sn : StorNames) {s s' : NState}
    (ht : uint.Z s.term ≤ uint.Z s'.term) (hk : s'.logst.ksn = s.logst.ksn) :
    restoreClock (GF := GF) γ id sn s ⊢ restoreClock γ id sn s' := by
  unfold restoreClock; rw [hk]
  iintro ⟨Ha, #Hks⟩; iframe Hks
  iapply snapHistory_raise sn.history _ _ _ _ (by word) (Nat.le_refl _) $$ Ha

theorem restoreClock_step (γ : RaftNames) (id : w64) (sn : StorNames) {s s' : NState}
    {sv : SnapshotM} {m : MessageM} (cs : CSLists) (hn : m.From' ≠ id)
    (ht : uint.Z s.term ≤ uint.Z s'.term) (h : SnapLogStep sv m s s') :
    ⊢ restoreClock (GF := GF) γ id sn s -∗ isMessageC γ (absSnap m sv cs) ==∗ restoreClock γ id sn s' := by
  iintro Hl #Hm
  rcases h with h | h
  · imodintro; iapply restoreClock_keep γ id sn ht h.2.2.2.2.2.2.2 $$ Hl
  · obtain ⟨cl, hk, -⟩ := h.2.2.2.2.2.2.2.2.2
    let k := snapTrip sv cl
    have hmx : maxRestored s'.logst.ksn = max (maxRestored s.logst.ksn) (uint.nat k.sid.index') := by
      rw [hk, maxRestored_append]; simp [k, maxRestored]
    unfold restoreClock
    icases Hl with ⟨Ha, #Hks⟩
    imod snapHistory_record sn (uint.nat s.term) (maxRestored s.logst.ksn)
      (uint.nat s'.term) (maxRestored s'.logst.ksn) (by word) (by rw [hmx]; exact Nat.le_max_left _ _) $$ Ha
      with ⟨Ha, #Hmark⟩
    imodintro; iframe Ha
    iintro %x %hx
    rw [hk] at hx
    rcases List.mem_append.1 hx with hx | hx
    · iapply Hks $$ %x %hx
    · cases List.mem_singleton.1 hx
      unfold timedRestore
      iexists absSnap m sv cs, maxRestored s'.logst.ksn
      isplitr
      · ipureintro; exact ⟨rfl, hn, rfl, rfl, by rw [hmx]; exact Nat.le_max_right _ _⟩
      isplitr
      · iapply isMessageC_isMessage $$ Hm
      · rw [show (absSnap m sv cs).term = s'.term from h.1.symm]
        iexact Hmark

/-- The term and snapshot frontier observed at a Ready handout. -/
theorem restoreClock_ready (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) :
    ⊢ restoreClock (GF := GF) γ id sn s ==∗ restoreClock γ id sn s ∗
      snapHistoryMark sn (uint.nat s.term) (maxRestored s.logst.ksn) := by
  unfold restoreClock
  iintro ⟨Ha, #Hks⟩
  imod snapHistory_record sn _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) $$ Ha with ⟨Ha, #Hm⟩
  imodintro; iframe Ha Hks Hm

/-- Information captured when the leader stamps a snapshot message. Later
terms can drain the same outbox without changing the original send term. -/
def restoreAtSend (γ : RaftNames) (id : w64) (sn : StorNames) (k : SnapTrip) (term : w64) : IProp GF :=
  iprop(∃ (m : Msg) (front : Nat),
    ⌜m.ty = .snap ∧ m.src ≠ id ∧ m.index = k.sid.index' ∧ m.logterm = k.sid.term' ∧
      uint.nat k.sid.index' ≤ front ∧ uint.nat m.term ≤ uint.nat term⌝ ∗
    isMessage γ m ∗ snapHistoryMark sn (uint.nat m.term) front)

instance (γ : RaftNames) (id : w64) (sn : StorNames) (k : SnapTrip) (term : w64) :
    Persistent (restoreAtSend (GF := GF) γ id sn k term) := by unfold restoreAtSend; infer_instance

theorem restoreClock_send (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState)
    (k : SnapTrip) (hk : k ∈ s.logst.ksn) :
    restoreClock (GF := GF) γ id sn s ⊢ restoreClock γ id sn s ∗ restoreAtSend γ id sn k s.term := by
  unfold restoreClock restoreAtSend
  iintro ⟨Ha, #Hks⟩
  ihave #H := Hks $$ %k %hk
  iunfold timedRestore at H
  icases H with ⟨%m, %front, %hm, #Hm, #Hmark⟩
  icases snapHistory_mark_bound sn _ _ _ _ $$ Ha Hmark with ⟨Ha, %hb⟩
  iframe Ha Hks
  iexists m, front
  iframe Hm Hmark
  ipureintro
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hb.1⟩

theorem restoreClock_send_all (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) :
    restoreClock (GF := GF) γ id sn s ⊢
      (∀ k : SnapTrip, ⌜k ∈ s.logst.ksn⌝ -∗ restoreAtSend γ id sn k s.term) := by
  iintro Hl %k %hk
  icases restoreClock_send γ id sn s k hk $$ Hl with ⟨-, #Hs⟩
  iexact Hs

/-- A snapshot can wait in the outbox across elections. Its index is already
committed, and a restore at that index predates the term stamped on the message. -/
def queuedRestoreTerms (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) : IProp GF :=
  iprop(∀ m : Msg, ⌜m ∈ s.outbox⌝ -∗ ⌜m.ty = .snap⌝ -∗
    ⌜uint.Z m.index ≤ uint.Z s.logst.committed⌝ ∗
    (∀ k : SnapTrip, ⌜k ∈ s.logst.ksn ∧ k.sid.index' = m.index⌝ -∗
      restoreAtSend γ id sn k m.term))

instance (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) :
    Persistent (queuedRestoreTerms (GF := GF) γ id sn s) := by unfold queuedRestoreTerms; infer_instance

/-- Installed indices and the witnesses that can accompany a snapshot Ready. -/
def localInstallations (sn : StorNames) (s : NState) : IProp GF :=
  iprop(installHistoryOwn sn.installs (uint.nat s.logst.committed)
      (s.logst.ksn.map (fun k => uint.nat k.sid.index')) ∗
    (∀ k : SnapTrip, ⌜k ∈ s.logst.ksn⌝ -∗ installSeen sn.installs (uint.nat k.sid.index')))

def restoreLedger (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) : IProp GF :=
  iprop(restoreClock γ id sn s ∗ queuedRestoreTerms γ id sn s ∗ localInstallations sn s)

theorem restoreAtSend_mono (γ : RaftNames) (id : w64) (sn : StorNames) (k : SnapTrip)
    {t t' : w64} (ht : uint.Z t ≤ uint.Z t') :
    restoreAtSend (GF := GF) γ id sn k t ⊢ restoreAtSend γ id sn k t' := by
  unfold restoreAtSend
  iintro ⟨%m, %front, %hm, #Hm, #Hmark⟩
  iexists m, front; iframe Hm Hmark
  ipureintro
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := hm
  exact ⟨ha, hb, hc, hd, he, by word⟩

theorem restoreLedger_outbox (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) :
    restoreLedger (GF := GF) γ id sn s ⊢ queuedRestoreTerms γ id sn s := by
  unfold restoreLedger; iintro ⟨-, #Hq, -⟩; iexact Hq

theorem restoreLedger_fresh (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState)
    (hf : s.logst.ksn = []) (ho : s.outbox = []) :
    iprop(snapHistoryOwn (GF := GF) sn.history 0 0 ∗ installHistoryOwn sn.installs 0 []) ⊢ restoreLedger γ id sn s := by
  unfold restoreLedger
  iintro ⟨Ha, Hi⟩; isplitl [Ha]
  · iapply restoreClock_fresh γ id sn s hf $$ Ha
  · isplitr
    · unfold queuedRestoreTerms; iintro %m %hm; rw [ho] at hm; cases hm
    · unfold localInstallations; rw [hf]; simp only [List.map_nil]
      isplitl [Hi]
      · iapply installHistory_raise sn.installs [] (Nat.zero_le _) $$ Hi
      · iintro %k %hk; cases hk

theorem restoreLedger_keep (γ : RaftNames) (id : w64) (sn : StorNames) {s s' : NState}
    (ht : uint.Z s.term ≤ uint.Z s'.term) (hk : s'.logst.ksn = s.logst.ksn)
    (hc : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (hq : SnapQueueStep (toPState s) (toPState s')) :
    restoreLedger (GF := GF) γ id sn s ⊢ restoreLedger γ id sn s' := by
  unfold restoreLedger
  iintro ⟨Ha, #Hq, Hi⟩
  ihave #Hknown := restoreClock_send_all γ id sn s $$ Ha
  isplitl [Ha]
  · iapply restoreClock_keep γ id sn ht hk $$ Ha
  · isplitl []
    rotate_left
    · iunfold localInstallations at Hi; icases Hi with ⟨Hi, #Hseen⟩
      unfold localInstallations; rw [hk]; iframe Hseen
      iapply installHistory_raise sn.installs _ (by word) $$ Hi
    unfold queuedRestoreTerms
    iintro %m %hm %hs
    rcases hq m hm hs with ho | ⟨htm, hi⟩
    · icases Hq $$ %m %ho %hs with ⟨%hi, #Hmem⟩
      isplitr
      · ipureintro; exact Int.le_trans hi hc
      · rw [hk]; iexact Hmem
    · isplitr
      · ipureintro; exact hi
      · iintro %k %hp
        iapply restoreAtSend_mono γ id sn k (t := s.term) htm
        iapply Hknown $$ %k %(hk ▸ hp.1)

theorem restoreLedger_step (γ : RaftNames) (id : w64) (sn : StorNames) {s s' : NState}
    {sv : SnapshotM} {m : MessageM} (cs : CSLists) (hn : m.From' ≠ id)
    (ht : uint.Z s.term ≤ uint.Z s'.term) (h : SnapLogStep sv m s s')
    (hc : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    (hq : SnapQueueStep (toPState s) (toPState s')) :
    ⊢ restoreLedger (GF := GF) γ id sn s -∗ isMessageC γ (absSnap m sv cs) ==∗ restoreLedger γ id sn s' := by
  iintro Hl #Hm
  rcases h with h | h
  · imodintro; iapply restoreLedger_keep γ id sn ht h.2.2.2.2.2.2.2 hc hq $$ Hl
  · obtain ⟨cl, hk, hout, hcommit⟩ := h.2.2.2.2.2.2.2.2.2
    iunfold restoreLedger at Hl
    icases Hl with ⟨Ha, #Hq, Hi⟩
    imod restoreClock_step γ id sn cs hn ht (.inr h) $$ Ha Hm with Ha
    iunfold localInstallations at Hi; icases Hi with ⟨Hi, #Hold⟩
    have hgt : uint.nat s.logst.committed < uint.nat sv.Metadata'.Index' := by
      have := h.2.2.2.2.1; word
    imod installHistory_restore sn.installs _ hgt (Nat.le_refl _) $$ Hi with ⟨Hi, #Hnew⟩
    imodintro; unfold restoreLedger; iframe Ha
    isplitr
    rotate_left
    · unfold localInstallations; rw [hk, hcommit, List.map_append]
      isplitl [Hi]
      · iExactEq Hi; rfl
      · iintro %k %hm
        rcases List.mem_append.1 hm with hm | hm
        · iapply Hold $$ %k %hm
        · cases List.mem_singleton.1 hm; iExactEq Hnew; rfl
    unfold queuedRestoreTerms
    iintro %q %hm %hs
    icases Hq $$ %q %(hout q hm hs) %hs with ⟨%hi, #Hknown⟩
    isplitr
    · ipureintro; exact Int.le_trans hi hc
    · iintro %k %hp
      obtain ⟨hmem, hix⟩ := hp
      rw [hk] at hmem
      rcases List.mem_append.1 hmem with ho | hnew
      · iapply Hknown $$ %k %(And.intro ho hix)
      · cases List.mem_singleton.1 hnew
        change sv.Metadata'.Index' = q.index at hix
        have hgt := h.2.2.2.2.1
        rw [hix] at hgt
        exact False.elim (Int.not_lt_of_ge hi hgt)

theorem restoreLedger_ready (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) :
    ⊢ restoreLedger (GF := GF) γ id sn s ==∗ restoreLedger γ id sn s ∗
      snapHistoryMark sn (uint.nat s.term) (maxRestored s.logst.ksn) ∗
      installView sn.installs (uint.nat s.logst.committed) (s.logst.ksn.map (fun k => uint.nat k.sid.index')) ∗
      (∀ k : SnapTrip, ⌜k ∈ s.logst.ksn⌝ -∗ installSeen sn.installs (uint.nat k.sid.index')) := by
  unfold restoreLedger
  iintro ⟨Ha, #Hq, Hi⟩
  imod restoreClock_ready γ id sn s $$ Ha with ⟨Ha, #Hmark⟩
  iunfold localInstallations at Hi; icases Hi with ⟨Hi, #Hseen⟩
  imod installHistory_ready sn.installs _ _ $$ Hi with ⟨Hi, #Hview⟩
  imodintro; unfold localInstallations; iframe Ha Hq Hi Hmark Hseen Hview

theorem restoreLedger_send_all (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) :
    restoreLedger (GF := GF) γ id sn s ⊢
      (∀ k : SnapTrip, ⌜k ∈ s.logst.ksn⌝ -∗ restoreAtSend γ id sn k s.term) := by
  unfold restoreLedger
  iintro ⟨Ha, -⟩; iapply restoreClock_send_all γ id sn s $$ Ha

/-- For an outgoing snapshot restored from another node, its restore preceded
the sender's election. A Ready already observed in the send term therefore
bounds the snapshot's index. -/
theorem restoredSend_index_le (γ : RaftNames) (id term : w64) (sn : StorNames)
    (k : SnapTrip) (index : Nat) :
    ⊢ restoreAtSend (GF := GF) γ id sn k term -∗ isLeader γ id term -∗
      snapHistoryMark sn (uint.nat term) index -∗ ⌜uint.nat k.sid.index' ≤ index⌝ := by
  unfold restoreAtSend
  iintro ⟨%m, %front, %h, #Hmsg, #Hmark⟩ #Hlocal #Hready
  obtain ⟨hty, hsrc, -, -, hindex, hterm⟩ := h
  ihave #Hsrc := isMessage_snapshotLeader γ m hty $$ Hmsg
  by_cases heq : m.term = term
  · rw [heq] at *
    ihave %hid := isLeader_unique γ m.src id term $$ Hsrc Hlocal
    exact False.elim (hsrc hid)
  have hlt : uint.nat m.term < uint.nat term := by word
  ihave %hi := snapHistory_index_le sn _ _ _ _ hlt $$ Hmark Hready
  ipureintro; exact Nat.le_trans hindex hi

/-- The pending snapshot came from a different member's certified snapshot
message, at this snapshot's index and log term. `RawNode.Step` installs this
evidence only on the successful restore arm of `SnapLogStep`. -/
def restoredSnapSource (γ : RaftNames) (id : w64) (p : entryID) : IProp GF :=
  iprop(∃ m : Msg, ⌜m.ty = .snap ∧ m.src ≠ id ∧ m.index = p.index' ∧ m.logterm = p.term'⌝ ∗
    isMessage γ m)

instance (γ : RaftNames) (id : w64) (p : entryID) : Persistent (restoredSnapSource (GF := GF) γ id p) := by
  unfold restoredSnapSource; infer_instance

theorem restoredSnapSource_of_message (γ : RaftNames) (id : w64) (m : MessageM) (sv : SnapshotM)
    (cs : CSLists) (h : m.From' ≠ id) :
    isMessageC (GF := GF) γ (absSnap m sv cs) ⊢ restoredSnapSource γ id (snapId sv) := by
  iintro #Hm
  unfold restoredSnapSource
  iexists absSnap m sv cs
  isplitr
  · ipureintro; exact ⟨rfl, h, rfl, rfl⟩
  iapply isMessageC_isMessage $$ Hm

/-- Each snapshot in the local log's restore history has an incoming protocol
message. Draining the Ready or replacing the pending snapshot preserves it. -/
def restoredSnapHistory (γ : RaftNames) (id : w64) (ks : List SnapTrip) : IProp GF :=
  iprop(∀ (k : SnapTrip), ⌜k ∈ ks⌝ -∗ restoredSnapSource γ id k.sid)

instance (γ : RaftNames) (id : w64) (ks : List SnapTrip) :
    Persistent (restoredSnapHistory (GF := GF) γ id ks) := by unfold restoredSnapHistory; infer_instance

/-- Every restored snapshot in the messages of this Ready belongs to the
sending node's successful restore history. -/
def readyMsgOrigins (γ : RaftNames) (id : w64) (st : StorNames) (ms : List QMsg) : IProp GF :=
  iprop(∃ ks : List SnapTrip, restoredSnapHistory γ id ks ∗ qSrcs st ms (· ∈ ks))

instance (γ : RaftNames) (id : w64) (st : StorNames) (ms : List QMsg) :
    Persistent (readyMsgOrigins (GF := GF) γ id st ms) := by unfold readyMsgOrigins; infer_instance

/-- The exact restore history at a Ready handout, witnessed at the node's
current term and shared by all messages in this batch. (2026-11-24, the lifetime law) And every
`MsgSnap` of the batch past the attachment's term floor (`StorNames.t0`, `LifeOk`): one sent in this
attachment, by a leader of a term past the stored term it started from. -/
def handoutOrigins (γ : RaftNames) (id : w64) (sn : StorNames) (term : w64)
    (ms : List QMsg) (bound : Nat) (installed : Option w64 := none) : IProp GF :=
  iprop(∃ ks : List SnapTrip, ⌜maxRestored ks ≤ bound⌝ ∗ snapHistoryMark sn (uint.nat term) (maxRestored ks) ∗
    (∀ k : SnapTrip, ⌜k ∈ ks⌝ -∗ restoreAtSend γ id sn k term) ∗
    (∀ q : QMsg, ⌜q ∈ ms⌝ -∗ ∀ sv : SnapshotM, ⌜q.st.msg.Type' = MsgSnap ∧ q.st.snap = some sv⌝ -∗
      ∀ k : SnapTrip, ⌜k ∈ ks ∧ k.sid.index' = sv.Metadata'.Index'⌝ -∗ restoreAtSend γ id sn k q.st.msg.Term') ∗
    qSrcs sn ms (· ∈ ks) ∗
    (∀ i : w64, ⌜installed = some i⌝ -∗ installSeen sn.installs (uint.nat i)) ∗
    □ (∀ q : QMsg, ⌜q ∈ ms⌝ -∗ ∀ sv : SnapshotM,
      ⌜q.st.msg.Type' = MsgSnap ∧ q.st.snap = some sv⌝ -∗ installSeen sn.installs (uint.nat sv.Metadata'.Index') -∗
      ∃ k : SnapTrip, ⌜k ∈ ks ∧ k.sid.index' = sv.Metadata'.Index'⌝) ∗
    ⌜∀ q : QMsg, q ∈ ms → q.st.msg.Type' = MsgSnap → uint.Z sn.t0 < uint.Z q.st.msg.Term'⌝)

instance (γ : RaftNames) (id term : w64) (sn : StorNames) (ms : List QMsg) (bound : Nat) (installed : Option w64) :
    Persistent (handoutOrigins (GF := GF) γ id sn term ms bound installed) := by
  unfold handoutOrigins; infer_instance

theorem restoredSnapHistory_keep (γ : RaftNames) (id : w64) {ls ls' : LogState}
    (h : logStoreRec ls' = logStoreRec ls) :
    restoredSnapHistory (GF := GF) γ id ls.ksn ⊢ restoredSnapHistory γ id ls'.ksn := by
  rw [logStoreRec_ksn h]

theorem restoredSnapHistory_nil (γ : RaftNames) (id : w64) :
    ⊢ restoredSnapHistory (GF := GF) γ id [] := by
  unfold restoredSnapHistory
  iintro %k %hk
  cases hk

theorem restoredSnapHistory_step (γ : RaftNames) (id : w64) {s s' : NState}
    {sv : SnapshotM} {m : MessageM} (h : SnapLogStep sv m s s') :
    ⊢ restoredSnapHistory (GF := GF) γ id s.logst.ksn -∗ restoredSnapSource γ id (snapId sv) -∗
      restoredSnapHistory γ id s'.logst.ksn := by
  iintro #Hhist #Hrecv
  rcases h with h | h
  · rw [h.2.2.2.2.2.2.2]; iexact Hhist
  · obtain ⟨cl, hk, -⟩ := h.2.2.2.2.2.2.2.2.2
    unfold restoredSnapHistory
    iintro %k %hmem
    rw [hk] at hmem
    rcases List.mem_append.1 hmem with h | h
    · iapply Hhist $$ %k %h
    · cases List.mem_singleton.1 h
      simp only [snapTrip]
      iexact Hrecv

/-- (2026-10-26, D22 J2, R-loc) **The pending snapshot is local to the node**: the receiver-local
fact (`snapLocal`, `RaftNames.reSnapLoc`) of the pending snapshot's index, if one is pending.
`RawNode.Step` of a `MsgSnap` sets it from the message's (`netP`); every other step keeps or clears
the pending snapshot; a `Ready` that hands the snapshot out reads it (`ownRawNode_loanLoc`).
(2026-11-01, J8b) With the index past the bootstrap log: `restore` takes only an index above the
commit index (`SnapLogStep`), which is at least the bootstrap log's length (`ownLogGhost`'s
`%Hboot`); what a `Ready`'s snapshot carries out (`readySnap`). -/
def snapLocOk (γ : RaftNames) (id : w64) (o : Option entryID) : IProp GF :=
  match o with
  | none => iprop(True)
  | some p => iprop((snapLocal γ id p.index' ∗ ⌜(γ.reBoot.length : Int) < uint.Z p.index'⌝) ∗ restoredSnapSource γ id p)

instance snapLocOk_pers (γ : RaftNames) (id : w64) (o : Option entryID) :
    Persistent (snapLocOk (GF := GF) γ id o) := by
  cases o <;> unfold snapLocOk <;> infer_instance

/-- No snapshot pending: nothing to know. -/
theorem snapLocOk_none (γ : RaftNames) (id : w64) : ⊢ snapLocOk (GF := GF) γ id none := by
  unfold snapLocOk; iintro; itrivial

/-- The fact at a pending snapshot of index `i`. -/
theorem snapLocOk_some (γ : RaftNames) (id : w64) (p : entryID) :
    snapLocOk (GF := GF) γ id (some p) ⊣⊢
      (snapLocal γ id p.index' ∗ ⌜(γ.reBoot.length : Int) < uint.Z p.index'⌝) ∗ restoredSnapSource γ id p := by
  unfold snapLocOk; exact .rfl

/-- A step that keeps the pending snapshot or clears it keeps the fact. -/
theorem snapLocOk_keep (γ : RaftNames) (id : w64) {o o' : Option entryID}
    (h : o' = o ∨ o' = none) : snapLocOk (GF := GF) γ id o ⊢ snapLocOk γ id o' := by
  rcases h with h | h
  · rw [h]
  · rw [h]; iintro -; iapply snapLocOk_none

/-- No snapshot pending unless one was stepped or lent (`ownRawNode`'s `Hsnap`): nothing to know. -/
theorem snapLocOk_of_snap (γ : RaftNames) (id : w64) {o : Option entryID} {P : Prop}
    (hs : P → o = none) (hp : P) : ⊢ snapLocOk (GF := GF) γ id o := by
  rw [hs hp]; iapply snapLocOk_none

/-- (2026-11-01, durability stage I fix G2; stage I-3 worklist, "Open design points"; strengthened
2026-11-01, durability stage II (i), as `stageI-6-attach.md` proposed) **The node's recorded durable
state is what its storage holds**: unless a snapshot is pending that is not the one lent out, the
durable state the client entered last (`rs.dur`, as the driver recorded it) is the full log as the
storage holds it once the entries handed out are appended (`LogState.stored`, after the log's
boundary) -- for every recorded full prefix `fp` below the boundary -- and its base is at most the
boundary. Every step keeps it (it reads only `prev`, the pending snapshot and `stored`, which only a
`Ready`, an acknowledgement and a restore move; a restore makes it vacuous); a `Ready` re-establishes
it from the log (`durFull_cut`: what raft handed out is a prefix of `stored`, `PersistCut`). So the
next `Ready`'s batch, cut from `rs.dur` (`readyCut`'s `S' = readyDurable rs.dur ...`), enters the
full log (`ownRaftGhost_cut`'s `DurFull` premise). (Until this strengthening the tie stated the
batch's state directly, `DurFull (rs.dur.next … (nextUnstable s.logst)) (fp ++ sents ++ uents)`,
which no step could keep: nothing in the step specs relates the log after a step to the one before
below `offsetInProgress`.) Persistent; stated against the recorded prefix (`logRecs`), not
`ownRawNode`'s ghost `fp`, which the static mode leaves unconstrained. -/
def durTieS (γ : RaftNames) (rs : RNState) (s : NState) : IProp GF :=
  iprop(□ (⌜s.logst.snap = none ∨
        ∃ l, rs.slent = some l ∧ s.logst.snap = some (snapId l.snap)⌝ -∗
    ∀ fp, ⌜FullOk s.logst.prev fp⌝ -∗ logRecs γ base0 fp -∗
    ⌜DurFull rs.dur (fp ++ s.logst.stored) ∧
      uint.Z rs.dur.base.index' ≤ uint.Z s.logst.prev.index'⌝))

instance durTieS_pers (γ : RaftNames) (rs : RNState) (s : NState) :
    Persistent (durTieS (GF := GF) γ rs s) := by
  unfold durTieS; infer_instance

/-- (2026-12-01, #66 T3b) `durTieS`'s condition: no snapshot pending, or the lent one. -/
def SnapCondD (rs : RNState) (s : NState) : Prop :=
  s.logst.snap = none ∨ ∃ l, rs.slent = some l ∧ s.logst.snap = some (snapId l.snap)

/-- (2026-12-01, #66 T3, helper s) **The in-progress region's bound**: every entry of the log above
its boundary, at or above `offsetInProgress`, is held to the bound `T` by F3 (`dropTB`). -/
def ipTB (γ : RaftNames) (id : w64) (s : NState) (T : w64) : IProp GF :=
  iprop(□ ∀ j t, ⌜uint.Z s.logst.inprogress ≤ uint.Z j ∧ uint.Z s.logst.prev.index' < uint.Z j ∧
    plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) j = some t⌝ -∗ dropTB γ id T t)

instance ipTB_pers (γ : RaftNames) (id : w64) (s : NState) (T : w64) :
    Persistent (ipTB (GF := GF) γ id s T) := by
  unfold ipTB; infer_instance

/-- (2026-12-01, #66 T3b; #66 T3, helper s: the bounds by F3) **The `RawNode`'s drop witness** against
the recorded durable state `D = rs.dur` (the one the next `Ready`'s batch is cut from): (1) a pending
snapshot not lent out (the next batch's snapshot) is above `D`'s base, and has, of leaders up to a
bound `T` at most the node's term, its restore's commit certificate and a drop witness at its index,
`T` held to the snapshot's term by the restoring message's F3 (`dropTB`); (2) under `durTieS`'s
condition, `D`'s log above the log's boundary is what the storage holds (`durTieS`'s `DurFull`, read
off every full prefix), and (3) if the in-progress boundary (the next batch's first entry) is within
`D`'s log, a drop witness there, of leaders up to a bound `T` at most the node's term, every entry at
or above the boundary held to `T` by F3 (`ipTB`). The packet's "T3b, where the drop witness lives":
(3) is minted by a truncation below the boundary (the new entry, which the truncating `MsgApp`'s
leader's log has, differs from the log's there, which is `D`'s; `T` the message's term, whose F3
bounds the entries it writes), (1) by a restore (the snapshot itself, or the boundary's witness when
`D` holds the snapshot); a step that does not move the boundary back keeps both (the entries it
writes are a leader's own, of its term, or an append request's, of a term at least the node's, with
its F3: `StepLog`), and a `Ready` makes them vacuous (its batch ends `D`'s log, a snapshot lent).
What the bound buys (the packet's "T3, F3 bounds the drop witness by `D.term`"): when `D` holds the
batch's first entry, `D`'s term is at least it, so at least `T` (`dropHeldW_resolve`). -/
def rawDrop (γ : RaftNames) (id : w64) (rs : RNState) (s : NState) : IProp GF :=
  iprop(□ ((∀ x, ⌜s.logst.snap = some x ∧ ∀ l, rs.slent = some l → x ≠ snapId l.snap⌝ -∗
        ⌜uint.Z rs.dur.base.index' < uint.Z x.index'⌝ ∗
        ∃ T, ⌜uint.Z T ≤ uint.Z s.term⌝ ∗ dropSnapCertId γ x T ∗ dropW γ rs.dur x.index' T ∗
          dropTB γ id T x.term') ∗
      ⌜SnapCondD rs s → uint.Z rs.dur.base.index' ≤ uint.Z s.logst.prev.index' ∧
        ∀ j : w64, uint.Z s.logst.prev.index' < uint.Z j →
          plogTermAt rs.dur.base rs.dur.ents j = plogTermAt s.logst.prev s.logst.stored j⌝ ∗
      (⌜SnapCondD rs s ∧ uint.nat s.logst.inprogress ≤ rs.dur.last⌝ -∗
        ∃ T, ⌜uint.Z T ≤ uint.Z s.term⌝ ∗ dropW γ rs.dur s.logst.inprogress T ∗ ipTB γ id s T)))

instance rawDrop_pers (γ : RaftNames) (id : w64) (rs : RNState) (s : NState) :
    Persistent (rawDrop (GF := GF) γ id rs s) := by
  unfold rawDrop; infer_instance

/-- See `durTieS` (the tie) and `rawDrop` (2026-12-01, #66 T3b: the drop witness, carried with the
tie, which every step already re-establishes; #66 T3, helper s: of node `id`, whose acknowledgements
F3 may name). -/
def durTie (γ : RaftNames) (id : w64) (rs : RNState) (s : NState) : IProp GF :=
  iprop(durTieS γ rs s ∗ rawDrop γ id rs s)

instance durTie_pers (γ : RaftNames) (id : w64) (rs : RNState) (s : NState) :
    Persistent (durTie (GF := GF) γ id rs s) := by
  unfold durTie; infer_instance

theorem durTie_tie (γ : RaftNames) {id : w64} (rs : RNState) (s : NState) :
    durTie (GF := GF) γ id rs s ⊢ durTieS γ rs s := by
  unfold durTie; iintro ⟨H, -⟩; iexact H

/-- A full log's state agrees, above a boundary at or above its base, with what follows a full
prefix of the boundary. -/
theorem durFull_agree (D : RaftState) (fp st : List EntryM) (b : entryID)
    (HD : DurFull D (fp ++ st)) (Hfp : FullOk b fp)
    (Hb : uint.Z D.base.index' ≤ uint.Z b.index') (j : w64) (Hj : uint.Z b.index' ≤ uint.Z j) :
    plogTermAt D.base D.ents j = plogTermAt b st j := by
  obtain ⟨He, Hfo⟩ := HD
  rw [He, ← full_term_at D.base _ _ j Hfo (by omega), List.take_append_drop,
    full_term_at b fp st j Hfp Hj]

/-- `durTieS` gives `rawDrop`'s agreement clause, from any full prefix of the boundary. -/
theorem durTieS_agree (γ : RaftNames) (rs : RNState) (s : NState) (fp : List EntryM)
    (Hfp : FullOk s.logst.prev fp) :
    ⊢ durTieS (GF := GF) γ rs s -∗ logRecs γ base0 fp -∗
      ⌜SnapCondD rs s → uint.Z rs.dur.base.index' ≤ uint.Z s.logst.prev.index' ∧
        ∀ j : w64, uint.Z s.logst.prev.index' < uint.Z j →
          plogTermAt rs.dur.base rs.dur.ents j = plogTermAt s.logst.prev s.logst.stored j⌝ := by
  iintro #H #Hr
  unfold durTieS
  iintro %Hc
  ihave %HD := H $$ %Hc %fp %Hfp Hr
  ipureintro
  exact ⟨HD.2, fun j hj => durFull_agree _ _ _ _ HD.1 Hfp HD.2 j (by omega)⟩

/-- A durable state's last index is its full log's length. -/
theorem DurFull.last {S : RaftState} {F : List EntryM} (H : DurFull S F) : S.last = F.length := by
  obtain ⟨He, Hf⟩ := H
  have hl := Hf.1
  have hb := uint_nat_eq S.base.index'
  have hle : uint.nat S.base.index' ≤ F.length := by
    have := List.length_take_le (uint.nat S.base.index') F
    rw [List.length_take] at hl
    omega
  unfold RaftState.last
  rw [He, List.length_drop]; omega

/-- (2026-12-01, #66 T3b) **`durTie` from the tie, at a state with nothing to drop**: no pending
snapshot that is not lent, and (under the tie's condition) the in-progress boundary past what the
storage holds (all of it handed out: a `Ready`'s, a fresh node's, a restarted node's), given a full
prefix of the log's boundary with its records. -/
theorem durTie_intro (γ : RaftNames) {id : w64} (rs : RNState) (s : NState) (fp : List EntryM)
    (Hfp : FullOk s.logst.prev fp)
    (Hsn : ∀ x, s.logst.snap = some x → ∃ l, rs.slent = some l ∧ x = snapId l.snap)
    (Hip : SnapCondD rs s →
      uint.Z s.logst.prev.index' + (s.logst.stored.length : Int) < uint.Z s.logst.inprogress) :
    ⊢ durTieS (GF := GF) γ rs s -∗ logRecs γ base0 fp -∗ durTie γ id rs s := by
  iintro #H #Hr
  ihave %Hag := durTieS_agree γ rs s fp Hfp $$ H Hr
  ihave %HD : ⌜SnapCondD rs s → DurFull rs.dur (fp ++ s.logst.stored)⌝ $$ []
  · ihave #H' := H
    iunfold durTieS at H'
    iintro %hc
    ihave %HD := H' $$ %hc %fp %Hfp Hr
    ipureintro; exact HD.1
  unfold durTie rawDrop
  iframe H
  iintro !>
  isplitr
  · iintro %x %Hx
    iexfalso; ipureintro
    obtain ⟨l, hl, he⟩ := Hsn x Hx.1
    exact Hx.2 l hl he
  isplitr
  · ipureintro; exact Hag
  iintro %Hc
  iexfalso; ipureintro
  obtain ⟨Hc1, Hc2⟩ := Hc
  have hl := DurFull.last (HD Hc1)
  have hf : (fp.length : Int) = uint.Z s.logst.prev.index' := Hfp.1
  have := Hip Hc1
  have := uint_nat_eq s.logst.inprogress
  simp only [List.length_append] at hl
  omega

/-- (2026-12-01, #66 T3, helper s) `ipTB` across a step that keeps the log's boundary, moves neither
the term nor `offsetInProgress` back, and grows the log only by entries of the node's term
(`LogG`). -/
theorem ipTB_keep (γ : RaftNames) (id : w64) {s s' : NState} (T : w64)
    (hp : s'.logst.prev = s.logst.prev) (hT : uint.Z T ≤ uint.Z s.term) (hlog : LogG s s')
    (hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress) :
    ipTB (GF := GF) γ id s T ⊢ ipTB γ id s' T := by
  unfold ipTB
  iintro #H
  iintro !> %j %t %Hj
  obtain ⟨Hj1, Hj2, Hj3⟩ := Hj
  rcases hlog j t Hj2 Hj3 with ⟨Hb, Ho⟩ | Hle
  · iapply H; ipureintro; exact ⟨by omega, Hb, Ho⟩
  · unfold dropTB; ileft; ipureintro; omega

/-- `rawDrop` across a step that keeps the recorded durable state, the loan, the pending snapshot,
the boundary and what the storage holds, moves neither the term nor the in-progress boundary back,
and (2026-12-01, #66 T3, helper s) grows the log only by entries of the node's term (`LogG`). -/
theorem rawDrop_keep (γ : RaftNames) (id : w64) {rs rs' : RNState} {s s' : NState}
    (hd : rs'.dur = rs.dur) (hl : rs'.slent = rs.slent) (hsn : s'.logst.snap = s.logst.snap)
    (hp : s'.logst.prev = s.logst.prev) (hst : s'.logst.stored = s.logst.stored)
    (hterm : uint.Z s.term ≤ uint.Z s'.term)
    (hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress) (hlog : LogG s s') :
    rawDrop (GF := GF) γ id rs s ⊢ rawDrop γ id rs' s' := by
  have hc : SnapCondD rs' s' ↔ SnapCondD rs s := by unfold SnapCondD; rw [hsn, hl]
  unfold rawDrop
  iintro #⟨#H1, %H2, #H3⟩
  rw [hd]
  imodintro
  isplitr
  · iintro %x %Hx
    rw [hsn, hl] at Hx
    icases H1 $$ %x %Hx with ⟨%Hb, %T, %HT, #Hc, #Hw, #Htb⟩
    isplitr; · ipureintro; exact Hb
    iexists T
    iframe Hc Hw Htb
    ipureintro; omega
  isplitr
  · ipureintro; intro h; rw [hp, hst]; exact H2 (hc.1 h)
  iintro %Hc
  obtain ⟨Hc1, Hc2⟩ := Hc
  have Hc1' : SnapCondD rs s := hc.1 Hc1
  have Hle : uint.nat s.logst.inprogress ≤ rs.dur.last := by
    have := uint_nat_eq s.logst.inprogress; have := uint_nat_eq s'.logst.inprogress; omega
  icases H3 $$ %(And.intro Hc1' Hle) with ⟨%T, %HT, #Hw, #Htb⟩
  iexists T
  isplitr; · ipureintro; omega
  isplitr; · iapply dropW_mono γ rs.dur _ _ _ _ hip (Int.le_refl _) $$ Hw
  iapply ipTB_keep γ id T hp HT hlog hip $$ Htb

/-- `durTie` reads only the recorded durable state, the loan, the pending snapshot, the log's
boundary and what the storage holds; (2026-12-01, #66 T3b) with `rawDrop`, of a step that moves
neither the term nor the in-progress boundary back, and (#66 T3, helper s) grows the log only by
entries of the node's term (`LogG`). -/
theorem durTie_congr (γ : RaftNames) {id : w64} {rs rs' : RNState} {s s' : NState}
    (hd : rs'.dur = rs.dur) (hl : rs'.slent = rs.slent) (hsn : s'.logst.snap = s.logst.snap)
    (hp : s'.logst.prev = s.logst.prev) (hst : s'.logst.stored = s.logst.stored)
    (hterm : uint.Z s.term ≤ uint.Z s'.term := by first | exact Int.le_refl _ | omega)
    (hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress := by
      first | exact Int.le_refl _ | omega)
    (hlog : LogG s s' := by first | exact LogG.refl _ | exact LogG.of_logst (by assumption)) :
    durTie (GF := GF) γ id rs s ⊢ durTie γ id rs' s' := by
  unfold durTie
  iintro ⟨#H1, #H2⟩
  isplitl
  · unfold durTieS; rw [hd, hl, hsn, hp, hst]; iexact H1
  · iapply rawDrop_keep γ id hd hl hsn hp hst hterm hip hlog $$ H2

/-- (2026-12-01, #66 T3, helper s) **F3 of an append request to node `id`, as the drop witness reads
it**: all of its entries of its term, or `id`'s acknowledgement of its term. -/
def appF3 (γ : RaftNames) (id : w64) (m : MessageM) (ents : List EntryM) : IProp GF :=
  iprop(⌜∀ e ∈ ents, e.Term' = m.Term'⌝ ∨ ∃ i, ackFrag γ id m.Term' i)

instance appF3_pers (γ : RaftNames) (id : w64) (m : MessageM) (ents : List EntryM) :
    Persistent (appF3 (GF := GF) γ id m ents) := by
  unfold appF3; infer_instance

/-- An entry of the message, against a bound at most its term. -/
theorem appF3_tb (γ : RaftNames) (id : w64) (m : MessageM) (ents : List EntryM) (T t : w64)
    (HT : uint.Z T ≤ uint.Z m.Term') (He : ∃ e ∈ ents, e.Term' = t) :
    ⊢ appF3 (GF := GF) γ id m ents -∗ dropTB γ id T t := by
  iintro #H
  iapply dropTB_of_f3 γ id T m.Term' t HT
  unfold appF3
  icases H with (%Hall | ⟨%i, #Ha⟩)
  · ileft; ipureintro
    obtain ⟨e, he, het⟩ := He
    rw [← het, Hall e he]; exact Int.le_refl _
  · iright; iexists i; iexact Ha

/-- (2026-12-01, #66 T3b; #66 T3, helper s: the bound by F3) **`rawDrop` across a `MsgApp`'s step**: as
`rawDrop_keep`, but for the in-progress boundary, which a truncation moves back (`AppTrunc`) to an
entry of the message's batch, which its leader's log has, and the log, which agreed there with what
the storage holds (`Hpr`), so with `D`, did not have: a drop witness at the new boundary, of the
message's leader, every entry from there the message's, bounded by its term through its F3
(`appF3`); without a truncation the old witness, the entries the message wrote bounded the same
way. -/
theorem durTie_app (γ : RaftNames) {id : w64} {rs rs' : RNState} {s s' : NState} {m : MessageM}
    {ents : List EntryM}
    (hd : rs'.dur = rs.dur) (hl : rs'.slent = rs.slent) (hsn : s'.logst.snap = s.logst.snap)
    (hp : s'.logst.prev = s.logst.prev) (hst : s'.logst.stored = s.logst.stored)
    (hterm : uint.Z s.term ≤ uint.Z s'.term) (Htr : AppTrunc m ents s s')
    (Hpr : uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed ∧
      ((s.logst.snap = none ∨ s.logst.sip = true) →
        ∀ j : w64, uint.Z s.logst.prev.index' < uint.Z j →
          uint.Z j < uint.Z s.logst.inprogress →
          plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) j =
            plogTermAt s.logst.prev s.logst.stored j))
    (Hsip : SnapCondD rs s → s.logst.snap = none ∨ s.logst.sip = true)
    (HDT : uint.Z rs.dur.term ≤ uint.Z s.term) :
    ⊢ durTie (GF := GF) γ id rs s -∗
      □ (∀ e, ⌜e ∈ ents⌝ -∗ ∃ G, leadFull γ m.Term' G ∗
          ⌜plogTermAt base0 G e.Index' = some e.Term'⌝) -∗
      appF3 γ id m ents -∗
      durTie γ id rs' s' := by
  iintro #H #Hents #Hf3
  have hc : SnapCondD rs' s' ↔ SnapCondD rs s := by unfold SnapCondD; rw [hsn, hl]
  unfold durTie
  icases H with ⟨#H1, #H2⟩
  isplitl
  · unfold durTieS; rw [hd, hl, hsn, hp, hst]; iexact H1
  unfold rawDrop
  icases H2 with ⟨#R1, %R2, #R3⟩
  rw [hd]
  imodintro
  isplitr
  · iintro %x %Hx
    rw [hsn, hl] at Hx
    icases R1 $$ %x %Hx with ⟨%Hb, %T, %HT, #Hc, #Hw, #Htb⟩
    isplitr; · ipureintro; exact Hb
    iexists T
    iframe Hc Hw Htb
    ipureintro; omega
  isplitr
  · ipureintro; intro h; rw [hp, hst]; exact R2 (hc.1 h)
  iintro %Hc
  obtain ⟨Hc1, Hc2⟩ := Hc
  have Hc1' : SnapCondD rs s := hc.1 Hc1
  by_cases hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress
  · -- no truncation below the boundary: the old witness; the message's entries bounded by its F3
    have Hle : uint.nat s.logst.inprogress ≤ rs.dur.last := by
      have := uint_nat_eq s.logst.inprogress; have := uint_nat_eq s'.logst.inprogress; omega
    icases R3 $$ %(And.intro Hc1' Hle) with ⟨%T, %HT, #Hw, #Htb⟩
    iexists T
    isplitr; · ipureintro; omega
    isplitr; · iapply dropW_mono γ rs.dur _ _ _ _ hip (Int.le_refl _) $$ Hw
    unfold ipTB
    iintro !> %j %t %Hj
    obtain ⟨Hj1, Hj2, Hj3⟩ := Hj
    rcases Htr.2 j t Hj1 Hj2 Hj3 with ⟨-, Hb, Ho⟩ | ⟨Hmt, He⟩
    · iapply Htb; ipureintro; exact ⟨by omega, Hb, Ho⟩
    · iapply appF3_tb γ id m ents T t (by omega) He $$ Hf3
  have hlt : uint.Z s'.logst.inprogress < uint.Z s.logst.inprogress := by omega
  obtain ⟨Htm, Hcm', e, He, Hei, Hnm⟩ := Htr.1 hlt
  obtain ⟨Hdb, Hag⟩ := R2 Hc1'
  icases Hents $$ %e %He with ⟨%G, #HG, %HGe⟩
  have Hpj : uint.Z s.logst.prev.index' < uint.Z e.Index' := by rw [Hei]; omega
  have Hlog := Hpr.2 (Hsip Hc1') e.Index' Hpj (by rw [Hei]; exact hlt)
  iexists m.Term'
  isplitr; · ipureintro; rw [Htm]; exact Int.le_refl _
  isplitr
  · rw [← Hei]
    iapply dropW_intro γ rs.dur e.Index' m.Term' m.Term' G (entId e) (Int.le_refl _)
      ⟨by simp only [entId]; omega, by
        simp only [entId]
        rw [Hag e.Index' Hpj, ← Hlog]
        exact Hnm⟩
      (by rw [← Htm]; omega) (Int.le_refl _) HGe $$ HG
  unfold ipTB
  iintro !> %j %t %Hj
  obtain ⟨Hj1, Hj2, Hj3⟩ := Hj
  rcases Htr.2 j t Hj1 Hj2 Hj3 with ⟨Hu, -, -⟩ | ⟨-, He'⟩
  · exfalso; omega
  · iapply appF3_tb γ id m ents m.Term' t (Int.le_refl _) He' $$ Hf3

/-- (2026-12-01, #66 T3, helper s) **F3 of a snapshot message to node `id`, as the drop witness reads
it**: the snapshot of a term at least the message's, or `id`'s acknowledgement of its term. -/
def snapF3 (γ : RaftNames) (id : w64) (m : MessageM) (sv : SnapshotM) : IProp GF :=
  iprop(⌜uint.Z m.Term' ≤ uint.Z sv.Metadata'.Term'⌝ ∨ ∃ i, ackFrag γ id m.Term' i)

instance snapF3_pers (γ : RaftNames) (id : w64) (m : MessageM) (sv : SnapshotM) :
    Persistent (snapF3 (GF := GF) γ id m sv) := by
  unfold snapF3; infer_instance

/-- (2026-12-01, #66 T3b; #66 T3, helper s: the bound by F3) **`durTie` across a `MsgSnap`'s step**:
kept (`durTie_congr`) if the log is; after a restore, `durTieS` is vacuous (`durTie_vac`), and
`rawDrop`'s snapshot clause holds of the restored snapshot: above `D`'s base (past the commit index,
which is past `D`'s base or the old pending snapshot), with the message's commit certificate, and a
drop witness at its index: the snapshot itself if `D` does not hold it (its leader's log has it), else
the old boundary's or old snapshot's witness (the log, which agreed with `D` below the boundary, did
not hold it); of leaders up to the message's term, which its F3 bounds by the snapshot's
(`snapF3`). -/
theorem durTie_snap (γ : RaftNames) {id : w64} {rs rs' : RNState} {s s' : NState} {m : MessageM}
    {sv : SnapshotM}
    (hd : rs'.dur = rs.dur) (hl : rs'.slent = rs.slent) (hst : s'.logst.stored = s.logst.stored)
    (hterm : uint.Z s.term ≤ uint.Z s'.term) (Hsl : SnapLogStep sv m s s')
    (Hpr : uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed ∧
      ((s.logst.snap = none ∨ s.logst.sip = true) →
        ∀ j : w64, uint.Z s.logst.prev.index' < uint.Z j →
          uint.Z j < uint.Z s.logst.inprogress →
          plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) j =
            plogTermAt s.logst.prev s.logst.stored j))
    (Hsip : SnapCondD rs s → s.logst.snap = none ∨ s.logst.sip = true)
    (Hsnp' : ∀ y, s.logst.snap = some y → s.logst.prev = y)
    (Hlent : ∀ l, rs.slent = some l → uint.Z l.snap.Metadata'.Index' ≤ uint.Z s.logst.committed)
    (HDT : uint.Z rs.dur.term ≤ uint.Z s.term) :
    ⊢ durTie (GF := GF) γ id rs s -∗
      (∃ G, leadFull γ m.Term' G ∗
        ⌜plogTermAt base0 G (snapId sv).index' = some (snapId sv).term'⌝ ∗
        commitIn γ G (snapId sv).index' m.Term') -∗
      snapF3 γ id m sv -∗
      durTie γ id rs' s' := by
  iintro #H #HG #Hf3
  have Hsnp : ∀ y, s.logst.snap = some y → uint.Z y.index' ≤ uint.Z s.logst.committed :=
    fun y hy => by rw [← Hsnp' y hy]; exact Hpr.1
  rcases Hsl with ⟨hpv, hsn, hlg, hip, -⟩ | ⟨Htm, hpv, hsn, -, Hgt, Hnm, -⟩
  · iapply durTie_congr γ hd hl hsn hpv hst hterm (by rw [hip]; exact Int.le_refl _)
      (fun j t hj ht => by rw [hpv, hlg] at *; exact .inl ⟨hj, ht⟩) $$ H
  icases HG with ⟨%G, #HGl, %HGt, #HGc⟩
  have Hgt' : uint.Z s.logst.committed < uint.Z (snapId sv).index' := Hgt
  have Hnl : ∀ l, rs'.slent = some l → snapId sv ≠ snapId l.snap := by
    intro l hl' heq
    rw [hl] at hl'
    have h1 := Hlent l hl'
    have : uint.Z (snapId sv).index' = uint.Z (snapId l.snap).index' := by rw [heq]
    simp only [snapId] at this h1 Hgt
    omega
  have Hnc : ¬ SnapCondD rs' s' := by
    unfold SnapCondD; rw [hsn]
    rintro (h | ⟨l, hl', h⟩)
    · cases h
    · exact Hnl l hl' (Option.some.inj h)
  unfold durTie
  icases H with ⟨#H1, #H2⟩
  isplitl
  · unfold durTieS
    iintro !> %Hc
    exact absurd Hc Hnc
  unfold rawDrop
  icases H2 with ⟨#R1, %R2, #R3⟩
  rw [hd]
  -- `D`'s base is below the commit index
  have Hbc : uint.Z rs.dur.base.index' ≤ uint.Z s.logst.committed ∨
      ∃ y, s.logst.snap = some y ∧ ∀ l, rs.slent = some l → y ≠ snapId l.snap := by
    by_cases hc : SnapCondD rs s
    · exact .inl (Int.le_trans (R2 hc).1 Hpr.1)
    · right
      cases hy : s.logst.snap with
      | none => exact absurd (.inl hy) hc
      | some y =>
        refine ⟨y, rfl, fun l hl' he => hc (.inr ⟨l, hl', by rw [hy, he]⟩)⟩
  ihave %Hbase : ⌜uint.Z rs.dur.base.index' < uint.Z (snapId sv).index'⌝ $$ []
  · rcases Hbc with h | ⟨y, hy, hyl⟩
    · ipureintro; omega
    · icases R1 $$ %y %(And.intro hy hyl) with ⟨%Hb, -⟩
      ipureintro; have := Hsnp y hy; omega
  ihave #Hdw : dropW γ rs.dur (snapId sv).index' m.Term' $$ []
  · by_cases hh : plogTermAt rs.dur.base rs.dur.ents (snapId sv).index' = some (snapId sv).term'
    · -- `D` holds the snapshot: the old witness, at or below it
      by_cases hc : SnapCondD rs s
      · obtain ⟨Hdb, Hag⟩ := R2 hc
        by_cases hle : uint.Z s.logst.inprogress ≤ uint.Z (snapId sv).index'
        · have Hr := (plogTermAt_some_range _ _ _ _ hh).2
          icases R3 $$ %(And.intro hc (by
            unfold plogLastIndexZ at Hr; unfold RaftState.last
            have := uint_nat_eq s.logst.inprogress; have := uint_nat_eq rs.dur.base.index'
            omega)) with ⟨%T, %HT, #Hw, -⟩
          iapply dropW_mono γ rs.dur _ _ _ _ hle (by rw [← Htm]; omega) $$ Hw
        · exfalso
          have Hpj : uint.Z s.logst.prev.index' < uint.Z (snapId sv).index' := by
            simp only [snapId] at Hgt ⊢; omega
          apply Hnm
          show plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (snapId sv).index' =
            some (snapId sv).term'
          rw [Hpr.2 (Hsip hc) _ Hpj (by omega), ← Hag _ Hpj, hh]
      · obtain ⟨y, hy, hyl⟩ : ∃ y, s.logst.snap = some y ∧
            ∀ l, rs.slent = some l → y ≠ snapId l.snap := by
          cases hy : s.logst.snap with
          | none => exact absurd (.inl hy) hc
          | some y => exact ⟨y, rfl, fun l hl' he => hc (.inr ⟨l, hl', by rw [hy, he]⟩)⟩
        icases R1 $$ %y %(And.intro hy hyl) with ⟨-, %T, %HT, -, #Hw, -⟩
        iapply dropW_mono γ rs.dur _ _ _ _ (by
          have := Hsnp y hy; simp only [snapId] at Hgt ⊢; omega) (by rw [← Htm]; omega) $$ Hw
    · -- `D` does not hold it: the snapshot itself, in its leader's log
      iapply dropW_intro γ rs.dur (snapId sv).index' m.Term' m.Term' G (snapId sv)
        (Int.le_refl _) ⟨Hbase, hh⟩ (by rw [← Htm]; omega) (Int.le_refl _) HGt
        $$ HGl
  imodintro
  isplitr
  · iintro %x %Hx
    obtain ⟨hx, -⟩ := Hx
    rw [hsn] at hx
    cases hx
    isplitr; · ipureintro; exact Hbase
    iexists m.Term'
    isplitr; · ipureintro; rw [Htm]; exact Int.le_refl _
    isplitr
    · unfold dropSnapCertId
      iexists m.Term', G
      iframe HGl HGc
      ipureintro; exact ⟨Int.le_refl _, HGt⟩
    isplitr; · iexact Hdw
    iapply dropTB_of_f3 γ id m.Term' m.Term' (snapId sv).term' (Int.le_refl _)
    unfold snapF3
    icases Hf3 with (%Hle | ⟨%i, #Ha⟩)
    · ileft; ipureintro; exact Hle
    · iright; iexists i; iexact Ha
  isplitr
  · ipureintro; intro h; exact absurd h Hnc
  iintro %Hc
  exact absurd Hc.1 Hnc

/-- (durability stage II (i)) **A restore makes the tie vacuous**: a snapshot pending that is not
the one lent out (a `MsgSnap`'s restore, above the commit index, so above a lent snapshot). -/
theorem durTieS_vac (γ : RaftNames) {rs : RNState} {s : NState} {x : entryID}
    (hsn : s.logst.snap = some x) (hl : ∀ l, rs.slent = some l → x ≠ snapId l.snap) :
    ⊢ durTieS (GF := GF) γ rs s := by
  unfold durTieS
  iintro !> %Hc
  exfalso
  rcases Hc with h | ⟨l, h1, h2⟩
  · rw [hsn] at h; cases h
  · rw [hsn] at h2; exact hl l h1 (Option.some.inj h2)

/-- (durability stage II (i)) **The acknowledgement of a lent snapshot keeps the tie**: the loan
returned, the boundary and what the storage holds kept, and no snapshot left pending only if the
lent one was (`stableSnapTo` hits only at its index); (2026-12-01, #66 T3b) a snapshot left pending
was pending, not the lent one, and neither the term nor the in-progress boundary moves back; (#66 T3,
helper s) the log grown only by entries of the node's term (`LogG`). -/
theorem durTie_ack (γ : RaftNames) {id : w64} {rs rs' : RNState} {s s' : NState} {l : SnapLoan}
    (hd : rs'.dur = rs.dur) (hl : rs.slent = some l) (hl' : rs'.slent = none)
    (hp : s'.logst.prev = s.logst.prev) (hst : s'.logst.stored = s.logst.stored)
    (hsn : s'.logst.snap = none → s.logst.snap = some (snapId l.snap))
    (hsn' : ∀ y, s'.logst.snap = some y → s.logst.snap = some y ∧ y ≠ snapId l.snap)
    (hterm : uint.Z s.term ≤ uint.Z s'.term)
    (hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress) (hlog : LogG s s') :
    durTie (GF := GF) γ id rs s ⊢ durTie γ id rs' s' := by
  have hc : SnapCondD rs' s' → SnapCondD rs s := by
    unfold SnapCondD
    rintro (h | ⟨l', h1, -⟩)
    · exact .inr ⟨l, hl, hsn h⟩
    · rw [hl'] at h1; cases h1
  have Hs' : SnapCondD rs' s' → s'.logst.snap = none := by
    rintro (h | ⟨l', h1, -⟩)
    · exact h
    · rw [hl'] at h1; cases h1
  unfold durTie
  iintro ⟨#H, #R⟩
  isplitl
  · unfold durTieS
    iintro !> %Hc
    rw [hd, hp, hst]
    iapply H
    ipureintro; exact .inr ⟨l, hl, hsn (Hs' Hc)⟩
  unfold rawDrop
  icases R with ⟨#R1, %R2, #R3⟩
  rw [hd]
  imodintro
  isplitr
  · iintro %x %Hx
    obtain ⟨Hx1, -⟩ := Hx
    obtain ⟨Hy1, Hy2⟩ := hsn' x Hx1
    icases R1 $$ %x %(And.intro Hy1 (fun l' hl'' => by rw [hl] at hl''; cases hl''; exact Hy2))
      with ⟨%Hb, %T, %HT, #Hc, #Hw, #Htb⟩
    isplitr; · ipureintro; exact Hb
    iexists T
    iframe Hc Hw Htb
    ipureintro; omega
  isplitr
  · ipureintro; intro h; rw [hp, hst]; exact R2 (hc h)
  iintro %Hc
  obtain ⟨Hc1, Hc2⟩ := Hc
  have Hc1' : SnapCondD rs s := hc Hc1
  have Hle : uint.nat s.logst.inprogress ≤ rs.dur.last := by
    have := uint_nat_eq s.logst.inprogress; have := uint_nat_eq s'.logst.inprogress; omega
  icases R3 $$ %(And.intro Hc1' Hle) with ⟨%T, %HT, #Hw, #Htb⟩
  iexists T
  isplitr; · ipureintro; omega
  isplitr; · iapply dropW_mono γ rs.dur _ _ _ _ hip (Int.le_refl _) $$ Hw
  iapply ipTB_keep γ id T hp HT hlog hip $$ Htb

theorem dropSnapCert_of_snapId (γ : RaftNames) (sn : SnapshotM) (T : w64) :
    ⊢ dropSnapCertId (GF := GF) γ (snapId sn) T -∗ dropSnapCert γ (some sn) T := by
  unfold snapId; exact dropSnapCert_of_id γ sn T

/-- (2026-12-01, #66 T3b; #66 T3, helper s: the bound by F3) **The drop witness a `Ready` hands out**
(`dropRdy`, below the node's term), from `rawDrop`: the batch's snapshot is the pending one, not lent
(clause 1); without one, the batch's first entry is the log's at the in-progress boundary, above the
log's boundary, which is at or above `D`'s base (clauses 2, 3). -/
theorem rawDrop_rdy (γ : RaftNames) {id : w64} (rs : RNState) (s : NState) (snap : Option SnapshotM)
    (es : List EntryM)
    (Hcase : (snap = none ∧ s.logst.snap = none ∧
        uint.Z s.logst.prev.index' < uint.Z s.logst.inprogress ∧
        ∀ e0, es.head? = some e0 → e0.Index' = s.logst.inprogress ∧
          uint.nat e0.Index' ≤ rs.dur.last + 1 ∧
          plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) e0.Index' = some e0.Term') ∨
      (∃ sn, snap = some sn ∧ s.logst.snap = some (snapId sn) ∧
        ∀ l, rs.slent = some l → snapId sn ≠ snapId l.snap)) :
    durTie (GF := GF) γ id rs s ⊢ dropRdy γ id rs.dur s.term snap es := by
  unfold durTie rawDrop dropRdy
  iintro ⟨-, #R1, %R2, #R3⟩
  rcases Hcase with ⟨rfl, Hsn, Hpi, He0⟩ | ⟨sn, rfl, Hsn, Hnl⟩
  · have Hc : SnapCondD rs s := .inl Hsn
    obtain ⟨Hdb, -⟩ := R2 Hc
    isplitr
    · ipureintro
      intro e0 he0
      obtain ⟨h1, h2, -⟩ := He0 e0 he0
      exact ⟨by rw [h1]; omega, h2⟩
    iintro !> %Hh
    obtain ⟨e0, he0, Hh0⟩ := Hh
    obtain ⟨h1, -, h3⟩ := He0 e0 he0
    have Hr := (plogTermAt_some_range _ _ _ _ Hh0).2
    icases R3 $$ %(And.intro Hc (by
      unfold plogLastIndexZ at Hr; unfold RaftState.last
      rw [← h1]
      have := uint_nat_eq e0.Index'; have := uint_nat_eq rs.dur.base.index'
      omega)) with ⟨%T, %HT, #Hw, #Htb⟩
    have Hfp : firstPos none es = s.logst.inprogress := by simp only [firstPos, he0]; exact h1
    have Hft : firstTerm none es = e0.Term' := by simp only [firstTerm, he0]
    unfold dropHeldW
    iexists T
    isplitr; · ipureintro; exact HT
    isplitr; · rw [Hfp]; iexact Hw
    isplitr; · unfold dropSnapCert; itrivial
    rw [Hft]
    iunfold ipTB at Htb
    iapply Htb
    ipureintro; exact ⟨by rw [h1]; exact Int.le_refl _, by rw [h1]; exact Hpi, h3⟩
  · icases R1 $$ %(snapId sn) %(And.intro Hsn Hnl) with ⟨%Hb, %T, %HT, #Hc, #Hw, #Htb⟩
    isplitr
    · ipureintro; exact Hb
    iintro !> %-
    unfold dropHeldW
    iexists T
    isplitr; · ipureintro; exact HT
    isplitr
    · rw [show firstPos (some sn) es = (snapId sn).index' from rfl]; iexact Hw
    isplitr
    · iapply dropSnapCert_of_snapId γ sn T $$ Hc
    rw [show firstTerm (some sn) es = (snapId sn).term' from rfl]
    iexact Htb

/-- (durability stage II, G2) **A fresh node's tie**: at the initial durable state, with the log's
boundary at zero and the storage holding nothing after it; (2026-12-01, #66 T3b) no snapshot
pending and the in-progress boundary past zero (`rawDrop` vacuous). -/
theorem durTie_fresh (γ : RaftNames) {id : w64} (rs : RNState) (s : NState) (Hd : rs.dur = RaftState.init)
    (Hp : s.logst.prev = entryID.mk (W64 0) (W64 0)) (Hst : s.logst.stored = [])
    (Hsn : s.logst.snap = none) (Hip : 0 < uint.Z s.logst.inprogress) :
    ⊢ durTie (GF := GF) γ id rs s := by
  unfold durTie
  isplitl
  · unfold durTieS
    iintro !> %_ %fp %Hfp _
    ipureintro
    obtain ⟨Hlen, -, -⟩ := Hfp
    rw [Hp] at Hlen
    have Hfp0 : fp = [] := List.eq_nil_of_length_eq_zero (by
      have : uint.Z (entryID.mk (W64 0) (W64 0)).index' = 0 := rfl
      omega)
    subst Hfp0
    rw [Hd, Hst, Hp]
    refine ⟨⟨rfl, FullOk_base0⟩, Int.le_refl _⟩
  unfold rawDrop
  iintro !>
  isplitr
  · iintro %x %Hx; rw [Hsn] at Hx; exact absurd Hx.1 (by simp)
  isplitr
  · ipureintro; intro _; rw [Hd, Hp, Hst]; exact ⟨Int.le_refl _, fun _ _ => rfl⟩
  iintro %Hc
  exfalso
  have h2 := Hc.2
  rw [Hd] at h2
  have h0 : RaftState.init.last = 0 := rfl
  rw [h0] at h2
  have := uint_nat_eq s.logst.inprogress
  omega

/-- (durability stage II, G2) `DurFull` of a batch's state reads only the base and the entries: not
the hard state's term, vote and commit. -/
theorem DurFull_next_tvc (S : RaftState) (t v c t' v' c' : w64) (o : Option SnapshotM)
    (es F : List EntryM) :
    DurFull (S.next t v c o es) F ↔ DurFull (S.next t' v' c' o es) F := by
  cases o <;> exact Iff.rfl

/-- (durability stage II, G2) A batch of no entries and no snapshot leaves the base and the
entries. -/
theorem DurFull_next_nil (S : RaftState) (t v c : w64) (F : List EntryM) :
    DurFull (S.next t v c none []) F ↔ DurFull S F := Iff.rfl

/-- (durability stage II, G2) **A batch with a snapshot**: its state's full log is the prefix up to
the snapshot (`fp`, of the snapshot's id) with the batch's entries after it, numbered from it. -/
theorem DurFull_next_snap (S : RaftState) (t v c : w64) (sv : SnapshotM) (fp es : List EntryM)
    (Hfp : FullOk (entryID.mk sv.Metadata'.Term' sv.Metadata'.Index') fp)
    (Hidx : LogIndicesOk (entryID.mk sv.Metadata'.Term' sv.Metadata'.Index') es) :
    DurFull (S.next t v c (some sv) es) (fp ++ es) := by
  have Happ : appendEnts (entryID.mk sv.Metadata'.Term' sv.Metadata'.Index') [] es = es := by
    cases hu : es with
    | nil => rfl
    | cons e0 r =>
      have h1 := Hidx 0 e0 (by rw [hu]; rfl)
      unfold appendEnts plogTruncateAppend
      have : (uint.Z (entryID.mk sv.Metadata'.Term' sv.Metadata'.Index').index' + 1 -
          uint.Z e0.Index').toNat = 0 := by
        simp only at h1 ⊢; omega
      simp only [this, List.drop_zero, List.take_nil, List.nil_append]
  have Hl : fp.length = uint.nat sv.Metadata'.Index' := by
    have := Hfp.1; have h2 := uint_nat_eq sv.Metadata'.Index'; simp only at this; omega
  refine ⟨?_, ?_⟩
  · show appendEnts (entryID.mk sv.Metadata'.Term' sv.Metadata'.Index') [] es =
      (fp ++ es).drop (uint.nat sv.Metadata'.Index')
    rw [Happ, ← Hl, List.drop_left]
  · show FullOk (entryID.mk sv.Metadata'.Term' sv.Metadata'.Index')
      ((fp ++ es).take (uint.nat sv.Metadata'.Index'))
    rw [← Hl, List.take_left]
    exact Hfp

/-- (durability stage II, G2) After a `Ready` nothing unstable is left to hand out. -/
theorem nextUnstable_acceptUnstable (ls : LogState)
    (Hnw : uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int) + 1 < 2 ^ 64) :
    nextUnstable (logAcceptUnstable ls) = [] := by
  unfold nextUnstable logAcceptUnstable logEnd logLast logOffset
  apply List.drop_eq_nil_of_le
  have h0 := word.unsigned_range ls.prev.index'
  have : uint.Z (W64 (uint.Z ls.prev.index' + ls.sents.length + ls.uents.length) + W64 1) =
      uint.Z ls.prev.index' + ls.sents.length + ls.uents.length + 1 := by word
  simp only
  rw [this]; omega

/-- (durability stage II (i)) **A `Ready`'s batch is the full log**: if the recorded durable state is
what the storage holds (`durTie`, with no snapshot pending) and what raft handed out is a prefix of
that (`PersistCut`), the batch of the unstable entries not yet handed out, appended to it, is the
full log: they start past the in-progress prefix, which is the storage's, above the durable base.
-/
theorem durFull_cut (D : RaftState) (fp : List EntryM) (ls : LogState) (t v c : w64)
    (HP : PersistCut ls) (Hsn : ls.snap = none) (Hfp : FullOk ls.prev fp)
    (HD : DurFull D (fp ++ ls.stored)) (Hb : uint.Z D.base.index' ≤ uint.Z ls.prev.index') :
    DurFull (D.next t v c none (nextUnstable ls)) (fp ++ ls.sents ++ ls.uents) := by
  obtain ⟨⟨Hpre, Hall⟩, Hip1, Hip2, Hidx⟩ := HP Hsn
  obtain ⟨HDe, HDf⟩ := HD
  have Hfl : (fp.length : Int) = uint.Z ls.prev.index' := Hfp.1
  have hb0 := uint_nat_eq D.base.index'
  have hk : (uint.Z ls.inprogress - logOffset ls).toNat ≤ ls.uents.length := by
    omega
  have Hnu : nextUnstable ls = ls.uents.drop (uint.Z ls.inprogress - logOffset ls).toNat := rfl
  generalize hkd : (uint.Z ls.inprogress - logOffset ls).toNat = k at hk Hnu Hpre Hall
  have hbfp : uint.nat D.base.index' ≤ fp.length := by omega
  have HfT : ∀ L : List EntryM, (fp ++ L).take (uint.nat D.base.index') =
      fp.take (uint.nat D.base.index') := fun L => List.take_append_of_le_length hbfp
  rw [Hnu]
  cases hd : ls.uents.drop k with
  | nil =>
    have hkU : k = ls.uents.length := by
      have := List.drop_eq_nil_iff.1 hd; omega
    have Hst := Hall hkU
    refine ⟨?_, ?_⟩
    · show appendEnts D.base D.ents [] = _
      simp only [appendEnts]
      rw [List.append_assoc, Hst]; exact HDe
    · show FullOk D.base _
      rw [List.append_assoc, Hst]; exact HDf
  | cons e0 r =>
    have he0 : ls.uents[k]? = some e0 := by
      have h := congrArg (fun L : List EntryM => L[0]?) hd
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h
      exact h
    have he0' : (ls.sents ++ ls.uents)[ls.sents.length + k]? = some e0 := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact he0
    have Hi0 := Hidx _ _ he0'
    obtain ⟨tl, htl⟩ := Hpre
    have hlenA : (ls.sents ++ ls.uents.take k).length = ls.sents.length + k := by
      simp only [List.length_append, List.length_take]; omega
    refine ⟨?_, ?_⟩
    · show appendEnts D.base D.ents (e0 :: r) = _
      have hz : (uint.Z D.base.index' + 1 - uint.Z e0.Index').toNat = 0 := by
        push_cast at Hi0; omega
      simp only [appendEnts, hz, List.drop_zero, plogTruncateAppend]
      have hn : (uint.Z e0.Index' - uint.Z D.base.index' - 1).toNat =
          (fp ++ (ls.sents ++ ls.uents.take k)).length - uint.nat D.base.index' := by
        simp only [List.length_append, List.length_take]
        push_cast at Hi0; omega
      rw [hn, HDe, ← htl]
      show _ = List.drop (uint.nat D.base.index') (fp ++ ls.sents ++ ls.uents)
      have hle : uint.nat D.base.index' ≤ (fp ++ (ls.sents ++ ls.uents.take k)).length := by
        simp only [List.length_append, List.length_take]; omega
      have hA : fp ++ (ls.sents ++ ls.uents.take k ++ tl) =
          (fp ++ (ls.sents ++ ls.uents.take k)) ++ tl := by simp
      rw [hA, List.drop_append_of_le_length hle,
        List.take_append_of_le_length (by simp only [List.length_drop]; omega),
        List.take_of_length_le (by simp only [List.length_drop]; omega), ← hd,
        ← List.drop_append_of_le_length hle]
      congr 1
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    · show FullOk D.base (List.take (uint.nat D.base.index') (fp ++ ls.sents ++ ls.uents))
      rw [List.append_assoc, HfT]
      rw [HfT] at HDf
      exact HDf

/-! ### `prevHardSt`'s record below the node's hard state (2026-11-01, durability stage II (m))

`RNState.phs` (`prevHardSt`, the last non-empty hard state accepted) and `RNState.hlb` (a lower
bound `ownRawNodeReady_abandon` raises) are below the node's hard state: the term and the commit
index never move back, and a vote is never taken back within a term (`GMode.StepOut.voteLe`). With
it a `Ready` computed from the node has the hard state after it the node's (`readyWithoutAccept`'s
equation, `ownRawNodeIdle_ready`). And the commit index handed out is below the unstable entries
not yet handed out, and below a pending snapshot not lent out (restored above the commit index):
what a `Ready`'s entries and snapshot are past (`ReadyFacts`). (2026-11-30, #66/#67 S0) And the durable
state the next batch is cut from (`RNState.dur`) has its term and vote below the node's (`DurTVLe`):
`acceptReady` sets it to the node's hard state then, a start to the node's, and a step only moves
the node's up (`HsLe`); `readyCut` reads it, for a write point with the batch's term and vote. -/

/-- The node's hard state (`r.hardState()`). -/
def hsOf (s : NState) : HardStateM := HardStateM.mk s.term s.vote s.logst.committed

theorem hsOf_eq (s : NState) : hardstateVal (nodeHardstate s) = hsOf s := rfl

/-- `a` is below `b`: the term and the commit index not above `b`'s, and at `b`'s term a vote of
`a`'s is `b`'s. -/
def HsLe (a b : HardStateM) : Prop :=
  uint.Z a.Term' ≤ uint.Z b.Term' ∧ uint.Z a.Commit' ≤ uint.Z b.Commit' ∧
    (a.Term' = b.Term' → a.Vote' = W64 0 ∨ a.Vote' = b.Vote')

theorem HsLe.refl (a : HardStateM) : HsLe a a := ⟨Int.le_refl _, Int.le_refl _, fun _ => .inr rfl⟩

theorem HsLe.trans {a b c : HardStateM} (h1 : HsLe a b) (h2 : HsLe b c) : HsLe a c := by
  refine ⟨Int.le_trans h1.1 h2.1, Int.le_trans h1.2.1 h2.2.1, fun hc => ?_⟩
  have hab : a.Term' = b.Term' := by
    have := h1.1; have := h2.1
    have : uint.Z a.Term' = uint.Z c.Term' := by rw [hc]
    apply word.unsigned_inj; omega
  rcases h1.2.2 hab with h | h
  · exact .inl h
  · rcases h2.2.2 (hab.symm.trans hc) with h' | h'
    · exact .inl (h.trans h')
    · exact .inr (h.trans h')

/-- Two hard states below each other are equal. -/
theorem HsLe.antisymm {a b : HardStateM} (h1 : HsLe a b) (h2 : HsLe b a) : a = b := by
  have ht : a.Term' = b.Term' := by apply word.unsigned_inj; have := h1.1; have := h2.1; omega
  have hc : a.Commit' = b.Commit' := by
    apply word.unsigned_inj; have := h1.2.1; have := h2.2.1; omega
  have hv : a.Vote' = b.Vote' := by
    rcases h1.2.2 ht with h | h
    · rcases h2.2.2 ht.symm with h' | h'
      · rw [h, h']
      · exact h'.symm
    · exact h
  cases a; cases b; simp only at ht hc hv; subst ht hc hv; rfl

/-- The zero hard state is below every hard state. -/
theorem HsLe.zero (b : HardStateM) : HsLe (HardStateM.mk (W64 0) (W64 0) (W64 0)) b :=
  ⟨by have := uint_Z_nonneg b.Term'; exact this, by have := uint_Z_nonneg b.Commit'; exact this,
    fun _ => .inl rfl⟩

/-- Below the zero hard state is only the zero hard state. -/
theorem HsLe.eq_zero {a : HardStateM} (h : HsLe a (HardStateM.mk (W64 0) (W64 0) (W64 0))) :
    a = HardStateM.mk (W64 0) (W64 0) (W64 0) :=
  HsLe.antisymm h (HsLe.zero a)

/-- A step's hard states: the term and the vote as the mode's model moves them (`PVoteLe`), the
commit index not back. -/
theorem HsLe.of_step {s s' : NState} (hv : PVoteLe (toPState s) (toPState s'))
    (hc : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed) : HsLe (hsOf s) (hsOf s') :=
  ⟨hv.1, hc, fun h => (hv.2 h.symm).imp id Eq.symm⟩

/-- A step that keeps the term, the vote and the commit index. -/
theorem HsLe.of_eq {s s' : NState} (ht : s'.term = s.term) (hv : s'.vote = s.vote)
    (hc : s'.logst.committed = s.logst.committed) : HsLe (hsOf s) (hsOf s') := by
  unfold hsOf; rw [ht, hv, hc]; exact HsLe.refl _

/-- A pending snapshot is the one lent out, or there is none (`durTie`'s condition). -/
def SnapCond (rs : RNState) (s : NState) : Prop :=
  s.logst.snap = none ∨ ∃ l, rs.slent = some l ∧ s.logst.snap = some (snapId l.snap)

/-- See the section header. -/
def PhsOk (rs : RNState) (s : NState) : Prop :=
  HsLe rs.phs (hsOf s) ∧ HsLe rs.hlb (hsOf s) ∧
  (SnapCond rs s → uint.Z rs.phs.Commit' < uint.Z s.logst.inprogress) ∧
  (∀ sid, s.logst.snap = some sid → (∀ l, rs.slent = some l → sid ≠ snapId l.snap) →
    uint.Z rs.phs.Commit' < uint.Z sid.index') ∧
  DurTVLe rs.dur s.term s.vote

/-- A durable state's own term and vote are past it. -/
theorem DurTVLe.refl (S : RaftState) : DurTVLe S S.term S.vote :=
  ⟨Int.le_refl _, fun _ => .inr rfl⟩

/-- Past a hard state below `b` (`HsLe`): past `b`. -/
theorem DurTVLe.trans_hs {S : RaftState} {a b : HardStateM} (h1 : DurTVLe S a.Term' a.Vote')
    (h2 : HsLe a b) : DurTVLe S b.Term' b.Vote' := by
  refine ⟨Int.le_trans h1.1 h2.1, fun hc => ?_⟩
  have hab : S.term = a.Term' := by
    have := h1.1; have := h2.1
    have : uint.Z S.term = uint.Z b.Term' := by rw [hc]
    apply word.unsigned_inj; omega
  rcases h1.2 hab with h | h
  · exact .inl h
  · rcases h2.2.2 (hab.symm.trans hc) with h' | h'
    · exact .inl (h.trans h')
    · exact .inr (h.trans h')

/-- Through a step (`HsLe` of the hard states). -/
theorem DurTVLe.step {S : RaftState} {s s' : NState} (h : DurTVLe S s.term s.vote)
    (hle : HsLe (hsOf s) (hsOf s')) : DurTVLe S s'.term s'.vote :=
  DurTVLe.trans_hs (a := hsOf s) (b := hsOf s') h hle

/-- The initial durable state's term and vote (zero) are below every term and vote. -/
theorem DurTVLe.init (T V : w64) : DurTVLe RaftState.init T V :=
  ⟨by have := uint_Z_nonneg T; exact this, fun _ => .inl rfl⟩

/-- A batch's durable state has the batch's hard state's term and vote. -/
theorem DurTVLe.readyDurable (S : RaftState) (h : HardStateM) (L : Option SnapLoan) (es : List EntryM) :
    DurTVLe (readyDurable S h L es) h.Term' h.Vote' :=
  DurTVLe.refl _

theorem PhsOk.durTV {rs : RNState} {s : NState} (H : PhsOk rs s) : DurTVLe rs.dur s.term s.vote :=
  H.2.2.2.2

theorem PhsOk.commit_le {rs : RNState} {s : NState} (H : PhsOk rs s) :
    uint.Z rs.phs.Commit' ≤ uint.Z s.logst.committed := H.1.2.1

/-- **A step keeps it**: the records and the loan kept, the hard state not back, the pending
snapshot kept, and `offsetInProgress` not back or (a truncation) past the commit index. -/
theorem PhsOk.keep {rs rs' : RNState} {s s' : NState} (H : PhsOk rs s)
    (hp : rs'.phs = rs.phs) (hh : rs'.hlb = rs.hlb) (hl : rs'.slent = rs.slent)
    (hle : HsLe (hsOf s) (hsOf s')) (hsn : s'.logst.snap = s.logst.snap)
    (hip : uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress ∨
      uint.Z s.logst.committed < uint.Z s'.logst.inprogress)
    (hd : rs'.dur = rs.dur := by first | rfl | assumption) : PhsOk rs' s' := by
  obtain ⟨H1, H2, H3, H4, H5⟩ := H
  have hc := H1.2.1
  refine ⟨by rw [hp]; exact H1.trans hle, by rw [hh]; exact H2.trans hle, fun hcnd => ?_,
    fun sid hs hn => ?_, by rw [hd]; exact H5.step hle⟩
  · have hcnd' : SnapCond rs s := by unfold SnapCond at hcnd ⊢; rw [hsn, hl] at hcnd; exact hcnd
    have := H3 hcnd'
    rw [hp]; rcases hip with h | h <;> simp only [hsOf] at hc <;> omega
  · rw [hp]; rw [hsn] at hs; exact H4 sid hs (by rw [← hl]; exact hn)

/-- **A restore keeps it**: a snapshot restored above the commit index, not the one lent out. -/
theorem PhsOk.restore {rs rs' : RNState} {s s' : NState} {x : entryID} (H : PhsOk rs s)
    (hp : rs'.phs = rs.phs) (hh : rs'.hlb = rs.hlb) (hl : rs'.slent = rs.slent)
    (hle : HsLe (hsOf s) (hsOf s')) (hsn : s'.logst.snap = some x)
    (hx : uint.Z s.logst.committed < uint.Z x.index')
    (hnl : ∀ l, rs.slent = some l → x ≠ snapId l.snap)
    (hd : rs'.dur = rs.dur := by first | rfl | assumption) : PhsOk rs' s' := by
  obtain ⟨H1, H2, -, -, H5⟩ := H
  have hc := H1.2.1
  refine ⟨by rw [hp]; exact H1.trans hle, by rw [hh]; exact H2.trans hle, fun hcnd => ?_,
    fun sid hs _ => ?_, by rw [hd]; exact H5.step hle⟩
  · exfalso
    rcases hcnd with h | ⟨l, h1, h2⟩
    · rw [hsn] at h; cases h
    · rw [hsn] at h2; rw [hl] at h1; exact hnl l h1 (Option.some.inj h2)
  · rw [hsn] at hs; cases hs
    rw [hp]; simp only [hsOf] at hc; omega

/-- **A fresh node's**: `prevHardSt`'s record and the lower bound the zero hard state, no snapshot
pending (`offsetInProgress` past the boundary, `PersistCut`). -/
theorem PhsOk.zero {rs : RNState} {s : NState} (hp : rs.phs = hsZero) (hh : rs.hlb = hsZero)
    (hsn : s.logst.snap = none) (hpc : PersistCut s.logst)
    (hd : rs.dur = RaftState.init := by first | rfl | assumption) : PhsOk rs s := by
  refine ⟨by rw [hp]; exact HsLe.zero _, by rw [hh]; exact HsLe.zero _, fun _ => ?_,
    fun sid hs => (by rw [hsn] at hs; cases hs), by rw [hd]; exact DurTVLe.init _ _⟩
  have h1 := (hpc hsn).2.1
  have h2 := uint_Z_nonneg s.logst.prev.index'
  unfold logOffset at h1
  rw [hp]; show uint.Z (W64 0) < _; rw [show uint.Z (W64 0) = 0 from rfl]; omega

/-- A step's `offsetInProgress`: not back, but by a `MsgApp`'s truncation, past the commit index
(`AppTrunc`, `TruncAt`). -/
theorem ip_of_step {m : MessageM} {ents : List EntryM} {s s' : NState}
    (hi : m.Type' ≠ MsgApp → uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress)
    (ht : StepLog m ents s s') :
    uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress ∨
      uint.Z s.logst.committed < uint.Z s'.logst.inprogress := by
  by_cases h : m.Type' = MsgApp
  · by_cases hlt : uint.Z s'.logst.inprogress < uint.Z s.logst.inprogress
    · exact .inr ((ht.1 h).1 hlt).2.1
    · exact .inl (by omega)
  · exact .inl (hi h)

/-- **A `MsgSnap`'s step keeps it** (`SnapLogStep`): the pending snapshot kept, or one restored above
the commit index, so above a lent one's. -/
theorem PhsOk.snapStep {rs rs' : RNState} {s s' : NState} {sv : SnapshotM} {m : MessageM}
    (H : PhsOk rs s) (hp : rs'.phs = rs.phs) (hh : rs'.hlb = rs.hlb) (hl : rs'.slent = rs.slent)
    (hle : HsLe (hsOf s) (hsOf s')) (Hsl : SnapLogStep sv m s s')
    (hlc : ∀ l, rs.slent = some l → uint.Z l.snap.Metadata'.Index' ≤ uint.Z s.logst.committed)
    (hd : rs'.dur = rs.dur := by first | rfl | assumption) :
    PhsOk rs' s' := by
  rcases Hsl with ⟨-, hsn, -, hip, -⟩ | ⟨-, -, hsn, -, hc, -⟩
  · exact H.keep hp hh hl hle hsn (.inl (by rw [hip]; exact Int.le_refl _)) hd
  · refine H.restore hp hh hl hle hsn hc (fun l h heq => ?_) hd
    have := hlc l h
    have : uint.Z (snapId sv).index' = uint.Z (snapId l.snap).index' := by rw [heq]
    simp only [snapId] at this
    omega

/-- (2026-11-12, trace-check implementation step 3; design §3.2 item 1 (c), §3.4) **The leader
exclusion's clause**: the bootstrap log's entries are configuration entries (the traced cluster's
three `AddNode`s; a fixed fact of the cluster, established with the capability), and a node that is no
follower has applied the bootstrap log (`hup` campaigns only with no conf entry committed and not
applied, lemma (i); `applied` never moves back). -/
def RnTrBoot (γ : RaftNames) (s : NState) : Prop :=
  (∀ e ∈ γ.reBoot, IsConfEnt e) ∧
  (s.role ≠ .follower → (γ.reBoot.length : Int) ≤ uint.Z s.logst.applied)

/-- The role kept and `applied` not back. -/
theorem RnTrBoot.keep {γ : RaftNames} {s s' : NState} (h : RnTrBoot γ s) (hr : s'.role = s.role)
    (ha : uint.Z s.logst.applied ≤ uint.Z s'.logst.applied) : RnTrBoot γ s' :=
  ⟨h.1, fun h' => Int.le_trans (h.2 (hr ▸ h')) ha⟩

/-- **Through a step** (`RoleUp`, `raft.Step.spec`'s `PreCandStep`; the ticks' `TickStep`): a
follower that leaves the role does so by `hup`'s campaign, whose check (`HupFact`: no conf entry
committed and not applied, at the end state's log) at a log starting with the bootstrap log, committed
past it, puts `applied` past it (lemma (i), `bootPrefix_unapplied`); otherwise as `keep`. -/
theorem RnTrBoot.step {γ : RaftNames} {s s' : NState} (h : RnTrBoot γ s)
    (hup : s'.role ≠ .follower → s.role = .follower → ∃ s0 : NState, HupFact s0 s')
    (ha : uint.Z s.logst.applied ≤ uint.Z s'.logst.applied)
    (hprev : uint.Z s'.logst.prev.index' = 0) (hpre : γ.reBoot <+: s'.logst.sents ++ s'.logst.uents)
    (hcm : (γ.reBoot.length : Int) ≤ uint.Z s'.logst.committed) : RnTrBoot γ s' := by
  refine ⟨h.1, fun hr' => ?_⟩
  by_cases hf : s.role = .follower
  · obtain ⟨s0, hlog, -, hno, -, -, hcmb⟩ := hup hr' hf
    rw [hlog] at hprev hpre hcm ⊢
    apply Int.not_lt.1
    intro hlt
    exact hno (.inl <| bootPrefix_unapplied s0.logst γ.reBoot hprev hpre h.1 hcm hcmb hlt)
  · exact Int.le_trans (h.2 hf) ha

/-- `RoleUp`'s form of `RnTrBoot.step`'s premise. -/
theorem RoleUp.hup {m : MessageM} {s s' : NState} (h : RoleUp m s s') :
    s'.role ≠ .follower → s.role = .follower → ∃ s0 : NState, HupFact s0 s' :=
  fun h1 h2 => ⟨s, (h h1 h2).2⟩

/-- (session bp6) A step that keeps the role (`LocalFrame`) is a `RoleUp`. -/
theorem RoleUp.of_role {m : MessageM} {s s' : NState} (h : s'.role = s.role) : RoleUp m s s' :=
  fun h1 h2 => absurd (h ▸ h2) h1

/-- (2026-11-12, trace-check implementation step 3; design §3.2 item 1) **The traced node's pure
clauses** beyond its configuration's scope: (b) in the traced scope (`TrScope`: no transferee, no read
pending) with every message of its outbox of a type a traced node hands out (`TrOutMsg`), kept by a
step's `OutTyStep`; (d) no automatic leave at the configuration the struct is at (`c.autoLeave = false`;
"not joint" is `trCapB`'s). Clause (e) (`applied ≤ capplied`, dynamic mode) is not a clause: it is
`RInv.applied_cidx` of the ghost state (`ownRawNode_applied_capplied`), at every state. -/
def RnTrPure (γ : RaftNames) (c : CfgM) (s : NState) : Prop :=
  TrScope s ∧ (∀ m ∈ s.outbox, TrOutMsg m) ∧ c.autoLeave = false ∧ RnTrBoot γ s

/-- `RnTrPure` reads the scope's fields, the outbox and the configuration's flag only. -/
theorem RnTrPure.congr {γ : RaftNames} {c : CfgM} {s s' : NState} (h : RnTrPure γ c s)
    (hl : s'.lt = s.lt) (hr : s'.rd.ro.pending = s.rd.ro.pending) (hp : s'.rd.pend = s.rd.pend)
    (ho : s'.outbox = s.outbox) (hrole : s'.role = s.role)
    (ha : uint.Z s.logst.applied ≤ uint.Z s'.logst.applied) : RnTrPure γ c s' :=
  ⟨⟨hl.trans h.1.1, hr.trans h.1.2.1, hp.trans h.1.2.2⟩, fun m hm => h.2.1 m (ho ▸ hm), h.2.2.1,
    h.2.2.2.keep hrole ha⟩

/-- `RnTrPure` through a traced step in scope (`OutTyStep`), the configuration kept; the leader
exclusion's clause at the end state given (`RnTrBoot.step`). -/
theorem RnTrPure.step {γ : RaftNames} {c : CfgM} {s s' : NState} (h : RnTrPure γ c s)
    (htr : s.gh.tr.isSome) (ho : OutTyStep s s') (hb : RnTrBoot γ s') : RnTrPure γ c s' := by
  obtain ⟨hsc, hout⟩ := ho htr h.1
  exact ⟨hsc, fun m hm => (hout m hm).elim (h.2.1 m) id, h.2.2.1, hb⟩

/-- (2026-11-11, Q8 stage 1 slice 25n) **The node's trace capability** (`ownRawNode`'s `"Hrntr"`):
nothing at an untraced node; at a traced one (`s.gh.tr = some _`), the traced configuration's scope
(pre-vote off and no learners, the Draft's P3, `TracedConfigOk` at `StartNode`, which no step changes;
check-quorum off as the struct's field, persistent, `ownRaftPhysC_cq`), the log never compacted (`TrNoSnap`, the Draft's P2), and the simulation's capability
idle at the node's state with any `booted` flag (Q19): what the traced node API hands
`raft.Step`'s traced bundle (`stepBundle_traced.on`) and the ticks. `r` is the `raft` struct, `c` the
configuration it is at (`ownRawNode`'s `cf`). (2026-11-12, trace-check implementation step 3; design
§3.2 item 1) And the clauses `RnTrPure` ((b), (d)), and (a): the flag set once anything is delivered
(`dl`, the `RNState`'s `delivered`: a `Ready` line, which sets it, comes before any delivery; kept by a
step through the bundle's monotone flag). -/
def rnTrace (γ : RaftNames) (r : Loc) (id : w64) (c : CfgM) (dl : List EntryM) (s : NState) : IProp GF :=
  match s.gh.tr with
  | none => iprop(emp)
  | some _ => iprop(⌜s.prevote = false ∧ c.learners = ∅⌝ ∗ ⌜RnTrPure γ c s⌝ ∗
      r.[raft, go!"checkQuorum"] ↦□ false ∗
      TrNoSnap s.gh.tr s.logst ∗ ∃ b : Bool, ⌜dl ≠ [] → b = true⌝ ∗
        trCapB s.gh.tr γ r id c b (fun C => SimIdle C s))

/-- An untraced node's: nothing. -/
theorem rnTrace_none (γ : RaftNames) (r : Loc) (id : w64) (c : CfgM) (dl : List EntryM) (s : NState)
    (h : s.gh.tr = none) : ⊢ rnTrace (GF := GF) γ r id c dl s := by
  unfold rnTrace; rw [h]; exact .rfl

/-- The idle relation reads the node's state only through its protocol reading. -/
theorem simIdle_congr {s s' : NState} (h : toPState s = toPState s') (C : List w64) :
    SimIdle C s = SimIdle C s' := by
  have h1 : s.term = s'.term := congrArg PState.term h
  have h2 : s.logst.committed = s'.logst.committed := congrArg PState.commit h
  unfold SimIdle; rw [h1, h2, h]

/-- **At a state reading the same** (the trace mode, the configuration's scope, the log's boundary
and storage, the protocol reading, (2026-11-12, implementation step 3) the transferee and the
delivered log's emptiness): the capability carried over. -/
theorem rnTrace_congr (γ : RaftNames) (r : Loc) (id : w64) (c : CfgM) {dl dl' : List EntryM}
    {s s' : NState}
    (htr : s'.gh.tr = s.gh.tr) (hpv : s'.prevote = s.prevote)
    (hp : s'.logst.prev = s.logst.prev) (hst : s'.logst.storage = s.logst.storage)
    (hps : toPState s = toPState s') (hlt : s'.lt = s.lt := by rfl)
    (hro : s'.rd.ro.pending = s.rd.ro.pending := by rfl) (hpd : s'.rd.pend = s.rd.pend := by rfl)
    (hrole : s'.role = s.role := by rfl) (hap : s'.logst.applied = s.logst.applied := by rfl)
    (hdl : dl' ≠ [] → dl ≠ [] := by first | exact id | (intro h; exact h)) :
    rnTrace (GF := GF) γ r id c dl s ⊢ rnTrace γ r id c dl' s' := by
  have hf : (fun C => SimIdle C s) = (fun C => SimIdle C s') := funext (simIdle_congr hps)
  have ho : s'.outbox = s.outbox := (congrArg PState.outbox hps).symm
  have hpure : RnTrPure γ c s → RnTrPure γ c s' := fun h =>
    h.congr hlt hro hpd ho hrole (by rw [hap]; exact Int.le_refl _)
  unfold rnTrace TrNoSnap; rw [htr]
  cases s.gh.tr with
  | none => exact .rfl
  | some _ =>
    rw [hpv, hp, hst, hf]
    dsimp only
    iintro ⟨%H1, %H2, #H3, #H4, %b, %hb, H5⟩
    iframe H3 H4
    isplitr; · ipureintro; exact H1
    isplitr; · ipureintro; exact hpure H2
    iexists b
    isplitr; · ipureintro; exact fun h => hb (hdl h)
    iexact H5

/-- (2026-12-04, raft boot-pending, `notes/raft-bootpend.md` session bp5) **A boot-pending node** (pure):
`applied` at most the configuration index `capplied`, which is short of the bootstrap log, whose every
entry is a conf entry and committed, and a boot-pending follower (`BootFol`: it cannot campaign). Its
tracker is the bootstrap log's prefix, the ghost configuration the cluster's (`RNTie`). -/
def BootPendR (γ : RaftNames) (rs : RNState) (s : NState) : Prop :=
  uint.nat s.logst.applied ≤ rs.capplied ∧ rs.capplied < γ.reBoot.length ∧
  γ.reBoot.length ≤ uint.nat s.logst.committed ∧ (∀ e ∈ γ.reBoot, IsConfEnt e) ∧ BootFol s

/-- (2026-12-04, session bp5) **The `RawNode`'s configuration tie**: in the dynamic mode the tracker
(`rs.cfg`) is the struct's configuration `cf`, and the ghost configuration `gc` is the tracker unless
the node is boot-pending (`rs.bpend`), when `BootPendR` holds. -/
def RNTie (γ : RaftNames) (rs : RNState) (gc : CCState) (cf : CfgM) (s : NState) : Prop :=
  rs.mode.isDyn = true → rs.cfg.cfg = cf ∧ (rs.bpend = false → gc = rs.cfg) ∧
    (rs.bpend = true → BootPendR γ rs s)

theorem RNTie.cfg {γ : RaftNames} {rs : RNState} {gc : CCState} {cf : CfgM} {s : NState}
    (h : RNTie γ rs gc cf s) (hd : rs.mode.isDyn = true) : rs.cfg.cfg = cf := (h hd).1

theorem RNTie.gc_eq {γ : RaftNames} {rs : RNState} {gc : CCState} {cf : CfgM} {s : NState}
    (h : RNTie γ rs gc cf s) (hb : rs.bpend = false) (hd : rs.mode.isDyn = true) : gc = rs.cfg :=
  (h hd).2.1 hb

/-- (session bp6) A node that is no follower is not boot-pending. -/
theorem RNTie.bpend_of_nonfol {γ : RaftNames} {rs : RNState} {gc : CCState} {cf : CfgM} {s : NState}
    (h : RNTie γ rs gc cf s) (hd : rs.mode.isDyn = true) (hr : s.role ≠ .follower) :
    rs.bpend = false := by
  cases hb : rs.bpend
  · rfl
  · exact absurd ((h hd).2.2 hb).2.2.2.2.1 hr

/-- (session bp6) At a node that is no follower the ghost configuration is the tracker. -/
theorem RNTie.gc_eq_nonfol {γ : RaftNames} {rs : RNState} {gc : CCState} {cf : CfgM} {s : NState}
    (h : RNTie γ rs gc cf s) (hd : rs.mode.isDyn = true) (hr : s.role ≠ .follower) : gc = rs.cfg :=
  h.gc_eq (h.bpend_of_nonfol hd hr) hd

/-- The tie at the tracker, outside boot-pending. -/
theorem RNTie.of_eq {γ : RaftNames} {rs : RNState} {cf : CfgM} {s : NState}
    (h : rs.mode.isDyn = true → rs.cfg.cfg = cf) (hb : rs.bpend = false) : RNTie γ rs rs.cfg cf s :=
  fun hd => ⟨h hd, fun _ => rfl, fun h' => by rw [hb] at h'; cases h'⟩

/-- The tie carried to another state and record: the tracker, the flag and the boot-pending facts. -/
theorem RNTie.mono {γ : RaftNames} {rs rs' : RNState} {gc : CCState} {cf cf' : CfgM} {s s' : NState}
    (h : RNTie γ rs gc cf s) (hm : rs'.mode = rs.mode) (hc : rs'.cfg = rs.cfg)
    (hb : rs'.bpend = rs.bpend) (hcf : cf' = cf)
    (hbp : rs.mode.isDyn = true → rs.bpend = true → BootPendR γ rs s → BootPendR γ rs' s') :
    RNTie γ rs' gc cf' s' := by
  intro hd
  rw [hm] at hd
  obtain ⟨h1, h2, h3⟩ := h hd
  refine ⟨hc ▸ hcf ▸ h1, fun hb' => hc ▸ h2 (hb ▸ hb'), fun hb' => hbp hd (hb ▸ hb') (h3 (hb ▸ hb'))⟩

/-- (session bp6) The tie carried at a node not boot-pending (the harness scope's `RnCfgIn`). -/
theorem RNTie.of_nb {γ : RaftNames} {rs rs' : RNState} {gc : CCState} {cf : CfgM} {s s' : NState}
    (h : RNTie γ rs gc cf s) (hb : rs.bpend = false) (hm : rs'.mode = rs.mode := by rfl)
    (hc : rs'.cfg = rs.cfg := by rfl) (hb' : rs'.bpend = rs.bpend := by rfl) : RNTie γ rs' gc cf s' :=
  RNTie.mono h hm hc hb' rfl (fun _ hb2 _ => absurd (hb.symm.trans hb2) Bool.false_ne_true)

/-- `BootPendR` carried to another state with the same configuration index, `applied` at most it,
the commit index not lower, and a boot-pending follower kept. -/
theorem BootPendR.mono {γ : RaftNames} {rs rs' : RNState} {s s' : NState} (h : BootPendR γ rs s)
    (hca : rs'.capplied = rs.capplied) (hap : uint.nat s'.logst.applied ≤ rs.capplied)
    (hcm : uint.nat s.logst.committed ≤ uint.nat s'.logst.committed) (hf : BootFol s') :
    BootPendR γ rs' s' := by
  obtain ⟨-, h2, h3, h4, -⟩ := h
  exact ⟨hca ▸ hap, hca ▸ h2, Nat.le_trans h3 hcm, h4, hf⟩

/-- See the file header. `s` is the node's physical state, `c` the configuration the struct is
at, `fp` the ghost full prefix (the dynamic mode's ghost part is `⟨rs.capplied, rs.cfg, fp⟩`);
`delivered` is the committed log up to `applying` (`isCommitted_agree` makes it the one such
list), `unpersisted` the log's. Since 2026-10-14 (reconfiguration stage B7 part 2) in either
mode (`rs.mode`): the struct at any configuration (`ownRaftPhysCV c`) and the ghost state as
`raft.Step` keeps it (`ownStepGhost`), with `NStateWf` for `NStateRel`. (2026-10-16, stage R5:
`prevHardSt` points to a read-only hard state `hprev` (`hsRO`; `NewRawNode` sets it to
`r.hardState()`, `acceptReady` to a `Ready`'s fresh one), existential like the soft state: no
spec states it; `stepsOnAdvance` holds pointers `steps`, each message owned (`msgIn`, its
entries read-only), with `pendingRel` of its state -- `Advance` hands each to `raft.Step`.) -/
def ownRawNode (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) : IProp GF :=
  iprop(∃ (s : NState) (cf : CfgM) (fp : List EntryM) (ds : DecMap) (rnv : RawNode) (sv : SoftState)
      (hprev : HardStateM) (steps : List Loc) (gc : CCState),
  "Hrn" ∷ rawNodeOwn rn rnv ∗
  "Hphys" ∷ ownRaftPhysCV cf cf.voters rnv.raft' id s ∗
  "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s ∗
  "#Hsdrf" ∷ sdrOk rnv.raft' rs.mode ∗
  "%Hwf" ∷ ⌜NStateWf s⌝ ∗
  -- scope (static mode): the node is a voter (`Step`'s premise for a snapshot; a shrinking
  -- `ApplyConfChange`'s). (From 2026-10-14 to 2026-10-29, stage U5, also no auto-leave joint
  -- configuration, `cf.autoLeave = false`: `appliedTo`'s automatic leave was out of `raft.Step`'s
  -- scope.)
  "%Hin" ∷ ⌜rs.mode = .static → id ∈ γ.reCfg⌝ ∗
  -- scope: synchronous storage writes (`Config.AsyncStorageWrites` unset); `NewRawNode`
  -- copies the `Config` field
  "%Hasync" ∷ ⌜rnv.asyncStorageWrites' = false⌝ ∗
  -- `prevSoftSt`: a pointer to a `SoftState` nobody writes (it is either `NewRawNode`'s
  -- or a `Ready.SoftState`), held read-only; (2026-10-16, stage R5) `prevHardSt`: a pointer
  -- to a read-only hard state (`NewRawNode`'s `r.hardState()` or a `Ready.HardState`)
  "#Hsoft" ∷ rnv.prevSoftSt' ↦□ sv ∗
  "#Hhard" ∷ prevHS γ rnv.prevHardSt' hprev rs.phs ∗
  "Hsteps" ∷ rnv.stepsOnAdvance' ↦* steps ∗
  "Hsteps_cap" ∷ ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) ∗
  -- (2026-10-16, stage R5) each queued message owned, with its record (until then
  -- `pendingRel` of the Goose value, persistent, and `pendingOwn`)
  -- (D22 S-d3a) while a snapshot is lent, half of it, the queue once it is whole (`lentPend`)
  "Hpend" ∷ lentPend rs.slent (pendList γ id rs.bw steps rs.steps) ∗
  "#Hdeliv" ∷ isCommitted γ rs.delivered ∗
  -- the records of what the storage holds (2026-10-10), for the acknowledgement
  -- `Advance` steps (`PendingOk`, `stableOk_of_stored`)
  -- (2026-10-20, D22 S-c to D22 S-d3a: while no snapshot may be pending, `storedRecsP`) (D22
  -- S-d3b) at the `Ready`'s boundary, with what the acknowledgement's miss after a restore needs
  -- (`ackInv`)
  "#Hstrecs" ∷ ackInv γ rs s ∗
  -- (D22 S-d3a) the committed log up to a lent snapshot
  "#Hloanc" ∷ loanCom γ rs.slent ∗
  "%Hdlen" ∷ ⌜rs.delivered.length = (uint.Z s.logst.applying).toNat⌝ ∗
  "%Hunp" ∷ ⌜rs.unpersisted = s.logst.unpersisted⌝ ∗
  -- no snapshot pending unless a `MsgSnap` was stepped (`RNState.psnap`) or one is lent
  -- (`RNState.slent`, D22 S-d3a); until 2026-10-20, D22 S-c, none at all; (2026-10-28, stage U3c)
  -- in either mode (until then none in the dynamic mode, `DynNoSnap`)
  "%Hsnap" ∷ ⌜rs.psnap = false ∧ rs.slent = none → s.logst.snap = none⌝ ∗
  -- the queue is steppable (since 2026-10-10 unconditionally: until then only for an
  -- `advanceable` one)
  "%Hstok" ∷ ⌜StepsOk s rs.steps⌝ ∗
  "%Htrm" ∷ ⌜rs.term = s.term⌝ ∗
  -- (U8 v2) and the storage's ghost names
  "%Hstor" ∷ ⌜rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn⌝ ∗
  -- (2026-10-17; until then pre-vote off, `s.prevote = false`, its scope) in the dynamic mode a
  -- pre-candidate's campaign guard (2026-10-25, T-M M2b; until then pre-vote off there), and the
  -- term ceiling (`RNPv`)
  "%Hpvoff" ∷ ⌜RNPv rs fp s⌝ ∗
  -- the lower bounds for `node.go` (2026-10-10, `RNState.outlb`)
  "%Hrs_out" ∷ ⌜rs.outlb = s.gh.outlb⌝ ∗
  "%Hrs_unst" ∷ ⌜rs.unst = s.gh.unst⌝ ∗
  "%Hrs_clb" ∷ ⌜uint.Z rs.clb ≤ uint.Z s.logst.committed⌝ ∗
  -- (D19i part 1) the floor and `applied`
  "%Hrnfl" ∷ ⌜RNFl rs s⌝ ∗
  -- (D22 S-d3a) a snapshot `Ready`'s loan
  "%Hloan" ∷ ⌜LoanOk rs s⌝ ∗
  -- (2026-10-26, D22 J2, R-loc) the pending snapshot's receiver-local fact
  "#Hsloc" ∷ snapLocOk γ id s.logst.snap ∗
  "#Hhist" ∷ restoredSnapHistory γ id s.logst.ksn ∗
  "Hledger" ∷ restoreLedger γ id rs.sn s ∗
  -- (2026-10-28, stage U4a) the record of the storage's terms
  "%Hsdt" ∷ ⌜SdtTie rs s⌝ ∗
  -- (2026-11-01, durability stage I fix G2) the recorded role is the last reported soft state's,
  -- and the recorded durable state is the log (`durTie`)
  "%Hrole" ∷ ⌜rs.role = sv.RaftState'⌝ ∗
  "#Hdur" ∷ durTie γ id rs s ∗
  -- (2026-11-30, #66 tier 2, T2 step 2b) the view of the last cut state at the recorded durable
  -- state (the volatile half's `durWit` holds the other: the two agree at the cut)
  "Hdd" ∷ cview γ id CrashNames.d (1 : Qp).half rs.dur ∗
  -- (2026-11-01, durability stage II (m)) `prevHardSt`'s record and the hard state's lower bound
  -- below the node's hard state (`PhsOk`)
  "%Hphs" ∷ ⌜PhsOk rs s⌝ ∗
  -- (2026-11-09, Q8 stage 0 of `notes/trace-validation-plan.md`) the node's trace mode is the
  -- cluster's (`NGhost.tr`, set by the constructors and kept by every step)
  "%Hgtr" ∷ ⌜s.gh.tr = γ.reTrace⌝ ∗
  -- (2026-11-09, Q8 stage 1 slice 5) no message recorded as just queued (`NGhost.lq`: `send`
  -- pops what it pushes), which the queue-draining closures need (`ownRaftPhysC_view`'s `LqOk`)
  "%Hglq" ∷ ⌜s.gh.lq = []⌝ ∗
  -- (2026-12-04, raft boot-pending route (A), `notes/raft-bootpend.md`) the configuration tie: in the
  -- dynamic mode the ghost part's configuration is the struct's (until then `ownStepGhost`'s,
  -- `ghostRestM`; now `raft.Step`'s premise, `GMode.Tie`)
  -- (2026-12-04, session bp5) and the ghost configuration `gc`: the tracker's (`rs.cfg`) unless the
  -- node is boot-pending (`RNTie`)
  "%Hcftie" ∷ ⌜RNTie γ rs gc cf s⌝ ∗
  -- (2026-11-11, Q8 stage 1 slice 25n) the trace capability (`rnTrace`): `emp` untraced
  "Hrntr" ∷ rnTrace γ rnv.raft' id cf rs.delivered s)

/-- I-R. (W02 `hBF`, stage 2) The conjuncts of `ownRawNode` that take the state whole do not read
`NGhost.pe` (`ownRawNode_peRec`'s repacking at the recorded state). -/
theorem ackInv_pe (γ : RaftNames) (rs : RNState) (s : NState) (q : GMap w64 Unit) :
    ackInv (GF := GF) γ rs s ⊢ ackInv γ rs { s with gh := { s.gh with pe := q } } := .rfl

theorem restoreLedger_pe (γ : RaftNames) (id : w64) (sn : StorNames) (s : NState) (q : GMap w64 Unit) :
    restoreLedger (GF := GF) γ id sn s ⊢ restoreLedger γ id sn { s with gh := { s.gh with pe := q } } :=
  .rfl

theorem durTie_pe (γ : RaftNames) (id : w64) (rs : RNState) (s : NState) (q : GMap w64 Unit) :
    durTie (GF := GF) γ id rs s ⊢ durTie γ id rs { s with gh := { s.gh with pe := q } } := .rfl

theorem rnTrace_pe (γ : RaftNames) (r : Loc) (id : w64) (c : CfgM) (dl : List EntryM) (s : NState)
    (q : GMap w64 Unit) :
    rnTrace (GF := GF) γ r id c dl s ⊢ rnTrace γ r id c dl { s with gh := { s.gh with pe := q } } := .rfl

/-- I-R. (W02 `hBF`, stage 2) **`ownRawNode` with a fact of its state** `φ s` (`"%Hφ"`), the body
otherwise `ownRawNode`'s, copied: what a step's caller destructures after a ghost record that moved
the state (`ownRawNode_peRec`: the reply's sender recorded, `PeRec`). -/
def ownRawNodeWith (φ : NState → Prop) (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) : IProp GF :=
  iprop(∃ (s : NState) (cf : CfgM) (fp : List EntryM) (ds : DecMap) (rnv : RawNode) (sv : SoftState)
      (hprev : HardStateM) (steps : List Loc) (gc : CCState),
  "%Hφ" ∷ ⌜φ s⌝ ∗
  "Hrn" ∷ rawNodeOwn rn rnv ∗
  "Hphys" ∷ ownRaftPhysCV cf cf.voters rnv.raft' id s ∗
  "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s ∗
  "#Hsdrf" ∷ sdrOk rnv.raft' rs.mode ∗
  "%Hwf" ∷ ⌜NStateWf s⌝ ∗
  -- scope (static mode): the node is a voter (`Step`'s premise for a snapshot; a shrinking
  -- `ApplyConfChange`'s). (From 2026-10-14 to 2026-10-29, stage U5, also no auto-leave joint
  -- configuration, `cf.autoLeave = false`: `appliedTo`'s automatic leave was out of `raft.Step`'s
  -- scope.)
  "%Hin" ∷ ⌜rs.mode = .static → id ∈ γ.reCfg⌝ ∗
  -- scope: synchronous storage writes (`Config.AsyncStorageWrites` unset); `NewRawNode`
  -- copies the `Config` field
  "%Hasync" ∷ ⌜rnv.asyncStorageWrites' = false⌝ ∗
  -- `prevSoftSt`: a pointer to a `SoftState` nobody writes (it is either `NewRawNode`'s
  -- or a `Ready.SoftState`), held read-only; (2026-10-16, stage R5) `prevHardSt`: a pointer
  -- to a read-only hard state (`NewRawNode`'s `r.hardState()` or a `Ready.HardState`)
  "#Hsoft" ∷ rnv.prevSoftSt' ↦□ sv ∗
  "#Hhard" ∷ prevHS γ rnv.prevHardSt' hprev rs.phs ∗
  "Hsteps" ∷ rnv.stepsOnAdvance' ↦* steps ∗
  "Hsteps_cap" ∷ ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) ∗
  -- (2026-10-16, stage R5) each queued message owned, with its record (until then
  -- `pendingRel` of the Goose value, persistent, and `pendingOwn`)
  -- (D22 S-d3a) while a snapshot is lent, half of it, the queue once it is whole (`lentPend`)
  "Hpend" ∷ lentPend rs.slent (pendList γ id rs.bw steps rs.steps) ∗
  "#Hdeliv" ∷ isCommitted γ rs.delivered ∗
  -- the records of what the storage holds (2026-10-10), for the acknowledgement
  -- `Advance` steps (`PendingOk`, `stableOk_of_stored`)
  -- (2026-10-20, D22 S-c to D22 S-d3a: while no snapshot may be pending, `storedRecsP`) (D22
  -- S-d3b) at the `Ready`'s boundary, with what the acknowledgement's miss after a restore needs
  -- (`ackInv`)
  "#Hstrecs" ∷ ackInv γ rs s ∗
  -- (D22 S-d3a) the committed log up to a lent snapshot
  "#Hloanc" ∷ loanCom γ rs.slent ∗
  "%Hdlen" ∷ ⌜rs.delivered.length = (uint.Z s.logst.applying).toNat⌝ ∗
  "%Hunp" ∷ ⌜rs.unpersisted = s.logst.unpersisted⌝ ∗
  -- no snapshot pending unless a `MsgSnap` was stepped (`RNState.psnap`) or one is lent
  -- (`RNState.slent`, D22 S-d3a); until 2026-10-20, D22 S-c, none at all; (2026-10-28, stage U3c)
  -- in either mode (until then none in the dynamic mode, `DynNoSnap`)
  "%Hsnap" ∷ ⌜rs.psnap = false ∧ rs.slent = none → s.logst.snap = none⌝ ∗
  -- the queue is steppable (since 2026-10-10 unconditionally: until then only for an
  -- `advanceable` one)
  "%Hstok" ∷ ⌜StepsOk s rs.steps⌝ ∗
  "%Htrm" ∷ ⌜rs.term = s.term⌝ ∗
  -- (U8 v2) and the storage's ghost names
  "%Hstor" ∷ ⌜rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn⌝ ∗
  -- (2026-10-17; until then pre-vote off, `s.prevote = false`, its scope) in the dynamic mode a
  -- pre-candidate's campaign guard (2026-10-25, T-M M2b; until then pre-vote off there), and the
  -- term ceiling (`RNPv`)
  "%Hpvoff" ∷ ⌜RNPv rs fp s⌝ ∗
  -- the lower bounds for `node.go` (2026-10-10, `RNState.outlb`)
  "%Hrs_out" ∷ ⌜rs.outlb = s.gh.outlb⌝ ∗
  "%Hrs_unst" ∷ ⌜rs.unst = s.gh.unst⌝ ∗
  "%Hrs_clb" ∷ ⌜uint.Z rs.clb ≤ uint.Z s.logst.committed⌝ ∗
  -- (D19i part 1) the floor and `applied`
  "%Hrnfl" ∷ ⌜RNFl rs s⌝ ∗
  -- (D22 S-d3a) a snapshot `Ready`'s loan
  "%Hloan" ∷ ⌜LoanOk rs s⌝ ∗
  -- (2026-10-26, D22 J2, R-loc) the pending snapshot's receiver-local fact
  "#Hsloc" ∷ snapLocOk γ id s.logst.snap ∗
  "#Hhist" ∷ restoredSnapHistory γ id s.logst.ksn ∗
  "Hledger" ∷ restoreLedger γ id rs.sn s ∗
  -- (2026-10-28, stage U4a) the record of the storage's terms
  "%Hsdt" ∷ ⌜SdtTie rs s⌝ ∗
  -- (2026-11-01, durability stage I fix G2) the recorded role is the last reported soft state's,
  -- and the recorded durable state is the log (`durTie`)
  "%Hrole" ∷ ⌜rs.role = sv.RaftState'⌝ ∗
  "#Hdur" ∷ durTie γ id rs s ∗
  -- (2026-11-30, #66 tier 2, T2 step 2b) the view of the last cut state at the recorded durable
  -- state (the volatile half's `durWit` holds the other: the two agree at the cut)
  "Hdd" ∷ cview γ id CrashNames.d (1 : Qp).half rs.dur ∗
  -- (2026-11-01, durability stage II (m)) `prevHardSt`'s record and the hard state's lower bound
  -- below the node's hard state (`PhsOk`)
  "%Hphs" ∷ ⌜PhsOk rs s⌝ ∗
  -- (2026-11-09, Q8 stage 0 of `notes/trace-validation-plan.md`) the node's trace mode is the
  -- cluster's (`NGhost.tr`, set by the constructors and kept by every step)
  "%Hgtr" ∷ ⌜s.gh.tr = γ.reTrace⌝ ∗
  -- (2026-11-09, Q8 stage 1 slice 5) no message recorded as just queued (`NGhost.lq`: `send`
  -- pops what it pushes), which the queue-draining closures need (`ownRaftPhysC_view`'s `LqOk`)
  "%Hglq" ∷ ⌜s.gh.lq = []⌝ ∗
  -- (2026-12-04, raft boot-pending route (A), `notes/raft-bootpend.md`) the configuration tie: in the
  -- dynamic mode the ghost part's configuration is the struct's (until then `ownStepGhost`'s,
  -- `ghostRestM`; now `raft.Step`'s premise, `GMode.Tie`)
  -- (2026-12-04, session bp5) and the ghost configuration `gc`: the tracker's (`rs.cfg`) unless the
  -- node is boot-pending (`RNTie`)
  "%Hcftie" ∷ ⌜RNTie γ rs gc cf s⌝ ∗
  -- (2026-11-11, Q8 stage 1 slice 25n) the trace capability (`rnTrace`): `emp` untraced
  "Hrntr" ∷ rnTrace γ rnv.raft' id cf rs.delivered s)

/-- (2026-12-04, raft boot-pending route (A)) The `RawNode`'s configuration tie (`ownRawNode`'s
`Hcftie`) at a re-closing, from the context: the default of the closing lemmas' argument. -/
syntax "cftie_tac" : tactic

set_option hygiene false in
macro_rules | `(tactic| cftie_tac) => `(tactic| first
  | assumption
  | exact RNTie.mono Hcftie rfl rfl rfl rfl (fun _ _ h => h)
  | (subst_vars; assumption)
  | (subst_vars; exact RNTie.mono Hcftie rfl rfl rfl rfl (fun _ _ h => h))
  | (exact fun h => by cases h)
  | (subst_vars; exact fun h => by cases h))

/-- A ghost configuration over `cf` gives `GMode.Tie` of the node's ghost mode. -/
theorem RNMode.toG_tie_eq {mode : RNMode} {ca : Nat} {cfg : CCState} {fp : List EntryM} {ds : DecMap}
    {cf : CfgM} {s : NState} (h : mode.isDyn = true → cfg.cfg = cf) :
    (mode.toG ⟨ca, cfg, fp, ds⟩).Tie cf s := by
  cases mode with
  | static => trivial
  | dyn dec c0 h0 _ => exact .inl (h rfl)

/-- (session bp5) The `RawNode`'s tie gives `GMode.Tie` of the node's ghost mode: a boot-pending node
is a boot-pending follower. -/
theorem RNMode.toG_tie {γ : RaftNames} {rs : RNState} {ca : Nat} {gc : CCState} {fp : List EntryM}
    {ds : DecMap} {cf : CfgM} {s : NState} (h : RNTie γ rs gc cf s) :
    (rs.mode.toG ⟨ca, gc, fp, ds⟩).Tie cf s := by
  cases hm : rs.mode with
  | static => trivial
  | dyn dec c0 h0 _ =>
    have hd : rs.mode.isDyn = true := by rw [hm]; rfl
    obtain ⟨h1, h2, h3⟩ := h hd
    cases hb : rs.bpend
    · exact .inl ((h2 hb).symm ▸ h1)
    · exact .inr (h3 hb).2.2.2.2

/-- (session bp5) The tie at a node that is no follower: the ghost configuration is over `cf`. -/
theorem RNTie.toG_cfgEq {γ : RaftNames} {rs : RNState} {ca : Nat} {gc : CCState} {fp : List EntryM}
    {ds : DecMap} {cf : CfgM} {s : NState} (h : RNTie γ rs gc cf s) (hr : s.role ≠ .follower) :
    ∀ dec c0 h0 g, rs.mode.toG ⟨ca, gc, fp, ds⟩ = .dyn dec c0 h0 g → g.cfg.cfg = cf := by
  intro dec c0 h0 g hm
  have ht := RNMode.toG_tie (ca := ca) (fp := fp) (ds := ds) h
  rw [hm] at ht
  exact BootFol.cfg_of ht hr

/-- The tie, at every ghost part of the node's mode. -/
theorem RNMode.toG_cfgEq {mode : RNMode} {ca : Nat} {cfg : CCState} {fp : List EntryM} {ds : DecMap}
    {cf : CfgM} (h : mode.isDyn = true → cfg.cfg = cf) :
    ∀ dec c0 h0 g, mode.toG ⟨ca, cfg, fp, ds⟩ = .dyn dec c0 h0 g → g.cfg.cfg = cf := by
  intro dec c0 h0 g hm
  cases mode with
  | static => cases hm
  | dyn _ _ _ _ => cases hm; exact h rfl

/-- Closing the predicate, with the trace capability (`rnTrace`, slice 25n, last); the pure
premises are first, the resources in the order of the definition. (2026-10-16, stage R5: the hard state `hprev` after the soft state; the
queue `pendList`, owned; no `pendingOwn`.) -/
theorem ownRawNode_intro_tr (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (s : NState) (c : CfgM) (fp : List EntryM) {ds : DecMap} (rnv : RawNode) (sv : SoftState)
    (hprev : HardStateM) (steps : List Loc) {gc : CCState}
    (Hwf : NStateWf s) (Hin : rs.mode = .static → id ∈ γ.reCfg)
    (Hasync : rnv.asyncStorageWrites' = false)
    (Hdlen : rs.delivered.length = (uint.Z s.logst.applying).toNat)
    (Hunp : rs.unpersisted = s.logst.unpersisted)
    (Hsnap : rs.psnap = false ∧ rs.slent = none → s.logst.snap = none)
    (Hstok : StepsOk s rs.steps)
    (Htrm : rs.term = s.term) (Hstor : rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn)
    (Hpvoff : RNPv rs fp s) (Hrs_out : rs.outlb = s.gh.outlb)
    (Hrs_unst : rs.unst = s.gh.unst) (Hrs_clb : uint.Z rs.clb ≤ uint.Z s.logst.committed)
    (Hrnfl : RNFl rs s) (Hloan : LoanOk rs s) (Hsdt : SdtTie rs s)
    (Hrole : rs.role = sv.RaftState') (Hphs : PhsOk rs s)
    (Hgtr : s.gh.tr = γ.reTrace := by tr_keep) (Hglq : s.gh.lq = [] := by tr_keep)
    (Hcftie : RNTie γ rs gc c s := by cftie_tac) :
    ⊢ rawNodeOwn rn rnv -∗ ownRaftPhysCV c c.voters rnv.raft' id s -∗
      ownStepGhost (GF := GF) γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s -∗
      sdrOk rnv.raft' rs.mode -∗
      rnv.prevSoftSt' ↦□ sv -∗ prevHS γ rnv.prevHardSt' hprev rs.phs -∗ rnv.stepsOnAdvance' ↦* steps -∗
      ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) -∗
      lentPend rs.slent (pendList γ id rs.bw steps rs.steps) -∗
      isCommitted γ rs.delivered -∗
      ackInv γ rs s -∗
      loanCom γ rs.slent -∗
      -- (2026-10-26, D22 J2) the pending snapshot's receiver-local fact
      snapLocOk γ id s.logst.snap -∗
      restoredSnapHistory γ id s.logst.ksn -∗
      restoreLedger γ id rs.sn s -∗
      -- (2026-11-01, durability stage I fix G2) the durable state's tie
      durTie γ id rs s -∗
      -- (2026-11-11, Q8 stage 1 slice 25n) the trace capability
      rnTrace γ rnv.raft' id c rs.delivered s -∗
      -- (2026-11-30, T2 step 2b) the view of the last cut state
      cview γ id CrashNames.d (1 : Qp).half rs.dur -∗
      ownRawNode γ rn id rs := by
  iintro Hrn Hphys Hghost #Hsdrf #Hsoft #Hhard Hsteps Hcap Hpend #Hdeliv #Hstrecs #Hloanc #Hsloc #Hhist Hledger #Hdur Hrntr Hdd
  unfold ownRawNode
  iexists s, c, fp, ds, rnv, sv, hprev, steps, gc
  simp only [named]
  iframe Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hcap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd
  ipureintro
  exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hstok, Htrm, Hstor, Hpvoff, Hrs_out,
    Hrs_unst, Hrs_clb, Hrnfl, Hloan, Hsdt, Hrole, Hphs, Hgtr, Hglq, Hcftie⟩

/-- Closing the predicate at an untraced node (`Hntr`: the trace capability is `emp`,
`rnTrace_none`, from the cluster's mode); otherwise `ownRawNode_intro_tr`. -/
theorem ownRawNode_intro (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (s : NState) (c : CfgM) (fp : List EntryM) {ds : DecMap} (rnv : RawNode) (sv : SoftState)
    (hprev : HardStateM) (steps : List Loc) {gc : CCState}
    (Hwf : NStateWf s) (Hin : rs.mode = .static → id ∈ γ.reCfg)
    (Hasync : rnv.asyncStorageWrites' = false)
    (Hdlen : rs.delivered.length = (uint.Z s.logst.applying).toNat)
    (Hunp : rs.unpersisted = s.logst.unpersisted)
    (Hsnap : rs.psnap = false ∧ rs.slent = none → s.logst.snap = none)
    (Hstok : StepsOk s rs.steps)
    (Htrm : rs.term = s.term) (Hstor : rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn)
    (Hpvoff : RNPv rs fp s) (Hrs_out : rs.outlb = s.gh.outlb)
    (Hrs_unst : rs.unst = s.gh.unst) (Hrs_clb : uint.Z rs.clb ≤ uint.Z s.logst.committed)
    (Hrnfl : RNFl rs s) (Hloan : LoanOk rs s) (Hsdt : SdtTie rs s)
    (Hrole : rs.role = sv.RaftState') (Hphs : PhsOk rs s)
    (Hgtr : s.gh.tr = γ.reTrace := by tr_keep) (Hglq : s.gh.lq = [] := by tr_keep)
    (Hntr : γ.reTrace = none := by assumption)
    (Hcftie : RNTie γ rs gc c s := by cftie_tac) :
    ⊢ rawNodeOwn rn rnv -∗ ownRaftPhysCV c c.voters rnv.raft' id s -∗
      ownStepGhost (GF := GF) γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s -∗
      sdrOk rnv.raft' rs.mode -∗
      rnv.prevSoftSt' ↦□ sv -∗ prevHS γ rnv.prevHardSt' hprev rs.phs -∗ rnv.stepsOnAdvance' ↦* steps -∗
      ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) -∗
      lentPend rs.slent (pendList γ id rs.bw steps rs.steps) -∗
      isCommitted γ rs.delivered -∗
      ackInv γ rs s -∗
      loanCom γ rs.slent -∗
      -- (2026-10-26, D22 J2) the pending snapshot's receiver-local fact
      snapLocOk γ id s.logst.snap -∗
      restoredSnapHistory γ id s.logst.ksn -∗
      restoreLedger γ id rs.sn s -∗
      -- (2026-11-01, durability stage I fix G2) the durable state's tie
      durTie γ id rs s -∗
      -- (2026-11-30, T2 step 2b) the view of the last cut state
      cview γ id CrashNames.d (1 : Qp).half rs.dur -∗
      ownRawNode γ rn id rs := by
  iintro Hrn Hphys Hghost #Hsdrf #Hsoft #Hhard Hsteps Hcap Hpend #Hdeliv #Hstrecs #Hloanc #Hsloc #Hhist Hledger #Hdur Hdd
  ihave Hrntr := rnTrace_none (GF := GF) γ rnv.raft' id c rs.delivered s (Hgtr.trans Hntr)
  iapply ownRawNode_intro_tr γ rn id rs s c fp (ds := ds) rnv sv hprev steps (gc := gc) Hwf Hin Hasync Hdlen Hunp
    Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs Hgtr Hglq Hcftie
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hcap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- (2026-11-12, trace-check implementation step 3; design §3.2 item 1 (e), §3.4 lemma (ii)) **In the
dynamic mode `applied` is at most the configuration index** the `RawNode` holds (`rs.capplied`, the
ghost part's `cidx`): `RInv.applied_cidx` of the ghost state, at every state, so no clause of
`rnTrace` (the design's (e)) is needed for it. -/
theorem ownStepGhost_applied_capplied (γ : RaftNames) (md : RNMode) (ca : Nat) (cfg : CCState)
    (fp : List EntryM) (ds : DecMap) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ (md.toG ⟨ca, cfg, fp, ds⟩) c id s ⊢
      ⌜md.isDyn = true → uint.nat s.logst.applied ≤ ca⌝ ∗
        ownStepGhost γ (md.toG ⟨ca, cfg, fp, ds⟩) c id s := by
  cases md with
  | static => iintro H; iframe H; ipureintro; intro h; cases h
  | dyn dec c0 h0 h1 =>
    apply persistent_entails_right
    iintro H
    iunfold ownStepGhost at H
    icases H with ⟨-, Hr⟩
    iunfold ghostRest at Hr
    icases Hr with ⟨-, Hr, -⟩
    simp only [RNMode.toG, ghostRestM]
    icases Hr with ⟨%HC, -⟩
    ipureintro
    intro _
    exact HC.2.applied_cidx

/-! ### The static mode, as before (2026-10-14, stage B7 part 2)

In the static mode the struct's configuration has the ghost state's voters, not joint
(`CfgStatic`): the struct and the ghost state can be read as `ownRawNode` held them until
stage B7 part 2 -- `ownRaftPhys γ.reCfg` and `ownRaftGhost` -- for the proofs that are about
the static mode only (a shrinking `ApplyConfChange`, `node.go`'s loop). -/

theorem ownRawNode_static_open (γ : RaftNames) (rs : RNState) {gc : CCState} (Hm : rs.mode = .static)
    (fp : List EntryM) (ds : DecMap) (cf : CfgM) (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) cf cf.voters r id s -∗
      ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s -∗
      ownRaftPhys γ.reCfg r id s ∗ ownRaftGhost γ id (toPState s) ∗
      -- (D19p, 2026-10-18) the tracker within the tracked bound
      ⌜TrackedOk γ (CfgM.simple γ.reCfg (domSet s.progress \ γ.reCfg)) id⌝ ∗
      -- (2026-10-19, D21 M3)
      ⌜NsLink γ s⌝ ∗
      -- (D22 S-b′3) the storage's certificate link
      certLink γ s.gh.sn ∗
      -- (raft-final phase 2) the leader witness and the transfer records' witnesses
      leadW γ id (toPState s) ∗ xfW γ s := by
  iintro Hphys Hghost
  rw [Hm]
  simp only [RNMode.toG, ownStepGhost, ghostRest, ghostRestM, GMode.isDyn]
  icases Hghost with ⟨Hghost, %Hnl, %HC, #Hcl, #Hlw, #Hxw⟩
  icases ownRaftPhysC_toPhys cf r id s HC.1.2.1 $$ Hphys with ⟨Hphys, %Hlrn⟩
  rw [HC.1.1] at Hlrn ⊢
  iframe Hphys Hghost
  isplitr
  · ipureintro
    exact TrackedOk.of_eq (by rw [CfgM.voters_simple, CfgStatic.voters HC.1])
      (by rw [Hlrn]; rfl) HC.2
  iframe Hcl Hlw Hxw
  ipureintro; exact Hnl

theorem ownRawNode_intro_static (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (s : NState) (ps : PState) (rnv : RawNode) (sv : SoftState) (hprev : HardStateM)
    (steps : List Loc)
    (Hm : rs.mode = .static)
    (Hrel : NStateRel s ps) (Hin : id ∈ γ.reCfg) (Hasync : rnv.asyncStorageWrites' = false)
    (Hdlen : rs.delivered.length = (uint.Z s.logst.applying).toNat)
    (Hunp : rs.unpersisted = s.logst.unpersisted)
    (Hsnap : rs.psnap = false ∧ rs.slent = none → s.logst.snap = none)
    (Hstok : StepsOk s rs.steps)
    (Htrm : rs.term = s.term) (Hstor : rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn)
    {fp : List EntryM} (Hpvoff : RNPv rs fp s) (Hrs_out : rs.outlb = s.gh.outlb)
    (Hrs_unst : rs.unst = s.gh.unst) (Hrs_clb : uint.Z rs.clb ≤ uint.Z s.logst.committed)
    (Hrnfl : RNFl rs s) (Hloan : LoanOk rs s) (Hsdt : SdtTie rs s)
    (Hrole : rs.role = sv.RaftState') (Hphs : PhsOk rs s)
    -- (D19p, 2026-10-18) the tracker within the ghost state's tracked bound
    (Htrk : TrackedOk γ (CfgM.simple γ.reCfg (domSet s.progress \ γ.reCfg)) id)
    -- (2026-10-19, D21 M3) the no-snapshot mode only with a bootstrap log
    (Hnl : NsLink γ s)
    (Hgtr : s.gh.tr = γ.reTrace := by tr_keep) (Hglq : s.gh.lq = [] := by tr_keep)
    (Hntr : γ.reTrace = none := by assumption) :
    ⊢ rawNodeOwn rn rnv -∗ ownRaftPhys γ.reCfg rnv.raft' id s -∗
      ownRaftGhost (GF := GF) γ id ps -∗ sdrOk rnv.raft' rs.mode -∗
      rnv.prevSoftSt' ↦□ sv -∗ prevHS γ rnv.prevHardSt' hprev rs.phs -∗ rnv.stepsOnAdvance' ↦* steps -∗
      ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) -∗
      lentPend rs.slent (pendList γ id rs.bw steps rs.steps) -∗
      isCommitted γ rs.delivered -∗
      ackInv γ rs s -∗
      loanCom γ rs.slent -∗
      -- (D22 S-b′3) the storage's certificate link
      certLink γ s.gh.sn -∗
      -- (2026-10-26, D22 J2) the pending snapshot's receiver-local fact
      snapLocOk γ id s.logst.snap -∗
      restoredSnapHistory γ id s.logst.ksn -∗
      restoreLedger γ id rs.sn s -∗
      -- (raft-final phase 2) the leader witness and the transfer records' witnesses
      leadW γ id (toPState s) -∗ xfW γ s -∗
      -- (2026-11-01, durability stage I fix G2) the durable state's tie
      durTie γ id rs s -∗
      -- (2026-11-30, T2 step 2b) the view of the last cut state
      cview γ id CrashNames.d (1 : Qp).half rs.dur -∗
      ownRawNode γ rn id rs := by
  iintro Hrn Hphys Hghost #Hsdrf #Hsoft #Hhard Hsteps Hcap Hpend #Hdeliv #Hstrecs #Hloanc #Hcl #Hsloc #Hhist Hledger #Hlw #Hxw #Hdur Hdd
  obtain ⟨rfl, Hwf⟩ := Hrel
  ihave %Hst := ownRaftGhost_static γ id _ $$ Hghost
  ihave Hphys := ownRaftPhys_toC' $$ Hphys
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, rs.cfg, [], ∅⟩)
      (CfgM.simple γ.reCfg (domSet s.progress \ γ.reCfg)) id s $$ [Hghost]
  · rw [Hm]
    simp only [RNMode.toG, ownStepGhost, ghostRest, ghostRestM, GMode.isDyn]
    iframe Hghost Hcl Hlw Hxw
    ipureintro; exact ⟨Hnl, CfgStatic.simple γ _ Hst, Htrk⟩
  iapply ownRawNode_intro γ rn id rs s _ [] rnv sv hprev steps Hwf (fun _ => Hin) Hasync Hdlen
    Hunp Hsnap Hstok Htrm Hstor (Hpvoff.static_fp Hm) Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs (Hcftie := fun h => by rw [Hm] at h; cases h)
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hcap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hdd

/-- The mode is the ghost state's (2026-10-14, stage B7 part 2): static exactly when `γ` is. -/
theorem ownRawNode_mode (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗
      ⌜(rs.mode = .static ↔ γ.reDyn = none)⌝ ∗ ownRawNode γ rn id rs := by
  iintro H
  iNamed H
  iunfold ownStepGhost at Hghost
  icases Hghost with ⟨Hg, Hr⟩
  ihave %Hm := ownRaftGhost_mode γ id (toPState s) (md := (rs.mode.toG _).isDyn) $$ Hg
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s $$ [Hg Hr]
  · iunfold ownStepGhost; iframe Hg Hr
  isplitr
  · ipureintro
    rw [RNMode.toG_isDyn] at Hm
    cases hm : rs.mode with
    | static => rw [hm] at Hm; simp [RNMode.isDyn] at Hm; simp [Hm]
    | dyn dec c0 h0 _ => rw [hm] at Hm; simp [RNMode.isDyn] at Hm; simp [Option.isSome_iff_ne_none.1 Hm]
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- (2026-11-12, trace-check implementation step 3) **At a traced node the log starts at index `1`**
(`TrNoSnap`: a compaction is a contradiction), under an update. -/
theorem trNoSnap_prev0 (tr : Option GName) (ls : LogState) (h : tr ≠ none) :
    TrNoSnap (GF := GF) tr ls ⊢ |={⊤}=> ⌜uint.Z ls.prev.index' = 0⌝ := by
  iintro #H
  by_cases h0 : uint.Z ls.prev.index' = 0
  · imodintro; ipureintro; exact h0
  · ihave Hf := trNoSnap_traced tr ls h $$ H
    imod Hf $$ [] with %Hf
    · ileft; ipureintro; exact h0
    exact Hf.elim

/-- (2026-11-12, trace-check implementation step 3) **The log, from index `1`, starts with the
bootstrap log** (`ownLogGhost_boot`: the full log does; with nothing compacted, the full log is the
log). -/
theorem ownStepGhost_bootPrefix (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ⌜uint.Z s.logst.prev.index' = 0 → γ.reBoot <+: s.logst.sents ++ s.logst.uents⌝ ∗
        ownStepGhost γ md c id s := by
  apply persistent_entails_right
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, -⟩
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_boot γ id (toPState s) kl $$ Hlg with ⟨-, %fp, %Hx, -⟩
  ipureintro
  intro h0
  obtain ⟨⟨hlen, -⟩, hpre⟩ := Hx
  have hfp : fp = [] := by
    apply List.eq_nil_of_length_eq_zero
    have : uint.Z (toPState s).base.index' = 0 := h0
    omega
  subst hfp
  simpa [toPState] using hpre

/-- (2026-12-04, raft boot-pending session bp5) **The full log starts with the bootstrap log**
(`ownLogGhost_boot`), with the full prefix below the log's boundary named. -/
theorem ownStepGhost_bootFull (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ⌜∃ fp : List EntryM, (fp.length : Int) = uint.Z s.logst.prev.index' ∧
        γ.reBoot <+: fp ++ (s.logst.sents ++ s.logst.uents)⌝ ∗ ownStepGhost γ md c id s := by
  apply persistent_entails_right
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, -⟩
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_boot γ id (toPState s) kl $$ Hlg with ⟨-, %fp, %Hx, -⟩
  ipureintro
  obtain ⟨⟨hlen, -⟩, hpre⟩ := Hx
  exact ⟨fp, by simpa [toPState] using hlen, by simpa [toPState] using hpre⟩

/-- (2026-12-04, raft boot-pending session bp5) **A boot-pending follower, from the log**: a follower
whose `applied` is at most `ca`, short of the bootstrap log, which is committed and all conf entries,
has a committed conf entry not applied (the bootstrap log's at `ca`), or a snapshot pending. -/
theorem ownRawNode_bootUnap (γ : RaftNames) (md : GMode) (c : CfgM) {V : GSet w64} (r : Loc) (id : w64)
    (s : NState) (ca : Nat) (hap : uint.nat s.logst.applied ≤ ca)
    (hlt : ca < γ.reBoot.length) (hcm : γ.reBoot.length ≤ uint.nat s.logst.committed)
    (hconf : ∀ e ∈ γ.reBoot, IsConfEnt e) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownStepGhost γ md c id s -∗
      ⌜(∃ e ∈ unappliedEnts s.logst, IsConfEnt e) ∨ s.logst.snap ≠ none⌝ ∗ ownRaftPhysCV c V r id s ∗
        ownStepGhost γ md c id s := by
  iintro Hphys Hghost
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hback⟩
  icases ownRaftLog_committed _ _ $$ Hlog with ⟨%Hcm, Hlog⟩
  icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hnw, Hlog⟩
  ihave Hphys := Hback $$ Hlog
  icases ownStepGhost_bootFull γ md c id s $$ Hghost with ⟨%Hx, Hghost⟩
  iframe Hphys Hghost
  ipureintro
  obtain ⟨fp, hlen, tl, htl⟩ := Hx
  by_cases hsn : s.logst.snap = none
  · refine .inl ?_
    apply Classical.byContradiction
    intro hno
    have hnc := noConfIn_of_unapplied s.logst fp hlen (Hcm.2 hsn) Hcm.1.2.1
      (by have := Hcm.1.2.2; omega) hno
    have he : (fp ++ (s.logst.sents ++ s.logst.uents))[ca]? = some γ.reBoot[ca] := by
      rw [← htl, List.getElem?_append_left hlt]; exact List.getElem?_eq_getElem hlt
    exact hnc ca _ hap (by omega) he (hconf _ (List.getElem_mem hlt))
  · exact .inr hsn

theorem ownRawNode_bootFol (γ : RaftNames) (md : GMode) (c : CfgM) {V : GSet w64} (r : Loc) (id : w64)
    (s : NState) (ca : Nat) (hf : s.role = .follower) (hap : uint.nat s.logst.applied ≤ ca)
    (hlt : ca < γ.reBoot.length) (hcm : γ.reBoot.length ≤ uint.nat s.logst.committed)
    (hconf : ∀ e ∈ γ.reBoot, IsConfEnt e) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownStepGhost γ md c id s -∗
      ⌜BootFol s⌝ ∗ ownRaftPhysCV c V r id s ∗ ownStepGhost γ md c id s := by
  iintro Hphys Hghost
  icases ownRawNode_bootUnap γ md c r id s ca hap hlt hcm hconf $$ Hphys Hghost with ⟨%Hu, Hphys, Hghost⟩
  iframe Hphys Hghost
  ipureintro
  exact ⟨hf, Hu⟩

/-- (session bp5) **`BootPendR` at a step's end**, from the ghost state and the struct there: the
tracked facts (a follower, the configuration index short of the bootstrap log, which is committed and
all conf entries) give `applied` at most the index (`ownStepGhost_applied_capplied`) and a boot-pending
follower (`ownRawNode_bootFol`). -/
theorem ownRawNode_bootPendR (γ : RaftNames) (rs : RNState) (gc : CCState) (fp : List EntryM)
    (ds : DecMap) (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState)
    (h : rs.mode.isDyn = true → rs.bpend = true → s.role = .follower ∧
      rs.capplied < γ.reBoot.length ∧ γ.reBoot.length ≤ uint.nat s.logst.committed ∧
      ∀ e ∈ γ.reBoot, IsConfEnt e) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s -∗
      ⌜rs.mode.isDyn = true → rs.bpend = true → BootPendR γ rs s⌝ ∗ ownRaftPhysCV c V r id s ∗
        ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s := by
  iintro Hphys Hghost
  icases ownStepGhost_applied_capplied γ rs.mode rs.capplied gc fp ds c id s $$ Hghost with ⟨%Hapc, Hghost⟩
  cases hd : rs.mode.isDyn
  · iframe Hphys Hghost; ipureintro; intro h'; cases h'
  cases hb : rs.bpend
  · iframe Hphys Hghost; ipureintro; intro _ h'; cases h'
  obtain ⟨hf, hlt, hcm, hconf⟩ := h hd hb
  icases ownRawNode_bootFol γ _ c r id s rs.capplied hf (Hapc hd) hlt hcm hconf $$ Hphys Hghost
    with ⟨%Hbf, Hphys, Hghost⟩
  iframe Hphys Hghost
  ipureintro
  intro _ _
  exact ⟨Hapc hd, hlt, hcm, hconf, Hbf⟩

/-- (session bp6) `ownRawNode_bootPendR` after a tick: a non-follower at the end only by `hup`'s
campaign (`TickStep`'s role clause), which the end state's unapplied conf entry or pending snapshot
refutes (`ownRawNode_bootUnap`), so the node is still a follower. -/
theorem ownRawNode_bootPendR_hup (γ : RaftNames) (rs : RNState) (gc : CCState) (fp : List EntryM)
    (ds : DecMap) (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState)
    (h : rs.mode.isDyn = true → rs.bpend = true → (s.role ≠ .follower → ∃ s0 : NState, HupFact s0 s) ∧
      rs.capplied < γ.reBoot.length ∧ γ.reBoot.length ≤ uint.nat s.logst.committed ∧
      ∀ e ∈ γ.reBoot, IsConfEnt e) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s -∗
      ⌜rs.mode.isDyn = true → rs.bpend = true → BootPendR γ rs s⌝ ∗ ownRaftPhysCV c V r id s ∗
        ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s := by
  iintro Hphys Hghost
  icases ownStepGhost_applied_capplied γ rs.mode rs.capplied gc fp ds c id s $$ Hghost with ⟨%Hapc, Hghost⟩
  cases hd : rs.mode.isDyn
  · iframe Hphys Hghost; ipureintro; intro h'; cases h'
  cases hb : rs.bpend
  · iframe Hphys Hghost; ipureintro; intro _ h'; cases h'
  obtain ⟨hr, hlt, hcm, hconf⟩ := h hd hb
  icases ownRawNode_bootUnap γ _ c r id s rs.capplied (Hapc hd) hlt hcm hconf $$ Hphys Hghost
    with ⟨%Hu, Hphys, Hghost⟩
  iframe Hphys Hghost
  ipureintro
  intro _ _
  have hf : s.role = .follower := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨s0, hl, hsn, hcu, -⟩ := hr hne
    rcases Hu with hu | hs
    · exact hcu (.inl (by rw [← hl]; exact hu))
    · exact hs (by rw [hl]; exact hsn)
  exact ⟨Hapc hd, hlt, hcm, hconf, hf, Hu⟩

/-- (session bp6) The tracked facts for `ownRawNode_bootPendR_hup` after a tick (`TickStep`'s role
clause, from a boot-pending follower). -/
theorem BootPendR.tick_step {γ : RaftNames} {rs rs' : RNState} {s s' : NState}
    (h : BootPendR γ rs s) (hca : rs'.capplied = rs.capplied)
    (hru : s'.role ≠ .follower → s.role = .follower → ∃ s0 : NState, HupFact s0 s')
    (hcm : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed) :
    (s'.role ≠ .follower → ∃ s0 : NState, HupFact s0 s') ∧ rs'.capplied < γ.reBoot.length ∧
      γ.reBoot.length ≤ uint.nat s'.logst.committed ∧ ∀ e ∈ γ.reBoot, IsConfEnt e := by
  obtain ⟨-, h2, h3, h4, hf, -⟩ := h
  refine ⟨fun hne => hru hne hf, hca ▸ h2, ?_, h4⟩
  have := uint_nat_eq s.logst.committed; have := uint_nat_eq s'.logst.committed; omega

/-- (session bp5) The tracked facts of `BootPendR` after a step that keeps the configuration index:
a follower stays one (`RoleUp`: it leaves the role only by `hup`, which a boot-pending follower's
unapplied conf entry or pending snapshot refutes), and the commit index does not go down. -/
theorem BootPendR.pre_step {γ : RaftNames} {rs rs' : RNState} {s s' : NState} {m : MessageM}
    (h : BootPendR γ rs s) (hca : rs'.capplied = rs.capplied) (hru : RoleUp m s s')
    (hcm : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed) :
    s'.role = .follower ∧ rs'.capplied < γ.reBoot.length ∧
      γ.reBoot.length ≤ uint.nat s'.logst.committed ∧ ∀ e ∈ γ.reBoot, IsConfEnt e := by
  obtain ⟨-, h2, h3, h4, hf, hbf⟩ := h
  refine ⟨?_, hca ▸ h2, ?_, h4⟩
  · apply Classical.byContradiction
    intro hne
    obtain ⟨-, hh⟩ := hru hne hf
    obtain ⟨-, hsn, hcu, -⟩ := hh
    rcases hbf with hbf | hbf
    · exact hcu (.inl hbf)
    · exact hbf hsn
  · have := uint_nat_eq s.logst.committed; have := uint_nat_eq s'.logst.committed; omega

/-- (session bp6) `BootPendR.pre_step` for a step that keeps the role (`LocalFrame`). -/
theorem BootPendR.local_step {γ : RaftNames} {rs rs' : RNState} {s s' : NState}
    (h : BootPendR γ rs s) (hca : rs'.capplied = rs.capplied) (hr : s'.role = s.role)
    (hcm : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed) :
    s'.role = .follower ∧ rs'.capplied < γ.reBoot.length ∧
      γ.reBoot.length ≤ uint.nat s'.logst.committed ∧ ∀ e ∈ γ.reBoot, IsConfEnt e := by
  obtain ⟨-, h2, h3, h4, hf, -⟩ := h
  refine ⟨hr.trans hf, hca ▸ h2, ?_, h4⟩
  have := uint_nat_eq s.logst.committed; have := uint_nat_eq s'.logst.committed; omega

/-- (2026-11-01, J8b) **The commit index is past the bootstrap log** (`ownLogGhost`'s `%Hboot`):
what makes a restored snapshot's index past it (`snapLocOk`). 2026-11-26 (#33 parity B1): at a
traced node only (its trace field the cluster's, `NsLink`). -/
theorem ownStepGhost_bootCommit (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ⌜s.gh.tr.isSome → (γ.reBoot.length : Int) ≤ uint.Z s.logst.committed⌝ ∗
        ownStepGhost γ md c id s := by
  apply persistent_entails_right
  iintro H
  icases ownStepGhost_nsLink γ md c id s $$ H with ⟨%Hnl, H⟩
  iunfold ownStepGhost at H
  icases H with ⟨Hg, -⟩
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_boot γ id (toPState s) kl $$ Hlg with ⟨%Hx, -⟩
  ipureintro
  intro h
  exact Hx.1 (by rw [← Hnl.2.1]; exact Option.isSome_iff_ne_none.mp h)

/-- (2026-11-26, #33 parity B1) **Past the commit index and up to the bootstrap log's end, the log
has the boot entries' terms** (`ownLogGhost`'s `%Hboot`: the full log starts with the bootstrap
log; the commit index is past the log's boundary). With `isMessage_snap_bootTerm`, what puts a
restored snapshot (past the commit index, of an entry the log does not have) past the bootstrap
log (`snapLocOk`) in an untraced cluster, where the commit index need not be. -/
theorem ownStepGhost_bootTerms (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ⌜∀ i : w64, uint.Z s.logst.committed < uint.Z i → uint.Z i ≤ γ.reBoot.length →
        plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) i =
          plogTermAt base0 γ.reBoot i⌝ ∗
        ownStepGhost γ md c id s := by
  apply persistent_entails_right
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, -⟩
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  icases bootIn_off γ id (toPState s) _ rfl $$ Hboot with %Hboot
  ipureintro
  intro i Hci Hib
  have Hbl : uint.Z (toPState s).base.index' ≤ uint.Z (toPState s).commit := Hlog_ok.2.1
  obtain ⟨t, Ht⟩ := Hboot.1
  have Hfull' := full_term_at (toPState s).base fp (toPState s).log i Hfull.1
    (by show uint.Z s.logst.prev.index' ≤ uint.Z i
        have : uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed := Hbl
        omega)
  show plogTermAt (toPState s).base (toPState s).log i = _
  rw [← Hfull', ← Ht]
  apply plogTermAt_app_l
  unfold plogLastIndexZ; rw [base0_index]; omega

/-- (2026-10-17) In a cluster started from a bootstrap log (`StartNode`: `γ.reBoot ≠ []`) every
node is past term `0` (`ownLogGhost_boot`): a pre-vote request rejected at a node's own term
(`Term: r.Term`) is never of term `0`, which `send` refuses. -/
theorem ownStepGhost_boot_term (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (P : Prop) (Hb : P → γ.reBoot ≠ []) :
    ownStepGhost (GF := GF) γ md c id s ⊢ ⌜P → 1 ≤ uint.Z s.term⌝ ∗ ownStepGhost γ md c id s := by
  apply persistent_entails_right
  iintro H
  by_cases hP : P
  · iunfold ownStepGhost at H
    icases H with ⟨Hg, -⟩
    iunfold ownRaftGhost at Hg
    icases Hg with ⟨%γv, %voted, %kl, H⟩
    iNamed H
    icases ownLogGhost_boot γ id (toPState s) kl $$ Hlg with ⟨%Hx, -⟩
    ipureintro
    exact fun _ => Hx.2 (Hb hP)
  · ipureintro; exact fun h => absurd h hP

/-- (2026-10-29, stage U4) **At term `0` a node's log is empty** (`ownLogGhost_term0`), in every
cluster: what `NetMsgOk.raftStep` needs of a pre-vote request at term `0`, which is granted
(`plogUpToDate_base0`; a rejection would be sent at term `0`, which `send` refuses). Replaces
`ownStepGhost_boot_term`'s use there, which needed a bootstrap log. -/
theorem ownStepGhost_term0 (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ⌜s.term = W64 0 → plogLast s.logst.prev (s.logst.sents ++ s.logst.uents) = base0⌝ ∗
      ownStepGhost γ md c id s := by
  apply persistent_entails_right
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, -⟩
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_term0 γ id (toPState s) kl $$ Hlg with %H
  ipureintro; exact H

/-- (2026-10-19, D21 M3) In the cluster's no-snapshot mode the outbox holds no `MsgSnap`: the
node's mode is the cluster's (`NsLink`) and its outbox has none in the mode (`LogNsOk`). -/
theorem ownRaftPhysC_nsOut (γ : RaftNames) (md : GMode) (c : CfgM) {V : GSet w64} (r : Loc)
    (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownStepGhost γ md c id s -∗
      ⌜γ.reNoSnap = true → ∀ x ∈ s.outbox, x.ty ≠ .snap⌝ ∗ ownRaftPhysCV c V r id s ∗
        ownStepGhost γ md c id s := by
  iintro Hphys Hghost
  icases ownRaftPhysC_sn c r id s $$ Hphys with ⟨%Hsn, Hphys⟩
  icases ownStepGhost_nsLink γ md c id s $$ Hghost with ⟨%Hnl, Hghost⟩
  iframe Hphys Hghost
  ipureintro
  intro h
  have Hnl1 := Hnl.1
  rw [h] at Hnl1
  exact (Hsn.1 Hnl1).2.2.2

/-- (2026-10-20, D22 S-c) A node with nothing committed is of a cluster with no bootstrap log
(`ownLogGhost_boot`), so not in the no-transfer mode (`RaftNames.reNoXfer_ok`): what
`RestartNode`'s fresh node is. 2026-11-26 (#33 parity B1): in a traced cluster (a
bootstrapped node may start at commit `0`). -/
theorem ownRaftGhost_noXfer_of_commit (γ : RaftNames) (id : w64) (ps : PState) {md : Bool}
    (Hc : uint.Z ps.commit = 0) (Htr : γ.reTrace ≠ none) :
    ownRaftGhost (GF := GF) γ id ps md ⊢ ⌜γ.reNoXfer = false⌝ ∗ ownRaftGhost γ id ps md := by
  apply persistent_entails_right
  iintro H
  iunfold ownRaftGhost at H
  icases H with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_boot γ id ps kl $$ Hlg with ⟨%Hx, -⟩
  ipureintro
  cases h : γ.reNoXfer
  · rfl
  · exfalso
    have Hne := RaftNames.noXfer_boot h
    have := List.length_pos_iff.mpr Hne
    have := Hx.1 Htr
    omega

/-- (2026-10-19, D21 M3) A node with nothing committed is of a cluster with no bootstrap log
(`ownLogGhost_boot`), so not in the no-snapshot mode: what `RestartNode`'s fresh node is. 2026-11-26 (#33 parity B1): in a traced cluster (a
bootstrapped node may start at commit `0`). -/
theorem ownRaftGhost_noSnap_of_commit (γ : RaftNames) (id : w64) (ps : PState) {md : Bool}
    (Hc : uint.Z ps.commit = 0) (Htr : γ.reTrace ≠ none) :
    ownRaftGhost (GF := GF) γ id ps md ⊢ ⌜γ.reNoSnap = false⌝ ∗ ownRaftGhost γ id ps md := by
  apply persistent_entails_right
  iintro H
  iunfold ownRaftGhost at H
  icases H with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_boot γ id ps kl $$ Hlg with ⟨%Hx, -⟩
  ipureintro
  cases h : γ.reNoSnap
  · rfl
  · exfalso
    have Hne := RaftNames.noSnap_boot h
    have := List.length_pos_iff.mpr Hne
    have := Hx.1 Htr
    omega

/-- (2026-10-17) The term ceiling raised on the static-mode physical state (to close a node opened
at a later term: `Bootstrap`'s, `RestartNode`'s). -/
theorem ownRaftPhys_raise_tc (cfg : GSet w64) (r : Loc) (id : w64) (s : NState) (tc : w64)
    (Hle : uint.Z s.gh.tc ≤ uint.Z tc) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ownRaftPhys cfg r id { s with gh := { s.gh with tc := tc } } := by
  iintro H
  ihave H := ownRaftPhys_toC' $$ H
  ihave H := ownRaftPhysC_raise_tc (c := CfgM.simple cfg (domSet s.progress \ cfg)) r id s tc Hle $$ H
  iapply ownRaftPhysC_toS
  iexact H

/-- (auth-lease S4, 2026-11-16, L-r5) **The no-snapshot mode set to `b`** on the static-mode physical
state of a node outside it (`Bootstrap`'s: the cluster's mode, `NsLink`): at `true`, with the
storage's cap (`storCapF`) and the mode's facts of the log (`LogNsOk`). -/
theorem ownRaftPhys_set_ns (cfg : GSet w64) (r : Loc) (id : w64) (s : NState) (b : Bool)
    (Hns0 : s.gh.ns = false)
    (Hb : b = true → s.role ≠ .leader ∧ s.logst.snap = none ∧ uint.Z s.logst.prev.index' ≤ 1 ∧
      1 ≤ uint.Z s.logst.committed ∧ ∀ m ∈ s.outbox, m.ty ≠ .snap) :
    ⊢ (⌜b = false⌝ ∨ storCapF (GF := GF) s.logst.storage 1) -∗ ownRaftPhys cfg r id s -∗
      ownRaftPhys cfg r id { s with gh := { s.gh with ns := b } } := by
  cases b with
  | false =>
    have e : ({ s with gh := { s.gh with ns := false } } : NState) = s := by
      rw [show (false : Bool) = s.gh.ns from Hns0.symm]
    rw [e]
    iintro _ H
    iexact H
  | true =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := Hb rfl
    iintro (%h | #Hcap) H
    · cases h
    ihave H := ownRaftPhys_toC' $$ H
    ihave H := ownRaftPhysC_set_ns (c := CfgM.simple cfg (domSet s.progress \ cfg))
      (V := (CfgM.simple cfg (domSet s.progress \ cfg)).voters) r id s h1 h2 h3 h4 h5 $$ Hcap H
    iapply ownRaftPhysC_toS
    iexact H

/-- (2026-10-17) The term ceiling raised: a ghost step the client takes, with the budget for the
new ceiling, before a step that may queue messages of a later term (a received pre-vote request's,
a pre-campaign's, a transfer's campaign). -/
theorem ownRawNode_raise_tc (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (tc : w64)
    (Hle : uint.Z rs.tc ≤ uint.Z tc) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗ ownRawNode γ rn id { rs with tc := tc } := by
  iintro H
  iNamed H
  have Hle' : uint.Z s.gh.tc ≤ uint.Z tc := by rw [← Hpvoff.2.1]; exact Hle
  ihave Hphys := ownRaftPhysC_raise_tc cf _ id s tc Hle' $$ Hphys
  ihave Hghost := ownStepGhost_congr γ _ cf id (s := s)
    (s' := { s with gh := { s.gh with tc := tc } }) rfl rfl rfl rfl $$ Hghost
  obtain ⟨H1, -, H3, H4, H5⟩ := Hpvoff
  iapply ownRawNode_intro_tr γ rn id { rs with tc := tc } { s with gh := { s.gh with tc := tc } } cf fp
    rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    (stepsOk_mono s _ _ rfl ⟨rfl, rfl⟩ (Int.le_refl _) rfl Hle' Hstok) Htrm Hstor
    ⟨H1, rfl, Int.le_trans H3 Hle', fun h => Int.le_trans (H4 h) Hle', H5⟩ Hrs_out Hrs_unst Hrs_clb Hrnfl
    ⟨Hloan.1, Hloan.2.1, Hloan.2.2.1, Hloan.2.2.2⟩
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist [Hledger] [Hdur] [Hrntr] Hdd
  · unfold restoreLedger restoreClock queuedRestoreTerms localInstallations; iexact Hledger
  · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) $$ Hdur
  · iapply rnTrace_congr γ _ id cf (s := s) (s' := { s with gh := { s.gh with tc := tc } }) rfl rfl rfl rfl rfl $$ Hrntr

/-- (2026-10-17) The term is within the ceiling. -/
theorem ownRawNode_term_tc (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗
      ⌜uint.Z rs.term ≤ uint.Z rs.tc⌝ ∗ ownRawNode γ rn id rs := by
  iintro H
  iNamed H
  isplitr
  · ipureintro; rw [Htrm, Hpvoff.2.1]; exact Hpvoff.2.2.1
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- The storage handshake, at the RawNode (2026-10-10; until then `ownRawNode_persist`,
which lent the client the storage itself): the receipt of the application's append of
the entries the last `Ready` handed out (`appendReceipt`, for the node's storage) is
absorbed into the log's storage (`ownRaftLog_absorb`); afterwards nothing is
unpersisted. The right to append came with the `Ready` (`appendRight`); in between the
node may be stepped, ticked, or asked to propose or campaign, while the application
appends on its own. -/
theorem ownRawNode_appended (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    -- (D22 S-d3a) no snapshot lent: a lent storage comes back with `Advance` (`snapReceipt`)
    (Hsl : rs.slent = none) (a : List EntryM)
    -- (U8 v2) the batch's frozen prefix `a` within the committed log handed out
    (Ha : a ≠ [] → ∀ e0, rs.unpersisted.head? = some e0 →
      uint.nat e0.Index' - 1 + a.length ≤ rs.delivered.length) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗ appendReceipt rs.storage rs.unpersisted a ==∗
      ownRawNode γ rn id { rs with unpersisted := [] } := by
  iintro H Htok
  iNamed H
  ihave Htok : appendReceipt s.logst.storage s.logst.unpersisted a $$ [Htok]
  · rw [← Hstor.1, ← Hunp]; iexact Htok
  icases ownRaftPhysC_log_at cf rnv.raft' id s $$ Hphys with ⟨Hlog, %Hgh0, Hlback⟩
  imod ownRaftLog_absorb s.log s.logst a (fun hne e0 he => by
      have := Ha hne e0 (by rw [Hunp]; exact he); rw [Hdlen] at this
      have := uint_Z_nonneg s.logst.applying
      have : uint.nat s.logst.applying = (uint.Z s.logst.applying).toNat := rfl
      omega) $$ Hlog Htok with Hlog
  ihave Hphys := Hlback $$ %_ Hlog %(LogGhOk.of_fields Hgh0 rfl rfl rfl rfl rfl)
    %(fun _ => logLast_le_of_fields rfl rfl rfl)
    %(fun _ _ => TermsKept.of_eq rfl rfl)
  ihave Hghost := ownStepGhost_congr γ _ cf id (s := s)
    (s' := { s with logst := { s.logst with unpersisted := [] } }) rfl rfl rfl rfl $$ Hghost
  imodintro
  iapply ownRawNode_intro_tr γ rn id { rs with unpersisted := [] }
    { s with logst := { s.logst with unpersisted := [] } } cf fp rnv sv hprev steps Hwf Hin Hasync
    Hdlen rfl Hsnap
    (stepsOk_mono s _ rs.steps rfl ⟨rfl, rfl⟩ (Int.le_refl _) rfl (Int.le_refl _) Hstok)
    Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl
    ⟨Hloan.1, Hloan.2.1, (fun l (h : rs.slent = some l) => by rw [Hsl] at h; cases h),
        Hloan.2.2.2⟩
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist [Hledger] [Hdur] [Hrntr] Hdd
  · unfold restoreLedger restoreClock queuedRestoreTerms localInstallations; iexact Hledger
  · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) $$ Hdur
  · iapply rnTrace_congr γ _ id cf (s := s) (s' := { s with logst := { s.logst with unpersisted := [] } }) rfl rfl rfl rfl rfl $$ Hrntr

/-- (2026-10-28, stage U4a) `delivered`'s terms after the log's boundary are the log's, up to
`applying` (`logTermsTo`): both are prefixes of the global committed log (`isCommitted_agree`), the
log's committed prefix after its full prefix of the boundary's length. -/
theorem ownStepGhost_dlv_terms (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (D : List EntryM) (HD : (D.length : Int) = uint.Z s.logst.applying)
    (Hac : uint.Z s.logst.applying ≤ uint.Z s.logst.committed) :
    ⊢ isCommitted (GF := GF) γ D -∗ ownStepGhost γ md c id s -∗
      ⌜∀ k t, (logTermsTo s.logst)[k]? = some t →
        (D.map (·.Term'))[uint.nat s.logst.prev.index' + k]? = some t⌝ ∗
      ownStepGhost γ md c id s := by
  iintro #HD' H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hr⟩
  icases ownRaftGhost_committed γ id (toPState s) $$ Hg with ⟨%fp, %Hf, #Hc⟩
  icases isCommitted_agree γ _ _ $$ HD' Hc with %Hag
  isplitr
  · ipureintro
    intro k t Ht
    have Hfl : (fp.length : Int) = uint.Z s.logst.prev.index' := Hf.1
    have HL : (toPState s).log = s.logst.sents ++ s.logst.uents := rfl
    have HC : (toPState s).commit = s.logst.committed := rfl
    rw [HL, HC] at Hag
    unfold logTermsTo at Ht
    rw [List.getElem?_map] at Ht
    obtain ⟨e, He, rfl⟩ := Option.map_eq_some_iff.1 Ht
    have hk := (List.getElem?_eq_some_iff.1 He).1
    rw [List.length_take] at hk
    rw [List.getElem?_take_of_lt (by omega)] at He
    have He2 : (fp ++ (s.logst.sents ++ s.logst.uents))[fp.length + k]? = some e := by
      rw [List.getElem?_append_right (by omega)]; simpa using He
    have Hn : uint.nat s.logst.prev.index' = fp.length := by
      have := uint_nat_eq s.logst.prev.index'; omega
    have hlt : fp.length + k < D.length := by
      have := uint_nat_eq s.logst.applying; have := uint_nat_eq s.logst.prev.index'; omega
    have HX : ((fp ++ (s.logst.sents ++ s.logst.uents)).take
        (uint.Z s.logst.committed).toNat)[fp.length + k]? = some e := by
      rw [List.getElem?_take_of_lt (by omega)]; exact He2
    have HDe : D[fp.length + k]? = some e := by
      rcases Hag with h | h
      · obtain ⟨u, hu⟩ := h
        rw [← hu, List.getElem?_append_left hlt] at HX; exact HX
      · obtain ⟨u, hu⟩ := h
        rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 HX).1]; exact HX
    rw [List.getElem?_map, Hn, HDe]; rfl
  iunfold ownStepGhost
  isplitl [Hg]
  · iexact Hg
  · iexact Hr

/-- (U8 v2, 2026-10-29) **A committed prefix `D` and the log agree** after the log's boundary, up to
`D`'s length (at most `committed`): both are prefixes of the global committed log
(`isCommitted_agree`), the log's committed prefix after its full prefix of the boundary's length.
(`ownStepGhost_dlv_terms`, for whole entries and any committed length.) What the `Ready`'s frozen
committed entries and the terms it certifies are read from. -/
theorem ownStepGhost_cmt_ents (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (D : List EntryM) (HD : (D.length : Int) ≤ uint.Z s.logst.committed) :
    ⊢ isCommitted (GF := GF) γ D -∗ ownStepGhost γ md c id s -∗
      ⌜∀ k e, (s.logst.sents ++ s.logst.uents)[k]? = some e →
        uint.nat s.logst.prev.index' + k < D.length →
        D[uint.nat s.logst.prev.index' + k]? = some e⌝ ∗
      ownStepGhost γ md c id s := by
  iintro #HD' H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hr⟩
  icases ownRaftGhost_committed γ id (toPState s) $$ Hg with ⟨%fp, %Hf, #Hc⟩
  icases isCommitted_agree γ _ _ $$ HD' Hc with %Hag
  isplitr
  · ipureintro
    intro k e He hlt
    have Hfl : (fp.length : Int) = uint.Z s.logst.prev.index' := Hf.1
    have HL : (toPState s).log = s.logst.sents ++ s.logst.uents := rfl
    have HC : (toPState s).commit = s.logst.committed := rfl
    rw [HL, HC] at Hag
    have Hn : uint.nat s.logst.prev.index' = fp.length := by
      have := uint_nat_eq s.logst.prev.index'; omega
    rw [Hn] at hlt ⊢
    have He2 : (fp ++ (s.logst.sents ++ s.logst.uents))[fp.length + k]? = some e := by
      rw [List.getElem?_append_right (by omega)]; simpa using He
    have HX : ((fp ++ (s.logst.sents ++ s.logst.uents)).take
        (uint.Z s.logst.committed).toNat)[fp.length + k]? = some e := by
      rw [List.getElem?_take_of_lt (by omega)]; exact He2
    rcases Hag with h | h
    · obtain ⟨u, hu⟩ := h
      rw [← hu, List.getElem?_append_left hlt] at HX; exact HX
    · obtain ⟨u, hu⟩ := h
      rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 HX).1]; exact HX
  iunfold ownStepGhost
  isplitl [Hg]
  · iexact Hg
  · iexact Hr

/-- (D19i part 1) **Raising the floor** to `applying` -- the committed log handed out,
`delivered` -- with nothing unpersisted: the client (`node.go`, when the application's `Advance`
is handed over) gets the storage's floor witness (`storFloor`, the API's `nodeAppliedLb`), the
application's right to compact up to it, and the node is marked raised (`RNState.flw`) until
`Advance` moves `applied` there. (U8 v2, 2026-10-29: the storage's terms, `storTermsAt`, are gone.) -/
theorem ownRawNode_raise_floor (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (Hunp0 : rs.unpersisted = [])
    -- (D22 S-d3a) no snapshot lent (the storage is the application's then); since D22 S-d4 item 3
    -- a snapshot restored since the last `Ready` may be pending (`StorExtOk`)
    (Hsl : rs.slent = none) :
    ⊢ ownRawNode (GF := GF) γ rn id rs ==∗
      ownRawNode γ rn id { rs with flw := true } ∗
      ∃ x : w64, ⌜uint.Z x = (rs.delivered.length : Int)⌝ ∗ storFloor rs.sn x := by
  iintro H
  iNamed H
  icases ownRaftPhysC_log_at cf rnv.raft' id s $$ Hphys with ⟨Hlog, %Hgh0, Hlback⟩
  icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hflb, Hlog⟩
  have Hlnt : s.logst.lent = false := by rw [Hgh0.1.2.1.1, Hloan.1, Hsl]; rfl
  imod ownRaftLog_raise_floor s.log s.logst s.logst.applying ⟨Hflb.1, Int.le_refl _⟩
    (Hunp ▸ Hunp0) Hlnt $$ Hlog with ⟨Hlog, Hfw⟩
  have HDl : (rs.delivered.length : Int) = uint.Z s.logst.applying := by
    have := uint_Z_nonneg s.logst.applying; rw [Hdlen]; omega
  ihave Hphys := Hlback $$ %_ Hlog %(LogGhOk.of_fields Hgh0 rfl rfl rfl rfl rfl)
    %(fun _ => logLast_le_of_fields rfl rfl rfl)
    %(fun _ _ => TermsKept.of_eq rfl rfl)
  ihave Hghost := ownStepGhost_congr γ _ cf id (s := s)
    (s' := { s with logst := { s.logst with fl := s.logst.applying } }) rfl rfl rfl rfl $$ Hghost
  imodintro
  isplitr [Hfw]
  · iapply ownRawNode_intro_tr γ rn id { rs with flw := true }
      { s with logst := { s.logst with fl := s.logst.applying } } cf fp rnv sv hprev steps Hwf Hin
      Hasync Hdlen Hunp Hsnap
      (stepsOk_mono s _ rs.steps rfl ⟨rfl, rfl⟩ (Int.le_refl _) rfl (Int.le_refl _) Hstok)
      Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb
      ⟨fun h => by simp at h, Hrnfl.2⟩
      ⟨Hloan.1, Hloan.2.1, (fun l (h : rs.slent = some l) => by rw [Hsl] at h; cases h),
        Hloan.2.2.2⟩
      Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist [Hledger] [Hdur] [Hrntr] Hdd
    · unfold restoreLedger restoreClock queuedRestoreTerms localInstallations; iexact Hledger
    · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) $$ Hdur
    · iapply rnTrace_congr γ _ id cf (s := s) (s' := { s with logst := { s.logst with fl := s.logst.applying } }) rfl rfl rfl rfl rfl $$ Hrntr
  iexists s.logst.applying
  isplitr
  · ipureintro; exact HDl.symm
  rw [Hstor.2]
  iexact Hfw

/-- (2026-10-26, D22 J2, R-loc) **A lent snapshot is local to the node**: after the `Ready` that
lent it (`psnap` cleared), the pending snapshot is the loan's (`LoanOk`), whose receiver-local fact
the node keeps (`Hsloc`). -/
theorem ownRawNode_loanLoc (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (l : SnapLoan)
    (Hl : rs.slent = some l) (Hp : rs.psnap = false) :
    ownRawNode (GF := GF) γ rn id rs ⊢ snapLocal γ id l.snap.Metadata'.Index' := by
  iintro H
  iNamed H
  rcases (Hloan.2.2.1 l Hl).2.1 with h | ⟨s2, -, -, h⟩
  · rw [show l.snap.Metadata'.Index' = (snapId l.snap).index' from rfl]
    ihave Hx := (snapLocOk_some γ id (snapId l.snap)).1 $$ [Hsloc]
    · rw [← h]; iexact Hsloc
    icases Hx with ⟨⟨Hx, -⟩, -⟩
    iexact Hx
  · rw [Hp] at h; cases h

/-- (2026-11-02, stage II (u)) **A lent snapshot is at or past the configuration index**
(`CapOk`): what `run` needs to move its view of the configuration up to the snapshot's. -/
theorem ownRawNode_capLoan (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗
      ⌜∀ l, rs.slent = some l → rs.capplied ≤ l.dlv.length⌝ ∗ ownRawNode γ rn id rs := by
  iintro H
  iNamed H
  isplitr
  · ipureintro; exact Hloan.2.2.2.2.1
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

end rawnode

end EtcdGrove
end Perennial

-- Projection lemmas, `@[simp, word_unfold]` (ProjSimps.lean). (2026-10-16, stage R5: the
-- hard and soft state records are `InvRaftPhys.lean`'s, their projection lemmas still here.)
proj_simps Perennial.EtcdGrove.hsAbs Perennial.EtcdGrove.nodeHardstate Perennial.EtcdGrove.nodeSoftstate
proj_simps Perennial.EtcdGrove.appendAckM Perennial.EtcdGrove.applyAckM
