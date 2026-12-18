-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/TracedRawNodeAdvance.lean` (etc/copy-part.py; rerun it, do not edit).
/- **`RawNode.Advance` in both modes** (2026-11-12, trace-check step 4, `hAdv`): the proof of
`RawNode.Advance.spec` (since step 5 step 4's statement for both modes, until then
`RawNode.Advance.tracedSpec`, `TracedRunSpecs.lean`), `RawNode.Advance.tracedSpec_proof`, which
`RawNode.Advance.wp_proof` (`RawNode__Advance.lean`) is: one proof. Until then this was `RawNode__Advance.lean`'s proof, untraced only; moved here so that the
proof file exposes only `wp_proof`. What step 4 changed:

- each queued message goes through `wp_raft_Step_adv`: `raft.Step.untraced` at an untraced node,
  `raft.Step.traced` over the proved bundle (`stepBundle_traced`) at a traced one, the node's trace
  capability (`rnTrace`) carried from the state before to the state after (the loop invariant holds it
  at the current state). The traced step's premises: the self-addressed response's type, numbers and
  token from `pendingRel` (`isRaftMsg`, `selfTok`'s `TrSent`: no pre-vote response at a traced node),
  the storage acknowledgements untyped (no token); `rnTrace`'s (b) for an append response's `lt`, its (d)
  for the apply acknowledgement's automatic leave; the term within the ceiling below the trace's bound
  (`TermInv`, the premise `rs.tc + 1 < traceNumBound`) and the receipts' fit;
- after a snapshot `Ready` the node is untraced (the premise `rs.slent = none` at a traced node): that
  arm is today's.

The rest of this header is the untraced proof's (port of election_proof/proof_RawNode__Advance.v,
857d09190).


Each queued message goes through `Step`'s spec; `StepsOk` (`InvRawnode.lean`) is the loop
invariant on the rest of the queue, carried across each step by `Step`'s `NetFrame`,
`LocalStepOk` and `TermStep` (`applying`, `prev` and `stored` kept, the term not moving
back) and `Step.commit_mono` (`committed` not moving back). The acknowledgement's
`StableOk` comes from the records of `stored` that `ownRawNode` keeps and the ghost
state's of the log, by Log Matching (`stableOk_of_stored`, 2026-10-10).

**The node's own responses (2026-10-10).** The queue starts with the self-addressed
responses `Ready` took from `msgsAfterAppend` (`Pending.self`); `pendingRel` has what
`Step`'s spec asks of each (`SelfMsgOk`, `isMessage`), `StepsOk` its term's bound, and
`SelfBound` keeps that bound at the state `Advance` started in (`s`). Stepping one moves
the term by `TermStep` and `RespStep` (`Spec/raft__Step.lean`), as `SelfStep` says here:
a vote or append response, of a term no later than `s`'s, by nothing (or, stale, keeps
the role); a pre-vote response, of a term at most one later, up to its term or one up
from a pre-candidate. `TermInv` is the loop's term invariant: the term is `s`'s or one
more, and while self-addressed responses remain, a pre-candidate is at `s`'s term -- so
a won pre-vote, which leaves a candidate, cannot be followed by another, and the
pre-candidate's no-wrap premise of `Step` is `Advance`'s own.

Lean notes: like its spec, the section fixes `hlc := HasLC.hasLC` and has `[AllG GF]`.
`wp_step_pending` is Rocq's; `pending_ok`, `apply_ack_ok_mono`, `advance_ok_cons` are
`PendingOk`, `applyAckOk_mono`, `stepsOk_cons` (`InvRawnode.lean`). Rocq's local
`in_types`/`not_ty` are the local macros `msg_ne`/`not_self`.

Raft v3.7 (2026-10-16, stage R5, D8): the queue holds pointers, each message owned
(`pendList`: `msgIn l □ st` with `pendingRel` of its state `st`), handed to `Step` for good;
the slot is set to `nil` after the step. The acknowledgements are the records `appendAckM`,
`applyAckM` (no `pendingOwn`: an apply acknowledgement is not a `MsgApp`, so `msgIn` asks no
capacity of it).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.AkFrame
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__Advance
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
-- (D22 S-d3a) the snapshot's receipt (`loanRet`, `advRS`)
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeReady
-- `Step.commit_mono`
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedRaftStep
-- (step 4) the traced step (`raft.Step.traced`, `stepBundle_traced`), the self response's numbers
-- (`isRaftMsg_trRecv`), the traced bounds (`TraceFits`)
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedRaftStepBundle
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedNodeRecv
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedReady
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedRunSpecs

@[expose] public section

-- Build speed: the unused-variables linter cost 0.7s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

private theorem drop_cons_of_lookup {α : Type _} {l : List α} {k : Nat} {x : α}
    (h : l[k]? = some x) : l.drop k = x :: l.drop (k + 1) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hk

section terms
variable [GooseExts]

/-- What stepping a self-addressed response of term `t` (a pre-vote response if `pv`)
does to the node's term and role, from `TermStep` and `RespStep`. -/
private def SelfStep (pv : Bool) (t : w64) (s s' : NState) : Prop :=
  (pv = false → uint.Z s'.term ≤ max (uint.Z s.term) (uint.Z t) ∧
      (uint.Z t < uint.Z s.term → s'.role = s.role)) ∧
  (pv = true → (uint.Z s'.term ≤ max (uint.Z s.term) (uint.Z t) ∨
        (s.role = .preCandidate ∧ uint.Z s'.term = uint.Z s.term + 1)) ∧
      (s'.role = .preCandidate → s.role = .preCandidate ∧ s'.term = s.term))

/-- What one pending step does to the term: a storage acknowledgement keeps it
(`LocalFrame`); a self-addressed response, `SelfStep`. -/
private def PendStep (p : Pending) (s s' : NState) : Prop :=
  match p with
  | .self pv t => SelfStep pv t s s'
  | _ => s'.term = s.term

/-- The self-addressed responses of a queue are no later than `s`'s term (one later for
a pre-vote response). -/
private def SelfBound (s : NState) (rest : List Pending) : Prop :=
  ∀ pv t, Pending.self pv t ∈ rest → uint.Z t ≤ uint.Z s.term + (if pv then 1 else 0) ∧
    (pv = true → uint.Z t ≤ uint.Z s.gh.tc)

/-- The loop's term invariant (see the file header): from `s` to `s1`, up by at most
one; and while self-addressed responses remain, a pre-candidate is still at `s`'s term. -/
private def TermInv (s s1 : NState) (rest : List Pending) : Prop :=
  uint.Z s.term ≤ uint.Z s1.term ∧ uint.Z s1.term ≤ uint.Z s.term + 1 ∧
  ((∃ pv t, Pending.self pv t ∈ rest) → s1.role = .preCandidate →
    uint.Z s1.term = uint.Z s.term) ∧
  -- (2026-10-17; 2026-10-10 to 2026-10-17: with pre-vote off the term does not move) within the
  -- term ceiling, a pre-candidate's next term too (`RNPv`)
  uint.Z s1.term ≤ uint.Z s.gh.tc ∧
  (s1.role = .preCandidate → uint.Z s1.term + 1 ≤ uint.Z s.gh.tc)

private theorem stepsOk_selfBound (s : NState) (l : List Pending) :
    StepsOk s l → SelfBound s l := by
  induction l with
  | nil => intro _ pv t h; cases h
  | cons p rest IH =>
    intro H pv t Hm
    cases p with
    | self pv' t' =>
      rcases List.mem_cons.1 Hm with h | h
      · cases h; exact H.1
      · exact IH H.2 pv t h
    | appendAck tm b e sn =>
      exact (stepsOk_ack_noself s _ rest (fun _ _ h => by cases h) H pv t
        ((List.mem_cons.1 Hm).resolve_left (fun h => by cases h))).elim
    | applyAck ce =>
      exact (stepsOk_ack_noself s _ rest (fun _ _ h => by cases h) H pv t
        ((List.mem_cons.1 Hm).resolve_left (fun h => by cases h))).elim

private theorem termInv_step (s s1 s2 : NState) (p : Pending) (rest : List Pending)
    (Hok : StepsOk s1 (p :: rest)) (Hsb : SelfBound s (p :: rest))
    (Hti : TermInv s s1 (p :: rest))
    (Hge : uint.Z s1.term ≤ uint.Z s2.term) (Hps : PendStep p s1 s2)
    (Hrl : s2.role = .preCandidate → s1.role = .preCandidate ∧ s2.term = s1.term) :
    TermInv s s2 rest := by
  obtain ⟨Hlo, Hhi, Hpre, Htc, Hpc⟩ := Hti
  have Hpc2 : s2.role = .preCandidate → uint.Z s2.term + 1 ≤ uint.Z s.gh.tc := fun h => by
    obtain ⟨h1, h2⟩ := Hrl h; rw [h2]; exact Hpc h1
  cases p with
  | self pv t =>
    obtain ⟨Hb, Hbtc⟩ := Hsb pv t List.mem_cons_self
    have Hpre1 := Hpre ⟨pv, t, List.mem_cons_self⟩
    cases pv with
    | false =>
      obtain ⟨Hle, Hrole⟩ := Hps.1 rfl
      simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at Hb
      have H2 : uint.Z s2.term ≤ uint.Z s1.term :=
        Int.le_trans Hle (Int.max_le.2 ⟨Int.le_refl _, by omega⟩)
      refine ⟨by omega, by omega, fun _ Hr => ?_, by omega, Hpc2⟩
      by_cases heq : uint.Z s1.term = uint.Z s.term
      · omega
      · have Hr1 : s1.role = .preCandidate := by rw [← Hrole (by omega)]; exact Hr
        exact absurd (Hpre1 Hr1) heq
    | true =>
      obtain ⟨Hab, Hrole⟩ := Hps.2 rfl
      simp only [↓reduceIte] at Hb
      have Hhi2 : uint.Z s2.term ≤ uint.Z s.term + 1 := by
        rcases Hab with Hle | ⟨Hr1, Heq⟩
        · exact Int.le_trans Hle (Int.max_le.2 ⟨Hhi, Hb⟩)
        · have := Hpre1 Hr1; omega
      have Htc2 : uint.Z s2.term ≤ uint.Z s.gh.tc := by
        rcases Hab with Hle | ⟨Hr1, Heq⟩
        · exact Int.le_trans Hle (Int.max_le.2 ⟨Htc, Hbtc rfl⟩)
        · have := Hpc Hr1; omega
      refine ⟨by omega, Hhi2, fun _ Hr => ?_, Htc2, Hpc2⟩
      obtain ⟨Hr1, Heq⟩ := Hrole Hr
      have := Hpre1 Hr1
      rw [Heq]; exact this
  | appendAck tm b e sn =>
    have Ht : s2.term = s1.term := Hps
    refine ⟨by rw [Ht]; exact Hlo, by rw [Ht]; exact Hhi, fun ⟨pv, t, h⟩ => ?_,
      by rw [Ht]; exact Htc, Hpc2⟩
    exact absurd h (stepsOk_ack_noself s1 _ rest (fun _ _ h => by cases h) Hok pv t)
  | applyAck ce =>
    have Ht : s2.term = s1.term := Hps
    refine ⟨by rw [Ht]; exact Hlo, by rw [Ht]; exact Hhi, fun ⟨pv, t, h⟩ => ?_,
      by rw [Ht]; exact Htc, Hpc2⟩
    exact absurd h (stepsOk_ack_noself s1 _ rest (fun _ _ h => by cases h) Hok pv t)

end terms

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A premise of `Step` about another message type: the type is not it. -/
local macro "msg_ne" : tactic => `(tactic| (intro Hc; simp [MsgHup, MsgVote, MsgVoteResp,
  MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat, MsgAppResp, MsgHeartbeatResp,MsgCheckQuorum, MsgSnap,
  MsgBeat, MsgProp, MsgStorageAppendResp, MsgStorageApplyResp, MsgReadIndex,
  MsgReadIndexResp, appendAckM, applyAckM, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hc))

set_option hygiene false in
/-- A premise of `Step` about a type a self-addressed response (`Hty`: one of the three
response types) is not: vacuous. -/
local macro "not_self" : tactic => `(tactic| (
  intro Hc
  first
  | exact Hc.elim
  | (exfalso
     rcases Hty with Hty | Hty | Hty <;> rw [Hty] at Hc <;>
       simp [MsgHup, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat,
         MsgAppResp, MsgHeartbeatResp,MsgCheckQuorum, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
         MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hc)))

/-- (2026-11-12, trace-check step 4, `hAdv`) **One of the messages `Advance` steps**: a self-addressed
response or a storage acknowledgement. -/
def AdvTy (t : w32) : Prop :=
  t = MsgAppResp ∨ t = MsgVoteResp ∨ t = MsgPreVoteResp ∨ t = MsgStorageAppendResp ∨
    t = MsgStorageApplyResp

set_option hygiene false in
/-- A premise of `Step` about a type an `AdvTy` message (`Hty`) is not: vacuous. -/
local macro "adv_ne" : tactic => `(tactic| (
  intro Hc
  first
  | exact Hc.elim
  | (exfalso
     rcases Hty with Hty | Hty | Hty | Hty | Hty <;> rw [Hty] at Hc <;>
       simp [MsgHup, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat,
         MsgAppResp, MsgHeartbeatResp, MsgCheckQuorum, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
         MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable,
         MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hc)))

/-- (step 4, `hAdv`) **What a traced `Advance` step needs of its message beyond `raft.Step.spec`'s
premises** and what the node holds: not a pre-vote response (the traced bundle covers none, `TrStepTy`;
`TrSent` of the self token), the node's and the message's terms below the trace's bound, the receipts'
fit, the message's numbers (`MsgTrOk`, `isRaftMsg_trRecv`), and a self `MsgAppResp`'s sender the node
(tracked: `StepNodeOk`). -/
def AdvStepTr (GF : BundledGFunctors) [ReceiptGS GF] (γ : RaftNames) (id : w64) (s : NState)
    (m : MessageM) (ents : List EntryM) (ctx : List w8) : Prop :=
  m.Type' ≠ MsgPreVoteResp ∧ uint.Z s.term + 1 < traceNumBound ∧ uint.Z m.Term' < traceNumBound ∧
  receiptBound GF + γ.reBoot.length ≤ traceNumBound ∧
  (∀ ty, mtypeOf m.Type' = some ty → MsgTrOk γ (absMsg ty m ents ctx)) ∧
  (m.Type' = MsgAppResp → m.From' = id)

/-- (step 4) The progress map is the configuration's ids and the `Progress` values' domain the map's:
`StepNodeOk`'s first two facts and the third's set. -/
theorem ownRaftPhysC_stepNode (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜PrvalsOk s ∧ domSet s.prvals = domSet s.progress ∧ domSet s.progress = c.ids⌝ ∗
        ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_prvals_ok c r id s $$ H with ⟨%Hpok, -, H⟩
  icases ownRaftPhysC_tracker c r id s $$ H with ⟨%tv, Hf, Htrk, Hback⟩
  icases ownTrackerC_prvals_dom c tv _ $$ Htrk with ⟨%Hd1, Htrk⟩
  icases ownTrackerC_pure c tv _ $$ Htrk with ⟨%Hp, Htrk⟩
  isplitr
  · ipureintro; exact ⟨Hpok, Hd1, Hp.2.1⟩
  iapply Hback $$ %tv %s.votes Hf Htrk

/-- (step 4) The traced capability's node is one of its configuration's incoming voters. -/
theorem trCapB_idIn (γd : GName) (γ : RaftNames) (r : Loc) (id : w64) (c : CfgM) (b : Bool)
    (Φ : List w64 → TraceSim.ServerC → List Etcdraft.Msg → Prop) (Λ : Option TraceEv → Prop) :
    trCapB (GF := GF) (some γd) γ r id c b Φ Λ ⊢ ⌜id ∈ c.incoming⌝ ∗ trCapB (some γd) γ r id c b Φ Λ := by
  iintro H
  iunfold trCapB at H
  icases H with ⟨%tn, %C, %tl, %cs, %P, #Hdir, %Hpf, #Htl, #Hlg, %Hnn, #Hinv, #Hrinv, Hnode, Hbt, %HΦ⟩
  isplitr
  · ipureintro
    obtain ⟨-, hperm, -, hid, -⟩ := Hpf
    exact (GMap.elem_of_elements _ _).1 (hperm.mem_iff.2 hid)
  iunfold trCapB
  iexists tn, C, tl, cs, P
  iframe Hdir Htl Hlg Hinv Hrinv Hnode Hbt
  isplitr; · ipureintro; exact Hpf
  isplitr; · ipureintro; exact Hnn
  ipureintro; exact HΦ

/-- (step 4) What a step of an `AdvTy` message keeps of the node's state (`NetFrame` for a response,
`LocalFrame` for an acknowledgement of no snapshot). -/
theorem advFrame {id : w64} {m : MessageM} {ents : List EntryM} {sn : Option SnapshotM} {s s' : NState}
    (Hty : AdvTy m.Type') (Hsnn : m.Type' = MsgStorageAppendResp → sn = none)
    (Hloc : (m.Type' = MsgStorageAppendResp → sn = none) → LocalStepOk m ents s s')
    -- (antithesis parity B1, option (b)) an append response `Advance` steps is the node's own
    (Hfid : m.Type' = MsgAppResp → m.From' = id)
    (Hfr : m.Type' ≠ MsgSnap → m.Type' ≠ MsgStorageApplyResp → m.Type' ≠ MsgTransferLeader →
      (m.Type' = MsgStorageAppendResp → sn = none) →
      (m.Type' = MsgAppResp → m.From' ≠ id → s.lt = W64 0) → NetFrameAk id m s s') :
    s'.gh = s.gh ∧ s'.prevote = s.prevote ∧ s'.logst.prev = s.logst.prev ∧
      s'.logst.storage = s.logst.storage ∧ uint.Z s.logst.applied ≤ uint.Z s'.logst.applied := by
  by_cases ha : m.Type' = MsgStorageAppendResp ∨ m.Type' = MsgStorageApplyResp
  · have h := (Hloc Hsnn (.inr ha)).1
    exact ⟨h.ns, h.2.2.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
  · have h := NetFrameAk.of_self (Hfr (by adv_ne) (fun h' => ha (.inr h')) (by adv_ne) Hsnn (fun h hne => absurd (Hfid h) hne)) Hfid
    exact ⟨h.ns, h.2.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- (2026-11-12, trace-check step 4, `hAdv`) **`raft.Step` on a message `Advance` steps, in both modes**:
`raft.Step.untraced`'s triple (its premises, but the node untraced), with the node's trace capability
(`rnTrace`, `emp` untraced) in at `s` and out at the end state, and at a traced node the message's
token and `AdvStepTr`: untraced `raft.Step.untraced`, traced `raft.Step.traced` over the proved bundle
(`stepBundle_traced`), its premises from the capability's clauses (`RnTrPure`: no transferee, no
automatic leave) and the struct (`StepNodeOk`, check-quorum off, the progress map's domain), the
capability rebuilt at the end state (`RnTrPure.step`, `RnTrBoot.step`, the monotone flag). -/
theorem wp_raft_Step_adv (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (c : CfgM) (md : GMode) (γ : RaftNames) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (ctx : List w8) (sn : Option SnapshotM)
    (rs : List Loc) (dl : List EntryM)
    (Hty : AdvTy m.Type') (Hsnn : m.Type' = MsgStorageAppendResp → sn = none)
    (Hsm : StepMsg m)
    -- (antithesis parity B1, option (b)) a self append response (`advFrame`)
    (Hfid : m.Type' = MsgAppResp → m.From' = id)
    (Hhup : (m.Type' = MsgHup →
       m.Term' = W64 0 ∧
       uint.Z s.term + 1 < 2 ^ 64 ∧
       (s.prevote = true → uint.Z s.term + 1 ≤ uint.Z s.gh.tc) ∧
       uint.Z s.logst.fl ≤ uint.Z s.logst.applied))
    (Hvote : (m.Type' = MsgVote →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0))
    (Hvoteresp : (m.Type' = MsgVoteResp →
       m.To' = id ∧ m.Term' ≠ W64 0))
    (Hprevote : (m.Type' = MsgPreVote →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0 ∧ m.From' ≠ id ∧
       (s.term = W64 0 →
        plogUpToDate s.logst.prev (s.logst.sents ++ s.logst.uents)
          (entryID.mk m.LogTerm' m.Index') = true) ∧
       (uint.Z m.Term' ≤ uint.Z s.term ∨ uint.Z m.Term' ≤ uint.Z s.gh.tc)))
    (Hprevoteresp : (m.Type' = MsgPreVoteResp →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0 ∧
       (s.role = .preCandidate → uint.Z s.term + 1 < 2 ^ 64)))
    (Happ : (m.Type' = MsgApp →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0 ∧ m.From' ≠ id))
    (Hhb : (m.Type' = MsgHeartbeat →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0 ∧ m.From' ≠ id))
    (Happresp : (m.Type' = MsgAppResp →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0 ∧
       (m.Reject' = true → m.From' ≠ id)))
    (Hhbresp : (m.Type' = MsgHeartbeatResp →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0 ∧ m.From' ≠ id))
    (Hsnapt : (m.Type' = MsgSnap →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧
       m.From' ≠ W64 0 ∧ m.From' ≠ id))
    (Hbeat : (m.Type' = MsgBeat ∨ m.Type' = MsgCheckQuorum → m.Term' = W64 0))
    (Hprop : (m.Type' = MsgProp →
       m.Term' = W64 0 ∧
       (m.From' = W64 0 ∨ m.From' = id)))
    (Hsar : (m.Type' = MsgStorageAppendResp →
       (∀ sv, sn = some sv →
          snapHit s.logst.snap sv.Metadata'.Index' = s.logst.sat ∧
          uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.prev.index' ∧
          s.role = .follower ∧ ((md.isDyn = false ∧ SnapAckOk γ id sv) ∨ SnapAckDyn md s sv) ∧
          (s.logst.snap ≠ none → s.logst.lent = false →
            uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.sxt) ∧
          (∀ k, s.gh.snp = some k → uint.Z k.sid.index' ≤ uint.Z sv.Metadata'.Index')) ∧
       uint.Z m.Term' ≤ uint.Z s.term ∧
       (m.Term' = W64 0 ∨ m.Term' = s.term →
        m.Index' ≠ W64 0 →
        StableOk (ackLog s.logst sn) (entryID.mk m.LogTerm' m.Index')) ∧
       s.gh.unst = false))
    (Hsapr : (m.Type' = MsgStorageApplyResp → m.Term' = W64 0))
    (Hri : (m.Type' = MsgReadIndex → m.Term' = W64 0))
    (Hrir : (m.Type' = MsgReadIndexResp →
       m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id))
    (Hrest : RestMsgOk s m ents ctx)
    (Hwf : NStateWf s)
    (Hpre : md.Pre c m ents s)
    (Hnsx : (m.Type' = MsgSnap → s.gh.ns = false))
    -- (W02 `hBF`, stage 2) `raft.Step.spec`'s `PeRec` (a self-addressed response: its sender the node)
    (Hper : PeRec id m s)
    (Hgtr : s.gh.tr = γ.reTrace)
    (Htd : γ.reTrace ≠ none → AdvStepTr GF γ id s m ents ctx) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        "Hghost" ∷ ownStepGhost γ md c id s ∗
        "#Hxfer" ∷ □ (⌜m.Type' = MsgTransferLeader ∧ m.Term' ≠ W64 0⌝ -∗ isLeader γ id m.Term') ∗
        -- (2026-12-01, #66 T2 phase 4b) `raft.Step.spec`'s F3
        "#Hf3" ∷ □ (∀ a, ⌜msgAbs ⟨m, ents, sn, ctx, rs⟩ (some a)⌝ -∗ msgF3 γ a) ∗
        "Hm" ∷ (
           "Hmsg_in" ∷ msgIn ml (if m.Type' = MsgProp then DFrac.own 1 else DFrac.discard)
                         ⟨m, ents, sn, ctx, rs⟩ ∗
           "Hents" ∷ (if m.Type' = MsgProp then
                        iprop((∃ cs, ccEntsOk ents cs) ∗ [∗list] e ∈ ents, entTk γ e) else emp) ∗
           "%Hprop" ∷ ⌜m.Type' = MsgProp →
                        ents ≠ [] ∧
                        (ents.length : Int) < 2^61⌝ ∗
           "%Hnors" ∷ ⌜m.Type' = MsgProp ∨ m.Type' = MsgReadIndex ∨ m.Type' = MsgTransferLeader →
                        rs = []⌝ ∗
           "%Happly" ∷ ⌜m.Type' = MsgStorageApplyResp →
                         ∀ e, ents.getLast? = some e →
                         uint.Z e.Index' ≤ uint.Z s.logst.committed ∧
                         uint.Z e.Index' ≤ uint.Z s.logst.applying⌝ ∗
           "#Hmsg" ∷ □ (∀ ty, ⌜mtypeOf m.Type' = some ty⌝ -∗
                              ⌜ty ≠ .snap⌝ -∗
                              isMessage γ (absMsg ty m ents ctx))) ∗
        "Hcred" ∷ rdCred γ (if m.Type' = MsgReadIndex then 1 else 0) ∗
        "Hlc" ∷ £ 1 ∗
        "#Hsnap" ∷ □ (⌜m.Type' = MsgSnap⌝ -∗
           ∃ (sv : SnapshotM) (scfg : CSLists),
             ⌜sn = some sv ∧ scfg = sv.Metadata'.ConfState'.lists ∧
               uint.Z sv.Metadata'.Index' < 2^61⌝ ∗
             isMessageC γ (absSnap m sv scfg) ∗
             snapDataOk γ sv.Metadata'.Index' sv.Data') ∗
        -- (step 4) the node's trace capability (`rnTrace`: `emp` untraced) and, traced, the message's
        -- token
        "Hrntr" ∷ rnTrace γ r id c dl s ∗
        "Htok" ∷ (∀ γd, ⌜s.gh.tr = some γd⌝ -∗ recvTokOf γd m ents ctx) }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState) (c' : CfgM) (md' : GMode), RET #err;
        "Hrntr" ∷ rnTrace γ r id c dl s' ∗
        "Hphys" ∷ ownRaftPhysCV c' c'.voters r id s' ∗
        "Hghost" ∷ ownStepGhost γ md' c' id s' ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜md.StepOut c id m s s' md'⌝ ∗
        "%Hcfg'" ∷ ⌜(m.Type' = MsgStorageAppendResp → sn = none) → c' = c⌝ ∗
        "%Hlocal" ∷ ⌜((m.Type' = MsgStorageAppendResp → sn = none) → LocalStepOk m ents s s') ∧
                     (m.Type' = MsgStorageAppendResp → ∀ sv, sn = some sv →
                        c' = snapCfg sv sv.Metadata'.ConfState'.lists ∧
                        (∃ (prs : GMap w64 Loc) (pvs : GMap w64 Progress) (il : Bool),
                          s' = { s with logst := ackSnapLog s.logst m s.term sv, progress := prs,
                                        prvals := pvs, isLearner := il }) ∧
                        (∀ dec c0 h0 g, md = .dyn dec c0 h0 g →
                          ∃ cs', md' = .dyn dec c0 h0 ⟨uint.nat sv.Metadata'.Index', cs', g.fp, g.decs⟩))⌝ ∗
        "%Hframe" ∷ ⌜m.Type' ≠ MsgSnap → m.Type' ≠ MsgStorageApplyResp → m.Type' ≠ MsgTransferLeader →
                     (m.Type' = MsgStorageAppendResp → sn = none) →
                   (m.Type' = MsgAppResp → m.From' ≠ id → s.lt = W64 0) → NetFrameAk id m s s'⌝ ∗
        "%Hxwframe" ∷ ⌜(m.Type' = MsgTransferLeader ∨ (m.Type' = MsgAppResp ∧ m.From' ≠ id ∧ s.lt ≠ W64 0)) → NetFrame s { s' with gh := s.gh } ∧
                     s'.gh = { s.gh with xw := s'.gh.xw, xt := s'.gh.xt, xs := s'.gh.xs, xsrc := s'.gh.xsrc, ak := s'.gh.ak } ∧ (∀ p, p ∈ s.gh.xw → p ∈ s'.gh.xw) ∧
                     (∀ p, p ∈ s'.gh.xw → p ∈ s.gh.xw ∨ (p = (s.lead, s.term) ∧ s.role = .follower ∧ s.lead ≠ W64 0)) ∧
                   (∀ f, f ∈ s'.gh.xsrc → f ∈ s.gh.xsrc ∨ (m.Type' = MsgTransferLeader ∧ f = m.From')) ∧ AkStep id m s s'⌝ ∗
        "%Hterm" ∷ ⌜m.Type' ≠ MsgSnap → TermStep m s s'⌝ ∗
        "%Hresp" ∷ ⌜RespStep m s s'⌝ ∗
        "%Hsnapfr" ∷ ⌜m.Type' = MsgSnap → SnapStep m s s' ∧
                       ∀ sv, sn = some sv → SnapLogStep sv m s s'⌝ ∗
        "%Htrunc" ∷ ⌜StepLog m ents s s'⌝ ∗
        "Herr" ∷ (⌜err = interface.nil⌝ ∨
                  (⌜m.Type' = MsgProp⌝ ∗
                   globalAddr ErrProposalDropped ↦□ err)) }} := by
  iintro %Φ ⟨#Hinit, Hphys, Hghost, #Hxfer, #Hf3, Hm, Hcred, Hlc, #Hsnap, Hrntr, Htok⟩ HΦ
  -- (merge with `raft-entsize`) `Step` takes the message at a content; none of these types moves
  icases Hm with ⟨Hmin, Hents, %Hprop', %Hnors, %Happly, #Hmsg⟩
  ihave Hmin := msgIn_toC (b := s.gh.sn.sz) (movesB_false_of (t := m.Type') (by adv_ne) (by adv_ne)
    (by adv_ne) (by adv_ne) (by adv_ne)) ml _ _ $$ Hmin
  rcases Option.eq_none_or_eq_some s.gh.tr with htr | ⟨γd, htr⟩
  · -- untraced: `raft.Step.untraced`, the capability `emp` on both sides
    iclear Htok Hrntr
    iapply raft.Step.untraced wp_raft_Step c md γ r id s ml m ents ctx sn rs Hsm Hhup Hvote Hvoteresp
      Hprevote Hprevoteresp Happ Hhb Happresp Hhbresp Hsnapt Hbeat (fun h => (Hprop h).1) Hsar Hsapr Hri Hrir Hrest Hwf
      Hpre Hnsx htr Hper $$ [Hphys Hghost Hmin Hents Hcred Hlc]
    · iframe Hinit Hphys Hghost Hxfer Hf3 Hcred Hlc Hsnap
      isplitl [Hmin]
      · iexact Hmin
      isplitl [Hents]
      · iexact Hents
      isplitr; · ipureintro; exact Hprop'
      isplitr; · ipureintro; exact Hnors
      isplitr; · ipureintro; exact Happly
      iexact Hmsg
    inext
    iintro %err %s' %c' %md' H
    iNamed H
    have Hgh := (advFrame Hty Hsnn Hlocal.1 Hfid Hframe).1
    ihave Hrntr := rnTrace_none (GF := GF) γ r id c dl s' (by rw [Hgh]; exact htr)
    iapply HΦ $$ %err %s' %c' %md'
    iframe Hrntr Hphys Hghost Herr
    ipureintro
    exact ⟨Hwf', Hrefines, Hcfg', Hlocal, Hframe, Hxwframe, Hterm, Hresp, Hsnapfr, Htrunc⟩
  · -- traced: `raft.Step.traced`
    obtain ⟨Hnpv, HtB, HmB, Hfit, Htrok, Hfrom⟩ := Htd (by rw [← Hgtr, htr]; simp)
    ihave Htok := Htok $$ %γd %htr
    icases (rnTrace_traced γ r id c dl s γd htr).1 $$ Hrntr with
      ⟨%Hscope, %Hpure, #Hcqf, #Hnosnap, %bt, %Hbt, Hcap⟩
    imod trNoSnap_prev0 (some γd) s.logst (by simp) $$ Hnosnap with %Hprev0
    icases ownRaftPhysC_cq c r id s $$ Hphys with ⟨#Hcq, Hphys⟩
    icombine Hcqf Hcq gives %Hcqe
    icases ownRaftPhysC_dom c r id s $$ Hphys with ⟨%Hsub, Hphys⟩
    icases ownRaftPhysC_precand c r id s $$ Hphys with ⟨%Hpcd, Hphys⟩
    icases ownRaftPhysC_stepNode c r id s $$ Hphys with ⟨%Hsn, Hphys⟩
    icases trCapB_idIn γd γ r id c bt _ _ $$ Hcap with ⟨%Hidin, Hcap⟩
    have Hne : m.Type' ≠ MsgSnap := by adv_ne
    have Hety : TrStepTy m.Type' ∨ AckTy m.Type' := by
      rcases Hty with h | h | h | h | h
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
      · exact absurd h Hnpv
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have Hnode : StepNodeOk s m := by
      refine ⟨Hsn.1, Hsn.2.1, fun h => ?_⟩
      rw [Hfrom h, Hsn.2.2]
      exact GMap.elem_of_union_l _ (GMap.elem_of_union_l _ Hidin)
    have Hto : ∀ ty, mtypeOf m.Type' = some ty → ty.traced = true → m.To' = id := by
      intro ty hty _
      rcases Hty with h | h | h | h | h
      · exact (Happresp h).1
      · exact (Hvoteresp h).1
      · exact absurd h Hnpv
      · rw [h] at hty; cases hty
      · rw [h] at hty; cases hty
    have Hshape : TrRecvShape m ents := by
      refine ⟨by adv_ne, by adv_ne, by adv_ne, fun ty hty _ => ?_⟩
      rcases Hty with h | h | h | h | h
      · exact (Happresp h).2.1
      · exact (Hvoteresp h).2
      · exact absurd h Hnpv
      · rw [h] at hty; cases hty
      · rw [h] at hty; cases hty
    iapply raft.Step.traced wp_raft_Step stepBundle_traced c md γ r id s ml m ents ctx sn rs γd
      (fun _ => True) bt Hsm Hhup Hvote Hvoteresp Hprevote Hprevoteresp Happ Hhb Happresp Hhbresp
      Hsnapt Hbeat (fun h => (Hprop h).1) Hsar Hsapr Hri Hrir Hrest Hwf Hpre Hnsx htr Hscope.1 Hcqe.symm Hety
      (fun h => by
        rcases h with h | h | h | h | h
        all_goals first | exact Hsapr h | (exfalso; revert h; adv_ne))
      (fun h => (Hsar h).2.1) Hto HtB HmB Htrok Hfit Hscope.2 Hsub
      (fun h => by have := Hpcd h; rw [Hscope.1] at this; cases this)
      Hshape (by adv_ne) Hnode Hsnn (fun _ _ => Hpure.2.2.1) (fun _ => Hpure.1.1) Hper
      $$ [Hphys Hghost Hmin Hents Hcred Hlc Hcap Htok]
    · rw [htr]
      iframe Hinit Hphys Hghost Hxfer Hf3 Hcred Hlc Hsnap Hcap Htok
      isplitl [Hmin Hents]
      · isplitl [Hmin]
        · iexact Hmin
        isplitl [Hents]
        · iexact Hents
        isplitr; · ipureintro; exact Hprop'
        isplitr; · ipureintro; exact Hnors
        isplitr; · ipureintro; exact Happly
        iexact Hmsg
      isplitr
      · imodintro
        iintro %ty ⟨%hty, %htt⟩
        unfold isMessageC
        isplitr
        · iapply Hmsg $$ %ty %hty
          ipureintro
          intro e; subst e; simp [MsgType.traced] at htt
        isplitr
        · iapply msgCert_of_ne
          intro e
          simp only [absMsg, absMsgFrom, Msg.mkV] at e
          subst e; simp [MsgType.traced] at htt
        ipureintro; exact Htrok ty hty
      iexact Hnosnap
    inext
    iintro %err %s' %c' %md' H
    iNamed H
    have Hcc := Hcfg' Hsnn
    subst Hcc
    obtain ⟨Hgh, Hpv, Hpr, Hst, Hap⟩ := advFrame Hty Hsnn Hlocal.1 Hfid Hframe
    have Htr' : s'.gh.tr = some γd := by rw [Hgh]; exact htr
    icases ownStepGhost_bootCommit γ _ c' id s' $$ Hghost with ⟨%Hbc', Hghost⟩
    icases ownStepGhost_bootPrefix γ _ c' id s' $$ Hghost with ⟨%Hbp', Hghost⟩
    ihave #Hnosnap' := trNoSnap_logst (some γd) s'.gh.tr s.logst s'.logst (by rw [Htr'])
      Hpr.symm Hst.symm $$ Hnosnap
    have Hprev' : uint.Z s'.logst.prev.index' = 0 := by rw [Hpr]; exact Hprev0
    have Hboot' := RnTrBoot.step Hpure.2.2.2 (Hterm Hne).2.2.2.2.2.2.2.hup Hap Hprev' (Hbp' Hprev') (Hbc' (by rw [Htr']; rfl))
    icases Hcap with ⟨%bt', %Hmono, Hcap⟩
    ihave Hrntr : rnTrace γ r id c' dl s' $$ [Hcap]
    · iapply (rnTrace_traced γ r id c' dl s' γd Htr').2
      isplitr
      · ipureintro; exact ⟨Hpv.trans Hscope.1, Hscope.2⟩
      isplitr
      · ipureintro; exact Hpure.step (by rw [htr]; rfl) Houtty Hboot'
      isplitr
      · iexact Hcqf
      isplitr
      · rw [← Htr']; iexact Hnosnap'
      iexists bt'
      isplitr
      · ipureintro; exact fun h => Hmono (Hbt h)
      rw [← htr]
      iapply trCapB_monoΛ _ γ r id c' bt' _ _ _ (fun _ _ => trivial) $$ Hcap
    iapply HΦ $$ %err %s' %c' %md'
    iframe Hrntr Hphys Hghost Herr
    ipureintro
    exact ⟨Hwf', Hrefines, fun _ => rfl, Hlocal, Hframe, Hxwframe, Hterm, Hresp, Hsnapfr, Htrunc⟩

/-- (session bp7) A follower stays one through a step of no campaign's message. -/
private theorem RoleUp.fol_keep {m : MessageM} {s s' : NState} (h : RoleUp m s s')
    (h1 : m.Type' ≠ MsgHup) (h2 : m.Type' ≠ MsgTimeoutNow) (hf : s.role = .follower) :
    s'.role = .follower :=
  Classical.byContradiction fun hne => by
    rcases (h hne hf).1 with h' | h'
    · exact h1 h'
    · exact h2 h'

/-- One pending message through `Step`'s spec, in the ghost mode `md` (2026-10-14, stage B7
part 2; until then at the static configuration): the `MsgStorageAppendResp` acknowledges
persisted entries (`StableOk`) because it acknowledges the last entry of what the storage
holds, whose records `ownRawNode` keeps, nothing is unpersisted and no snapshot is pending
(`stableOk_of_stored`, 2026-10-10; until then because its index was in progress -- Rocq's
`ready_stable_ok`); a self-addressed response (2026-10-10) is what `pendingRel` says, and
a pre-candidate's term does not wrap (`Hnw`, for a pre-vote response). The dynamic mode's
premises: `PreFacts`, and for the `MsgStorageApplyResp` the caller's (`Hpre`: A1). -/
private theorem wp_step_pending_g
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (md : GMode) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (st : MsgSt) (p : Pending) (W : DurMaps)
    (Hwf : NStateWf s) (Hok : PendingOk s p)
    -- (D22 S-d3a) an acknowledgement of no snapshot (a snapshot's is `wp_step_snapack`'s); (D22
    -- S-d3b) its `StableOk` the caller's (`stableOk_of_stored`, or after a restore its miss,
    -- `stableOk_restored`)
    (Hack : ∀ t b e sn, p = .appendAck t b e sn → sn = none ∧
      ∀ x, e = some x → (t = W64 0 ∨ t = s.term) → StableOk s.logst x)
    (Hunp : s.logst.unpersisted = [])
    (Hnw : ∀ pv t, p = .self pv t → s.role = .preCandidate → uint.Z s.term + 1 < 2 ^ 64)
    (Hghoff : s.gh.unst = false) (Hpf : PreFacts md s) (Htie : md.Tie c s)
    (Hpre : ∀ ce (m' : MessageM), p = .applyAck ce → m'.Type' = MsgStorageApplyResp →
      md.Pre c m' ce s)
    -- (2026-11-12, trace-check step 4, `hAdv`; until then `s.gh.tr = none`) the node's trace mode,
    -- and at a traced node the term's and the receipts' bounds
    (dl : List EntryM) (Hgtr : s.gh.tr = γ.reTrace)
    (HtB : γ.reTrace ≠ none →
      uint.Z s.term + 1 < traceNumBound ∧ receiptBound GF + γ.reBoot.length ≤ traceNumBound) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        ownStepGhost γ md c id s ∗ msgIn ml DFrac.discard st ∗ pendingRel γ id W st p ∗ £ 1 ∗
        -- (2026-11-01, durability stage II (k), fix C) the cut batch's fragments (*enter*'s)
        durFrags γ id W ∗
        -- (step 4) the trace capability
        rnTrace γ r id c dl s }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState) (md' : GMode), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ ownStepGhost γ md' c id s' ∗ rnTrace γ r id c dl s' ∗
        ⌜NStateWf s' ∧ md.StepOut c id st.msg s s' md' ∧ st.msg.Type' ≠ MsgSnap ∧
         ((∀ ce, p ≠ .applyAck ce) → st.msg.Type' ≠ MsgStorageApplyResp) ∧
         s'.logst.applying = s.logst.applying ∧
         s'.logst.unpersisted = s.logst.unpersisted ∧ s'.logst.snap = s.logst.snap ∧
         uint.Z s.term ≤ uint.Z s'.term ∧
         PendStep p s s' ∧
         s'.logst.prev = s.logst.prev ∧ logStoreRec s'.logst = logStoreRec s.logst ∧
         s'.logst.storage = s.logst.storage ∧ s'.prevote = s.prevote ∧ s'.gh = s.gh ∧
         -- (2026-10-17) no message of the queue makes a pre-candidate (`PreCandStep`)
         (s'.role = .preCandidate → s.role = .preCandidate ∧ s'.term = s.term) ∧
         -- (2026-10-25, T-M M2b) and a pre-candidate's campaign guard kept (`PreGuardF.step`)
         (∀ fp, PreGuardF fp s → PreGuardF fp s') ∧
         -- (D19i part 1) the floor kept, `applied` not moved back, and moved up to an apply
         -- acknowledgement's last entry
         s'.logst.fl = s.logst.fl ∧ uint.Z s.logst.applied ≤ uint.Z s'.logst.applied ∧
         (∀ ce, p = .applyAck ce → ∀ e, ce.getLast? = some e →
            uint.Z e.Index' ≤ uint.Z s'.logst.applied) ∧
         -- (2026-10-28, stage U0) a non-follower with a snapshot pending afterwards was one
         SnapRoleBack s s' ∧
         -- (2026-10-28, stage U3) an append acknowledgement does not move `applied`
         (st.msg.Type' = MsgStorageAppendResp → s'.logst.applied = s.logst.applied) ∧
         -- (2026-11-01, durability stage II (m)) `offsetInProgress` not moved back
         uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress ∧
         -- (2026-12-01, #66 T3, helper s) the log grown only by entries of the node's term
         LogG s s' ∧
         -- (session bp7) a follower stays one (`RoleUp`: no queued message is a campaign's)
         (s.role = .follower → s'.role = .follower)⌝ }} := by
  iintro %Φ ⟨#Hinit, Hphys, Hghost, Hmin, Hp, Hlc, #Hfrg, Hrntr⟩ HΦ
  imod rdCred_zero_upd (GF := GF) γ with Hcr
  cases p with
  | self pv t =>
    rcases st with ⟨m, ents, sn, ctx, rsp⟩
    unfold pendingRel
    icases Hp with ⟨%Hsm, #Hraft0, Htk⟩
    ihave #Hraft := Hraft0 $$ Hfrg
    obtain ⟨⟨Hty, Hfr, Hto, Hnz, Hen, Hcn, Hrj⟩, rfl, rfl⟩ := Hsm
    simp only at Hty Hfr Hto Hnz Hen Hcn Hrj ⊢
    subst Hen Hcn
    have HtyR : RespType m.Type' := Hty
    ihave #Hmsg : □ (∀ ty, ⌜mtypeOf m.Type' = some ty⌝ -∗ isMessage γ (absMsg ty m [] [])) $$ []
    · imodintro
      iintro %ty %Hty'
      iapply isRaftMsg_isMessage γ id ⟨m, [], sn, [], rsp⟩ ty Hty'
        (fun hs => mtypeOf_resp_ne_snap _ HtyR (hs ▸ Hty')) $$ Hraft
    -- (step 4) at a traced node: a type the bundle covers (`selfTok`'s `TrSent`), the numbers
    -- (`isRaftMsg_trRecv`), the token
    ihave ⟨%Htd, Htok⟩ : ⌜γ.reTrace ≠ none → AdvStepTr GF γ id s m [] []⌝ ∗
        (∀ γd, ⌜s.gh.tr = some γd⌝ -∗ recvTokOf γd m [] []) $$ [Htk]
    · icases isRaftMsg_trRecv γ id ⟨m, [], sn, [], rsp⟩ $$ Hraft with ⟨-, %Htrok, -, -⟩
      unfold selfTok
      rcases Option.eq_none_or_eq_some γ.reTrace with hg | ⟨γd, hg⟩
      · rw [hg]
        isplitr
        · ipureintro; intro h; exact absurd rfl h
        iintro %γd' %h; rw [Hgtr, hg] at h; cases h
      · rw [hg]
        icases Htk with ⟨%Hsent, Htk⟩
        have Hnpv : m.Type' ≠ MsgPreVoteResp := by
          rcases Hsent with h | ⟨h, -⟩
          · trnet_ne h
          · simp only at h; rw [h]; simp [MsgProp, MsgPreVoteResp]
        isplitr
        · ipureintro
          intro _
          obtain ⟨Hb1, Hb2⟩ := HtB (by rw [hg]; simp)
          have Ht := Hok.1
          simp only [Hnpv, decide_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at Ht
          exact ⟨Hnpv, Hb1, by omega, Hb2, Htrok, fun _ => Hfr⟩
        iintro %γd' %h
        rw [Hgtr, hg] at h; cases h
        iexact Htk
    icases ownRaftPhysC_id_nz c r id s $$ Hphys with ⟨%Hidnz, Hphys⟩
    have Hfnz : m.From' ≠ W64 0 := by rw [Hfr]; exact Hidnz
    have Hsm : StepMsg m := by
      rcases Hty with h | h | h <;> simp [StepMsg, stepMsgTypes, h]
    have HtyA : AdvTy m.Type' := by
      rcases Hty with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    iapply wp_raft_Step_adv wp_raft_Step c md γ r id s ml m [] [] sn rsp dl HtyA
      (fun h => absurd h (by not_self)) Hsm (fun _ => Hfr)
      (by not_self) (by not_self) (fun _ => ⟨Hto, Hnz⟩) (by not_self)
      (fun _ => ⟨Hto, Hnz, Hfnz, Hnw _ _ rfl⟩) (by not_self) (by not_self)
      (fun h => ⟨Hto, Hnz, Hfnz, fun Hr => by rw [Hrj h] at Hr; cases Hr⟩)
      (by not_self) (by not_self) (by not_self) (by not_self) (by not_self) (by not_self)
      (by not_self) (by not_self)
      (RestMsgOk.of_ne ⟨by not_self, by not_self, by not_self, by not_self, by not_self⟩) Hwf
      (GMode.Pre.of_facts Hpf (by not_self) (by not_self) Htie) (fun h => absurd h (by not_self))
      (PeRec.of_self Hfr) Hgtr Htd $$ [$Hinit $Hphys $Hghost $Hlc $Hrntr Hmin Hcr Htok]
    · have hP : m.Type' ≠ MsgProp := by not_self
      simp only [hP, ↓reduceIte, named]
      -- (raft-final phase 2) no transfer request: its witness is vacuous
      isplitr
      · imodintro
        iintro %h
        exact absurd h.1 (by first | not_self | msg_ne)
      -- (2026-12-01, T2 phase 4b) F3: neither an append nor a snapshot
      isplitr
      · iapply msgF3s_of_ne _ _ (by first | not_self | (rw [Hty]; simp [MsgApp, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgApp]) | msg_ne | simp [MsgApp] | decide) (by first | not_self | (rw [Hty]; simp [MsgSnap, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgSnap]) | msg_ne | simp [MsgSnap] | decide)
      isplitl [Hmin]
      · isplitl [Hmin]
        · iexact Hmin
        isplitr
        · iempintro
        isplitr
        · ipureintro; not_self
        isplitr
        · ipureintro; not_self
        isplitr
        · ipureintro; not_self
        imodintro
        iintro %ty %Hty' %_
        iapply Hmsg $$ %ty %Hty'
      isplitl [Hcr]
      · rw [ite_eq_right (by not_self)]; iexact Hcr
      isplitr [Htok]
      · imodintro
        iintro %Hc
        exfalso
        revert Hc
        not_self
      iexact Htok
    · inext
      iintro %err %s' %c' %md' ⟨Hrntr, Hphys, Hghost, %Hwf', %Hstp, %Hcc, -, %Hframe, -, %Hterm, %Hresp, -,
        %Hslg, -⟩
      have e2 := Hcc (fun h => absurd h (by not_self)); subst c'
      have Hfr' := NetFrameAk.of_self (Hframe (by not_self) (by not_self) (by not_self) (fun h => absurd h (by not_self))
        (fun _ h => absurd Hfr h)) (fun _ => Hfr)
      have Htm := Hterm (by not_self)
      iapply HΦ $$ %err %s' %md'
      iframe Hphys Hghost Hrntr
      ipureintro
      refine ⟨Hwf', Hstp, by not_self, fun _ => by not_self, Hfr'.1, Hfr'.2.2.1, Hfr'.2.1, Htm.1, ?_,
        Hfr'.2.2.2.1, Hfr'.2.2.2.2.1, Hfr'.2.2.2.2.2.1, Hfr'.2.2.2.2.2.2.1, Hfr'.2.2.2.2.2.2.2.1, ?role,
        fun _ => PreGuardF.step Htm, Hfr'.2.2.2.2.2.2.2.2.1, Hfr'.2.2.2.2.2.2.2.2.2, (fun _ h => by cases h),
        Htm.2.2.2.2.2.2.1, fun h => absurd h (by not_self), Htm.2.2.2.1 (by not_self),
        Hslg.2 (by not_self) (by not_self),
        RoleUp.fol_keep Htm.2.2.2.2.2.2.2 (by not_self) (by not_self)⟩
      case role =>
        intro h
        obtain ⟨Ht, Hor⟩ := Htm.2.2.2.2.2.1 h
        exact ⟨(Hor.resolve_right (by not_self)).1, Ht⟩
      show SelfStep _ _ s s'
      refine ⟨fun hpv => ?_, fun hpv => ?_⟩
      · -- a vote or append response
        have hnpv : m.Type' ≠ MsgPreVoteResp := by
          intro h; simp [h] at hpv
        refine ⟨Htm.2.2.1 (by not_self) hnpv (by not_self), fun Hlt => Hresp.1 ?_ Hlt⟩
        rcases Hty with h | h | h
        · exact .inr h
        · exact .inl h
        · exact absurd h hnpv
      · -- a pre-vote response
        exact Hresp.2 (by simpa using hpv)
  | appendAck t b e sn =>
    obtain ⟨Hsn0, Hsok0⟩ := Hack t b e sn rfl
    subst Hsn0
    unfold pendingRel
    icases Hp with ⟨%Hm, -⟩
    have Hm' : st = _ := Hm
    subst Hm'
    obtain ⟨Hle, -⟩ := Hok
    -- the acknowledged entry, if any (`Index` `0` otherwise: no `stableTo`): the caller's
    have Hsok' : (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Term' = W64 0 ∨
        (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Term' = s.term →
        (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Index' ≠ W64 0 →
        StableOk (ackLog s.logst none)
          ⟨(appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).LogTerm',
            (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Index'⟩ := by
      intro ht hi
      cases e with
      | none => exact absurd rfl hi
      | some x => exact Hsok0 x rfl ht
    -- (step 4) at a traced node: the term's bound; no number, no token (an untyped message)
    have Htd : γ.reTrace ≠ none →
        AdvStepTr GF γ id s (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)) [] [] := fun hne => by
      obtain ⟨Hb1, Hb2⟩ := HtB hne
      refine ⟨by msg_ne, Hb1, ?_, Hb2, ?_, by msg_ne⟩
      · simp only [appendAckM]; omega
      · intro ty h
        rw [show mtypeOf (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Type' = none from rfl] at h
        cases h
    ihave Htok : ∀ γd, ⌜s.gh.tr = some γd⌝ -∗
        recvTokOf γd (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)) [] [] $$ []
    · iintro %γd %_
      iunfold recvTokOf
      iintro %ty %h
      rw [show mtypeOf (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Type' = none from rfl] at h
      exact absurd h.1 (by simp)
    iapply wp_raft_Step_adv wp_raft_Step c md γ r id s ml (appendAckM id t (e.getD ⟨W64 0, W64 0⟩))
      [] [] none [] dl (.inr (.inr (.inr (.inl rfl)))) (fun _ => rfl)
      (by simp [StepMsg, stepMsgTypes, appendAckM]) (fun h => absurd h (by msg_ne))
      (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
      (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
      (fun _ => ⟨(fun _ h => by cases h), Hle, Hsok', Hghoff⟩) (by msg_ne) (by msg_ne) (by msg_ne)
      (RestMsgOk.of_ne ⟨by msg_ne, by msg_ne, by msg_ne, by msg_ne, by msg_ne⟩) Hwf
      (GMode.Pre.of_facts Hpf (by msg_ne) (by msg_ne) Htie) (fun h => absurd h (by msg_ne))
      (PeRec.of_ne (by msg_ne) (by msg_ne)) Hgtr Htd $$ [$Hinit $Hphys $Hghost $Hlc $Hrntr Hmin Hcr Htok]
    · have hP : (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Type' ≠ MsgProp := by msg_ne
      simp only [hP, ↓reduceIte, named]
      have Hty0 : mtypeOf (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Type' = none := rfl
      -- (raft-final phase 2) no transfer request: its witness is vacuous
      isplitr
      · imodintro
        iintro %h
        exact absurd h.1 (by first | not_self | msg_ne)
      -- (2026-12-01, T2 phase 4b) F3: neither an append nor a snapshot
      isplitr
      · iapply msgF3s_of_ne _ _ (by first | not_self | (rw [Hty]; simp [MsgApp, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgApp]) | msg_ne | simp [MsgApp] | decide) (by first | not_self | (rw [Hty]; simp [MsgSnap, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgSnap]) | msg_ne | simp [MsgSnap] | decide)
      isplitl [Hmin]
      · isplitl [Hmin]
        · iexact Hmin
        isplitr
        · iempintro
        isplitr
        · ipureintro; msg_ne
        isplitr
        · ipureintro; msg_ne
        isplitr
        · ipureintro; msg_ne
        imodintro
        iintro %ty %Hty
        rw [Hty0] at Hty
        cases Hty
      isplitl [Hcr]
      · simp [appendAckM, MsgStorageAppendResp, MsgReadIndex]; iexact Hcr
      isplitr [Htok]
      · imodintro
        iintro %Hc
        exfalso
        revert Hc
        msg_ne
      iexact Htok
    · inext
      iintro %err %s' %c' %md' ⟨Hrntr, Hphys, Hghost, %Hwf', %Hstp, %Hcc, %Hloc, -, -, %Hterm, -, -,
        %Hslg, -⟩
      have e2 := Hcc (fun _ => rfl); subst c'
      obtain ⟨Hfr, Hap, -, Hapa⟩ := Hloc.1 (fun _ => rfl) (.inr (.inl rfl))
      iapply HΦ $$ %err %s' %md'
      iframe Hphys Hghost Hrntr
      ipureintro
      exact ⟨Hwf', Hstp, by msg_ne, fun _ => by msg_ne, Hap (fun Hc => absurd Hc (by msg_ne)), Hfr.2.2.1,
        Hfr.2.2.2.1, by rw [Hfr.1]; exact Int.le_refl _, Hfr.1, Hfr.2.2.2.2.1, Hfr.2.2.2.2.2.1,
        Hfr.2.2.2.2.2.2.1, Hfr.2.2.2.2.2.2.2.1, Hfr.2.2.2.2.2.2.2.2.1,
        fun h => ⟨by rw [← Hfr.2.2.2.2.2.2.2.2.2.1]; exact h, Hfr.1⟩,
        fun _ => PreGuardF.step (Hterm (by msg_ne)), Hfr.2.2.2.2.2.2.2.2.2.2.1, Hfr.2.2.2.2.2.2.2.2.2.2.2, (fun _ h => by cases h),
        (Hterm (by msg_ne)).2.2.2.2.2.2.1, Hapa, Hfr.2.1, Hslg.2 (by msg_ne) (by msg_ne),
        RoleUp.fol_keep (Hterm (by msg_ne)).2.2.2.2.2.2.2 (by msg_ne) (by msg_ne)⟩
  | applyAck ce =>
    unfold pendingRel
    icases Hp with ⟨%Hm, -⟩
    have Hm' : st = _ := Hm
    subst Hm'
    have Htd : γ.reTrace ≠ none → AdvStepTr GF γ id s (applyAckM id) ce [] := fun hne => by
      obtain ⟨Hb1, Hb2⟩ := HtB hne
      refine ⟨by msg_ne, Hb1, ?_, Hb2, ?_, by msg_ne⟩
      · simp only [applyAckM]; unfold traceNumBound; word
      · intro ty h
        rw [show mtypeOf (applyAckM id).Type' = none from rfl] at h
        cases h
    ihave Htok : ∀ γd, ⌜s.gh.tr = some γd⌝ -∗ recvTokOf γd (applyAckM id) ce [] $$ []
    · iintro %γd %_
      iunfold recvTokOf
      iintro %ty %h
      rw [show mtypeOf (applyAckM id).Type' = none from rfl] at h
      exact absurd h.1 (by simp)
    iapply wp_raft_Step_adv wp_raft_Step c md γ r id s ml (applyAckM id) ce [] none [] dl
      (.inr (.inr (.inr (.inr rfl)))) (fun h => absurd h (by msg_ne))
      (by simp [StepMsg, stepMsgTypes, applyAckM]) (fun h => absurd h (by msg_ne))
      (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
      (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
      (by msg_ne) (fun _ => rfl) (by msg_ne) (by msg_ne)
      (RestMsgOk.of_ne ⟨by msg_ne, by msg_ne, by msg_ne, by msg_ne, by msg_ne⟩) Hwf
      (Hpre ce _ rfl rfl) (fun h => absurd h (by msg_ne))
      (PeRec.of_ne (by msg_ne) (by msg_ne)) Hgtr Htd $$ [$Hinit $Hphys $Hghost $Hlc $Hrntr Hmin Hcr Htok]
    · have hP : (applyAckM id).Type' ≠ MsgProp := by msg_ne
      simp only [hP, ↓reduceIte, named]
      have Hty0 : mtypeOf (applyAckM id).Type' = none := rfl
      -- (raft-final phase 2) no transfer request: its witness is vacuous
      isplitr
      · imodintro
        iintro %h
        exact absurd h.1 (by first | not_self | msg_ne)
      -- (2026-12-01, T2 phase 4b) F3: neither an append nor a snapshot
      isplitr
      · iapply msgF3s_of_ne _ _ (by first | not_self | (rw [Hty]; simp [MsgApp, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgApp]) | msg_ne | simp [MsgApp] | decide) (by first | not_self | (rw [Hty]; simp [MsgSnap, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgSnap]) | msg_ne | simp [MsgSnap] | decide)
      isplitl [Hmin]
      · isplitl [Hmin]
        · iexact Hmin
        isplitr
        · iempintro
        isplitr
        · ipureintro; msg_ne
        isplitr
        · ipureintro; msg_ne
        isplitr
        · ipureintro; intro _ e He; exact Hok e He
        imodintro
        iintro %ty %Hty
        rw [Hty0] at Hty
        cases Hty
      isplitl [Hcr]
      · simp [applyAckM, MsgStorageApplyResp, MsgReadIndex]; iexact Hcr
      isplitr [Htok]
      · imodintro
        iintro %Hc
        exfalso
        revert Hc
        msg_ne
      iexact Htok
    · inext
      iintro %err %s' %c' %md' ⟨Hrntr, Hphys, Hghost, %Hwf', %Hstp, %Hcc, %Hloc, -, -, %Hterm, -, -,
        %Hslg, -⟩
      have e2 := Hcc (fun h => absurd h (by msg_ne)); subst c'
      obtain ⟨Hfr, Hap, Happ, -⟩ := Hloc.1 (fun h => absurd h (by msg_ne)) (.inr (.inr rfl))
      iapply HΦ $$ %err %s' %md'
      iframe Hphys Hghost Hrntr
      ipureintro
      exact ⟨Hwf', Hstp, by msg_ne, fun h => absurd rfl (h ce), Hap (fun _ e He => (Hok e He).2), Hfr.2.2.1,
        Hfr.2.2.2.1, by rw [Hfr.1]; exact Int.le_refl _, Hfr.1, Hfr.2.2.2.2.1, Hfr.2.2.2.2.2.1,
        Hfr.2.2.2.2.2.2.1, Hfr.2.2.2.2.2.2.2.1, Hfr.2.2.2.2.2.2.2.2.1,
        fun h => ⟨by rw [← Hfr.2.2.2.2.2.2.2.2.2.1]; exact h, Hfr.1⟩,
        fun _ => PreGuardF.step (Hterm (by msg_ne)), Hfr.2.2.2.2.2.2.2.2.2.2.1, Hfr.2.2.2.2.2.2.2.2.2.2.2,
        fun ce' h => by injection h with h; subst h; exact Happ rfl,
        (Hterm (by msg_ne)).2.2.2.2.2.2.1, fun h => absurd h (by msg_ne), Hfr.2.1,
        Hslg.2 (by msg_ne) (by msg_ne),
        RoleUp.fol_keep (Hterm (by msg_ne)).2.2.2.2.2.2.2 (by msg_ne) (by msg_ne)⟩

/-- `wp_step_pending_g` at an untraced node (the snapshot `Ready`'s arm of `Advance`, untraced:
`rs.slent = none` at a traced node): no capability. -/
private theorem wp_step_pending
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (md : GMode) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (st : MsgSt) (p : Pending) (W : DurMaps)
    (Hwf : NStateWf s) (Hok : PendingOk s p)
    (Hack : ∀ t b e sn, p = .appendAck t b e sn → sn = none ∧
      ∀ x, e = some x → (t = W64 0 ∨ t = s.term) → StableOk s.logst x)
    (Hunp : s.logst.unpersisted = [])
    (Hnw : ∀ pv t, p = .self pv t → s.role = .preCandidate → uint.Z s.term + 1 < 2 ^ 64)
    (Hghoff : s.gh.unst = false) (Hpf : PreFacts md s) (Htie : md.Tie c s)
    (Hpre : ∀ ce (m' : MessageM), p = .applyAck ce → m'.Type' = MsgStorageApplyResp →
      md.Pre c m' ce s)
    (HtrG : γ.reTrace = none) (Htr : s.gh.tr = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        ownStepGhost γ md c id s ∗ msgIn ml DFrac.discard st ∗ pendingRel γ id W st p ∗ £ 1 ∗
        durFrags γ id W }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState) (md' : GMode), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ ownStepGhost γ md' c id s' ∗
        ⌜NStateWf s' ∧ md.StepOut c id st.msg s s' md' ∧ st.msg.Type' ≠ MsgSnap ∧
         ((∀ ce, p ≠ .applyAck ce) → st.msg.Type' ≠ MsgStorageApplyResp) ∧
         s'.logst.applying = s.logst.applying ∧
         s'.logst.unpersisted = s.logst.unpersisted ∧ s'.logst.snap = s.logst.snap ∧
         uint.Z s.term ≤ uint.Z s'.term ∧
         PendStep p s s' ∧
         s'.logst.prev = s.logst.prev ∧ logStoreRec s'.logst = logStoreRec s.logst ∧
         s'.logst.storage = s.logst.storage ∧ s'.prevote = s.prevote ∧ s'.gh = s.gh ∧
         (s'.role = .preCandidate → s.role = .preCandidate ∧ s'.term = s.term) ∧
         (∀ fp, PreGuardF fp s → PreGuardF fp s') ∧
         s'.logst.fl = s.logst.fl ∧ uint.Z s.logst.applied ≤ uint.Z s'.logst.applied ∧
         (∀ ce, p = .applyAck ce → ∀ e, ce.getLast? = some e →
            uint.Z e.Index' ≤ uint.Z s'.logst.applied) ∧
         SnapRoleBack s s' ∧
         (st.msg.Type' = MsgStorageAppendResp → s'.logst.applied = s.logst.applied) ∧
         uint.Z s.logst.inprogress ≤ uint.Z s'.logst.inprogress ∧ LogG s s' ∧
         (s.role = .follower → s'.role = .follower)⌝ }} := by
  iintro %Φ ⟨#Hinit, Hphys, Hghost, Hmin, Hp, Hlc, #Hfrg⟩ HΦ
  ihave Hrntr := rnTrace_none (GF := GF) γ r id c [] s Htr
  iapply wp_step_pending_g wp_raft_Step γ c md r id s ml st p W Hwf Hok Hack Hunp Hnw Hghoff Hpf Htie Hpre
    [] (Htr.trans HtrG.symm) (fun h => absurd HtrG h) $$ [$Hinit $Hphys $Hghost $Hmin $Hp $Hlc $Hfrg $Hrntr]
  inext
  iintro %err %s' %md' ⟨Hphys, Hghost, -, %H⟩
  iapply HΦ $$ %err %s' %md'
  iframe Hphys Hghost
  ipureintro; exact H

/-- (2026-10-28, stage U3c) The dynamic mode's invariant (`RInv`), read off the ghost state. -/
private theorem ownStepGhost_rinv (γ : RaftNames) (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0)
    (g : RGh) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ (.dyn dec c0 h0 g) c id s ⊢
      ⌜RInv (effDec dec g.decs) c0 (rOf s g)⌝ ∗ ownStepGhost γ (.dyn dec c0 h0 g) c id s := by
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hr⟩
  iunfold ghostRest at Hr
  icases Hr with ⟨%Hnl, Hr, #Hcl⟩
  simp only [ghostRestM]
  icases Hr with ⟨%HC, #HM, #Hfr⟩
  isplitr
  · ipureintro; exact HC.2
  iunfold ownStepGhost
  iframe Hg
  iunfold ghostRest
  isplitr
  · ipureintro; exact Hnl
  iframe Hcl
  simp only [ghostRestM]
  iframe Hfr HM
  ipureintro; exact HC

/-- (2026-11-11, trace-check revision 3's N2, Probe B item 5) Dynamically, `applied` is within the
configuration index (`RInv`'s `applied_cidx`). -/
private theorem ownStepGhost_applied_le (γ : RaftNames) (md : RNMode) (g : RGh) (c : CfgM) (id : w64)
    (s : NState) :
    ownStepGhost (GF := GF) γ (md.toG g) c id s ⊢
      ⌜md.isDyn = true → uint.nat s.logst.applied ≤ g.cidx⌝ ∗ ownStepGhost γ (md.toG g) c id s := by
  cases md with
  | static => iintro H; iframe H; ipureintro; intro h; cases h
  | dyn dec c0 h0 h1 =>
    simp only [RNMode.toG]
    iintro H
    icases ownStepGhost_rinv γ dec c0 h0 g c id s $$ H with ⟨%HI, H⟩
    iframe H; ipureintro; intro _; exact HI.applied_cidx

/-- (D22 S-d3a, 2026-10-21) **A snapshot `Ready`'s acknowledgement** through `Step`'s spec, its receipt
absorbed: the storage at the pending snapshot (`sat`), in the `sapp` window, where its `stableTo`
moves stable only what the storage holds (`stableOk_of_stored_ls`), or (D22 S-d3b) after a
restore not (its `stableTo` misses, `stableOk_restored`); then `appliedSnap` (`ackSnapLog`). The
acknowledgement's `StableOk` is the caller's (`Hsok`). (2026-10-28, stage U0) `appliedSnap` switches
to the snapshot's configuration: the node is a follower (`SnapFol`, a snapshot pending), and the
snapshot (the one handed out, `NGhost.snp`, in the log's `ksn`) certified in the storage's registry
(`Hkcert`), its `ConfState` naming a node (`loanCom`): statically its certificate's static facts make
`raft.Step`'s `SnapAckOk`. (2026-10-28, stage U3c) Dynamically its certificate's dynamic clause at the
committed log `D` up to the snapshot (the loan's, `SnapLoan.dlv`: the node's full prefix up to the
snapshot's index, ending at its id) makes `SnapAckDyn`, with `applied` below the snapshot's index and,
with nothing else pending, the snapshot at the boundary (the caller's, `Hdyn`); the ghost part moves
to the snapshot's index and the fold of `D` (`StepR.applySnap`). -/
private theorem wp_step_snapack
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (t : w64) (b : entryID) (e : Option entryID) (sv : SnapshotM) (D : List EntryM)
    (Hwf : NStateWf s) (Hok : PendingOk s (.appendAck t b e (some sv)))
    (Hhit : snapHit s.logst.snap sv.Metadata'.Index' = s.logst.sat)
    (Hle : uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.prev.index')
    (Hsok : ∀ x, e = some x → (t = W64 0 ∨ t = s.term) → StableOk (ackLog s.logst (some sv)) x)
    (Hghoff : s.gh.unst = false)
    -- (D22 S-d4 item 3) the storage's extent (`SnpExt`) and the snapshot handed out
    (Hsxp : s.logst.snap ≠ none → s.logst.lent = false →
      uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.sxt)
    (Hkxp : ∀ k, s.gh.snp = some k → uint.Z k.sid.index' ≤ uint.Z sv.Metadata'.Index')
    -- (U0) the configuration's switch: a follower, the snapshot handed out, naming a node
    (Hrole : s.role = .follower) (Hpnd : s.logst.snap ≠ none)
    (Hsnp0 : s.gh.snp = some (snapTrip sv sv.Metadata'.ConfState'.lists))
    (Hhas : ∃ x, sv.Metadata'.ConfState'.lists.Has x)
    -- (U3c) dynamically: `applied` below the snapshot's index, the snapshot at the boundary with
    -- nothing else pending, the committed log `D` up to it ending at its id, and its `ConfState` no
    -- auto-leave one
    (Hdyn : md.isDyn = true →
      uint.Z s.logst.applied < uint.Z sv.Metadata'.Index' ∧
      (s.logst.snap = none ∨ snapHit s.logst.snap sv.Metadata'.Index' = true →
        sv.Metadata'.Index' = s.logst.prev.index') ∧
      D.length = uint.nat sv.Metadata'.Index' ∧ plogLast base0 D = snapId sv ∧
      uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.committed)
    -- (2026-10-28, the decision switch) dynamically `D` folds over the decisions `Ml` (the loan's,
    -- `loanDec`) to the snapshot's configuration, `Ml` among the ghost's (the caller absorbed them)
    (Ml : DecMap)
    (Hdf : ∀ D', γ.dyn = some D' → D'.fold Ml D = some (snapTrip sv sv.Metadata'.ConfState'.lists).cfgM)
    (Hsub : ∀ dec c0 h0 g, md = .dyn dec c0 h0 g → Ml ⊆ g.decs)
    -- (2026-12-04, raft boot-pending route (A)) the configuration tie (`raft.Step.spec`'s premise)
    (Htie : md.Tie c s)
    (Htr : s.gh.tr = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        ownStepGhost γ md c id s ∗
        msgIn ml DFrac.discard ⟨appendAckM id t (e.getD ⟨W64 0, W64 0⟩), [], some sv, [], []⟩ ∗
        £ 1 ∗ isCommitted γ D }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState) (md' : GMode), RET #err;
        ownRaftPhysCV (snapCfg sv sv.Metadata'.ConfState'.lists)
          (snapCfg sv sv.Metadata'.ConfState'.lists).voters r id s' ∗
        ownStepGhost γ md' (snapCfg sv sv.Metadata'.ConfState'.lists) id s' ∗
        ⌜NStateWf s' ∧ LogG s s' ∧ (md = .static → md' = .static) ∧
         (∀ dec c0 h0 g, md = .dyn dec c0 h0 g →
            md' = .dyn dec c0 h0
              ⟨uint.nat sv.Metadata'.Index', (cfgFold (effDec dec Ml) c0 D).getD g.cfg, g.fp, g.decs⟩) ∧
         -- (2026-12-04, raft boot-pending route (A)) dynamically the fold the snapshot's configuration
         -- (the `RawNode`'s tie after the acknowledgement)
         (∀ dec c0 h0 g, md = .dyn dec c0 h0 g →
            ((cfgFold (effDec dec Ml) c0 D).getD g.cfg).cfg = snapCfg sv sv.Metadata'.ConfState'.lists) ∧
         -- (session bp6) and the fold some (the ghost and the tracker meet whatever `getD`'s default)
         (∀ dec c0 h0 g, md = .dyn dec c0 h0 g → ∃ cs, cfgFold (effDec dec Ml) c0 D = some cs) ∧
         ∃ (prs : GMap w64 Loc) (pvs : GMap w64 Progress) (il : Bool), s' = { s with
           logst := ackSnapLog s.logst (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)) s.term sv,
           progress := prs, prvals := pvs, isLearner := il }⌝ }} := by
  -- (2026-11-10, Q8 stage 1 slice 11) `Step`'s untraced instance (`TracedUntracedRaftStep.lean`)
  have wp_raft_Step := raft.Step.untraced wp_raft_Step
  iintro %Φ ⟨#Hinit, Hphys, Hghost, Hmin, Hlc, #HD⟩ HΦ
  imod rdCred_zero_upd (GF := GF) γ with Hcr
  obtain ⟨Hle0, -⟩ := Hok
  -- (U0) the snapshot's certificate: in `ksn`, registered in the storage's registry
  icases ownRaftPhysC_gh c r id s $$ Hphys with ⟨%Hgh, Hphys⟩
  have Hk : snapTrip sv sv.Metadata'.ConfState'.lists ∈ s.logst.ksn := (Hgh.1.2.1.2.1 _ Hsnp0).2.1
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
  icases ownRaftLog_kcert _ _ $$ Hlog with ⟨#Hkc, Hlog⟩
  ihave Hphys := Hlogback $$ Hlog
  iunfold ksnCerts at Hkc
  ihave ⟨#Hsc, -⟩ := BigSepL.bigSepL_mem_acc Hk $$ Hkc
  iunfold ownStepGhost at Hghost
  icases Hghost with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hnlk, Hrm, #Hlink, #Hlw, #Hxw⟩
  ihave #Hok' := Hlink
  iunfold certLink at Hok'
  icases Hok' with ⟨#Hok', -⟩
  iunfold storCertOk at Hok'
  -- (U8 v2) the log's storage names are the ghost state's (`GhLogOk`)
  ihave #Hsc' : ksnCert s.gh.sn (snapTrip sv sv.Metadata'.ConfState'.lists) $$ []
  · rw [← Hgh.1.2.2]; iexact Hsc
  icases Hok' with ⟨-, #Hreg, -⟩
  imod Hreg $$ %_ %⊤ %CoPset.subseteq_top Hsc' with #HcrD
  iunfold raftSnapCertD at HcrD
  icases HcrD with ⟨#Hcr, -⟩
  iunfold raftSnapCert at Hcr
  icases Hcr with ⟨%Hl, %Hst, #Hdc, -⟩
  obtain ⟨x, Hx⟩ := Hhas
  have Hsok' : (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Term' = W64 0 ∨
      (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Term' = s.term →
      (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Index' ≠ W64 0 →
      StableOk (ackLog s.logst (some sv))
        ⟨(appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).LogTerm',
          (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Index'⟩ := by
    intro ht hi
    cases e with
    | none => exact absurd rfl hi
    | some x => exact Hsok x rfl ht
  -- the mode's acknowledgement premise and the configuration's auto-leave flag, with the ghost
  -- state closed again; dynamically `D` the full prefix up to the snapshot, its fold some
  ihave ⟨%Hmode, %HcsD, Hghost⟩ : ⌜(md.isDyn = false ∧ SnapAckOk γ id sv) ∨ SnapAckDyn md s sv⌝ ∗
      ⌜∀ dec c0 h0 g, md = .dyn dec c0 h0 g →
        g.fp.take (uint.nat sv.Metadata'.Index') = D ∧ ∃ cs, cfgFold (effDec dec Ml) c0 D = some cs ∧
          cfgFold (effDec dec g.decs) c0 D = some cs ∧
          cs.cfg = snapCfg sv sv.Metadata'.ConfState'.lists⌝ ∗
      ownStepGhost γ md c id s $$ [Hg Hrm]
  · cases md with
    | static =>
      ihave %HC : ⌜CfgStatic γ c ∧ TrackedOk γ c id⌝ $$ [Hrm]
      · simp only [ghostRestM]; iexact Hrm
      have Hdyn0 : γ.reDyn = none := HC.1.2.2
      obtain ⟨Hvs, Hout, Htr⟩ := Hst Hdyn0 x Hx
      have Hout' : sv.Metadata'.ConfState'.lists.outgoing = [] := Hout
      isplitr
      · ipureintro
        refine .inl ⟨rfl, Hl x Hx, ⟨?_, ?_, Hdyn0⟩, fun T hT => ⟨Htr T hT, (HC.2 T hT).2⟩⟩
        · exact Hvs
        · show GMap.listToSet sv.Metadata'.ConfState'.lists.outgoing = ∅
          rw [Hout']; rfl
      isplitr
      · ipureintro; intro _ _ _ _ h; cases h
      unfold ownStepGhost ghostRest
      iframe Hg Hlink Hlw Hxw
      isplitr
      · ipureintro; exact Hnlk
      simp only [ghostRestM]; ipureintro; exact HC
    | dyn dec c0 h0 g =>
      obtain ⟨Hlt, Hsnb, Hdl, Hdlast, Hic⟩ := Hdyn rfl
      simp only [ghostRestM]
      icases Hrm with ⟨%Hdgc, #HMg, #Hfr⟩
      obtain ⟨HDy, HI⟩ := Hdgc
      ihave Hghost : ownStepGhost γ (.dyn dec c0 h0 g) c id s $$ [Hg]
      · unfold ownStepGhost ghostRest
        iframe Hg Hlink Hlw Hxw
        isplitr
        · ipureintro; exact Hnlk
        simp only [ghostRestM]
        iframe Hfr HMg
        ipureintro; exact ⟨HDy, HI⟩
      -- `D`, committed and no longer than the commit index, is the full prefix up to the index
      icases ownStepGhost_deliv γ dec c0 h0 g c id s D
          (by rw [Hdl]; have := uint_nat_eq sv.Metadata'.Index'; omega) $$ HD Hghost
        with ⟨%Hpre, Hghost⟩
      have Hfl : (g.fp.length : Int) = uint.Z s.logst.prev.index' := HI.full.1
      have HlenD : D.length ≤ g.fp.length := by
        have := uint_nat_eq sv.Metadata'.Index'; omega
      have Hpfx : D <+: g.fp :=
        List.prefix_of_prefix_length_le Hpre (List.prefix_append _ _) HlenD
      have Htake : g.fp.take (uint.nat sv.Metadata'.Index') = D := by
        rw [← Hdl]; exact (List.prefix_iff_eq_take.1 Hpfx).symm
      have Hfm := Hdf _ HDy
      simp only [DynCfg.ofFold] at Hfm
      obtain ⟨cs', Hcs0, Hcs2⟩ := Option.map_eq_some_iff.1 Hfm
      have Hcs1 := cfgFold_mono (effDec_mono dec (Hsub dec c0 h0 g rfl)) Hcs0
      isplitr
      · ipureintro
        exact .inr ⟨Hl x Hx, Hlt, Hsnb, cs', by rw [Htake]; exact Hcs1, Hcs2⟩
      isplitr
      · ipureintro; intro _ _ _ _ h; cases h; exact ⟨Htake, cs', Hcs0, Hcs1, Hcs2⟩
      iexact Hghost
  have Hsnp : ∀ sv', some sv = some sv' →
      snapHit s.logst.snap sv'.Metadata'.Index' = s.logst.sat ∧
      uint.Z sv'.Metadata'.Index' ≤ uint.Z s.logst.prev.index' ∧
      s.role = .follower ∧
        ((md.isDyn = false ∧ SnapAckOk γ id sv') ∨ SnapAckDyn md s sv') ∧
      (s.logst.snap ≠ none → s.logst.lent = false →
        uint.Z sv'.Metadata'.Index' ≤ uint.Z s.logst.sxt) ∧
      (∀ k, s.gh.snp = some k → uint.Z k.sid.index' ≤ uint.Z sv'.Metadata'.Index') := by
    intro sv' hsv
    cases hsv
    exact ⟨Hhit, Hle, Hrole, Hmode, Hsxp, Hkxp⟩
  -- the mode's premise: nothing asked of a storage acknowledgement but the guard (a follower's)
  have Hgd : md.Pre c (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)) [] s := by
    cases md with
    | static => trivial
    | dyn dec c0 h0 g =>
      refine ⟨Htie, fun _ hr => absurd (hr.symm.trans Hrole) (by decide), fun h => absurd h (by msg_ne),
        fun h => absurd h (by msg_ne)⟩
  iapply wp_raft_Step c md γ r id s ml (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)) [] [] (some sv) []
    (by simp [StepMsg, stepMsgTypes, appendAckM])
    (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
    (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
    (fun _ => ⟨Hsnp, Hle0, Hsok', Hghoff⟩) (by msg_ne) (by msg_ne) (by msg_ne)
    (RestMsgOk.of_ne ⟨by msg_ne, by msg_ne, by msg_ne, by msg_ne, by msg_ne⟩) Hwf
    Hgd (fun h => absurd h (by msg_ne))
    (by tr_none) (PeRec.of_ne (by msg_ne) (by msg_ne)) $$ [$Hinit $Hphys $Hghost $Hlc Hmin Hcr]
  · have hP : (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Type' ≠ MsgProp := by msg_ne
    simp only [hP, ↓reduceIte, named]
    have Hty0 : mtypeOf (appendAckM id t (e.getD ⟨W64 0, W64 0⟩)).Type' = none := rfl
    -- (raft-final phase 2) no transfer request: its witness is vacuous
    isplitr
    · imodintro
      iintro %h
      exact absurd h.1 (by first | not_self | msg_ne)
    -- (2026-12-01, T2 phase 4b) F3: neither an append nor a snapshot
    isplitr
    · iapply msgF3s_of_ne _ _ (by first | not_self | (rw [Hty]; simp [MsgApp, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgApp]) | msg_ne | simp [MsgApp] | decide) (by first | not_self | (rw [Hty]; simp [MsgSnap, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgSnap]) | msg_ne | simp [MsgSnap] | decide)
    isplitl [Hmin]
    · isplitl [Hmin]
      · iapply msgIn_toC (movesB_false_of (by first | not_self | msg_ne | (intro Hc; simp [appendAckM, applyAckM, MsgStorageAppendResp, MsgStorageApplyResp, MsgProp, MsgApp, MsgHeartbeat, MsgReadIndex, MsgTransferLeader] at Hc)) (by first | not_self | msg_ne | (intro Hc; simp [appendAckM, applyAckM, MsgStorageAppendResp, MsgStorageApplyResp, MsgProp, MsgApp, MsgHeartbeat, MsgReadIndex, MsgTransferLeader] at Hc)) (by first | not_self | msg_ne | (intro Hc; simp [appendAckM, applyAckM, MsgStorageAppendResp, MsgStorageApplyResp, MsgProp, MsgApp, MsgHeartbeat, MsgReadIndex, MsgTransferLeader] at Hc)) (by first | not_self | msg_ne | (intro Hc; simp [appendAckM, applyAckM, MsgStorageAppendResp, MsgStorageApplyResp, MsgProp, MsgApp, MsgHeartbeat, MsgReadIndex, MsgTransferLeader] at Hc)) (by first | not_self | msg_ne | (intro Hc; simp [appendAckM, applyAckM, MsgStorageAppendResp, MsgStorageApplyResp, MsgProp, MsgApp, MsgHeartbeat, MsgReadIndex, MsgTransferLeader] at Hc))) _ _ _ $$ Hmin
      isplitr
      · iempintro
      isplitr
      · ipureintro; msg_ne
      isplitr
      · ipureintro; msg_ne
      isplitr
      · ipureintro; msg_ne
      imodintro
      iintro %ty %Hty
      rw [Hty0] at Hty
      cases Hty
    isplitl [Hcr]
    · simp [appendAckM, MsgStorageAppendResp, MsgReadIndex]; iexact Hcr
    imodintro
    iintro %Hc
    exfalso
    revert Hc
    msg_ne
  · inext
    iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Hstp, %Hcc, %Hloc, -, -, %Hterm, -, -, %Hslg, -⟩
    obtain ⟨Hc', Hs', Hmd'⟩ := Hloc.2 rfl sv rfl
    subst Hc'
    -- dynamically the configuration afterwards the fold of `D` (`RInv.cfg` at the new index)
    ihave ⟨%Hmd2, Hghost⟩ : ⌜∀ dec c0 h0 g, md = .dyn dec c0 h0 g →
        md' = .dyn dec c0 h0
          ⟨uint.nat sv.Metadata'.Index', (cfgFold (effDec dec Ml) c0 D).getD g.cfg, g.fp, g.decs⟩⌝ ∗
        ownStepGhost γ md' (snapCfg sv sv.Metadata'.ConfState'.lists) id s' $$ [Hghost]
    · cases md with
      | static => iframe Hghost; ipureintro; intro _ _ _ _ h; cases h
      | dyn dec c0 h0 g =>
        obtain ⟨cs'', rfl⟩ := Hmd' dec c0 h0 g rfl
        icases ownStepGhost_rinv γ dec c0 h0 _ _ id s' $$ Hghost with ⟨%HI', Hghost⟩
        iframe Hghost
        ipureintro
        intro _ _ _ _ h
        cases h
        obtain ⟨Htake, -⟩ := HcsD dec c0 h0 g rfl
        have Hdl := (Hdyn rfl).2.2.1
        have Hcf := HI'.cfg
        have Hle' : uint.nat sv.Metadata'.Index' ≤ g.fp.length := by
          have h2 := congrArg List.length Htake
          rw [List.length_take, Hdl] at h2; omega
        have Hfull : (g.fp ++ (toPState s').log).take (uint.nat sv.Metadata'.Index') = D := by
          rw [List.take_append_of_le_length Hle']; exact Htake
        have Hcf' : cfgFold (effDec dec g.decs) c0 D = some cs'' := by
          have h2 : cfgFold (effDec dec g.decs) c0 ((g.fp ++ (toPState s').log).take
            (uint.nat sv.Metadata'.Index')) = some cs'' := Hcf
          rw [Hfull] at h2; exact h2
        obtain ⟨-, cs, HcM, HcG, -⟩ := HcsD dec c0 h0 g rfl
        rw [HcG] at Hcf'
        rw [HcM, Option.some.inj Hcf']; rfl
    iapply HΦ $$ %err %s' %md'
    iframe Hphys Hghost
    ipureintro
    refine ⟨Hwf', Hslg.2 (by msg_ne) (by msg_ne), fun h => by subst h; exact Hstp.1, Hmd2, ?_,
      fun dec c0 h0 g hmd => (fun ⟨_, cs, HcM, _⟩ => ⟨cs, HcM⟩) (HcsD dec c0 h0 g hmd), Hs'⟩
    intro dec c0 h0 g hmd
    obtain ⟨-, cs, HcM, -, Hcc⟩ := HcsD dec c0 h0 g hmd
    rw [HcM]; exact Hcc

/-- (D22 S-d3a) What a snapshot's acknowledgement leaves of the log (`ackSnapLog`), the snapshot the
pending one, `applying` at most its index, `applied` at most `applying`: the snapshot dropped, nothing
in progress or absorbed, `applied` and `applying` at its index, the rest kept. -/
theorem ackSnapLog_facts (ls : LogState) (m : MessageM) (t : w64) (sv : SnapshotM)
    (Hsn : ls.snap = some (snapId sv))
    (Hap : uint.Z ls.applying ≤ uint.Z sv.Metadata'.Index')
    (Happ : uint.Z ls.applied ≤ uint.Z ls.applying) :
    (ackSnapLog ls m t sv).snap = none ∧ (ackSnapLog ls m t sv).sip = false ∧
    (ackSnapLog ls m t sv).sat = false ∧
    (ackSnapLog ls m t sv).applying = sv.Metadata'.Index' ∧
    (ackSnapLog ls m t sv).applied = sv.Metadata'.Index' ∧
    (ackSnapLog ls m t sv).unpersisted = ls.unpersisted ∧
    (ackSnapLog ls m t sv).prev = ls.prev ∧ logStoreRec (ackSnapLog ls m t sv) = logStoreRec ls ∧
    (ackSnapLog ls m t sv).storage = ls.storage ∧ (ackSnapLog ls m t sv).fl = ls.fl ∧
    (ackSnapLog ls m t sv).committed = ls.committed ∧ (ackSnapLog ls m t sv).lent = ls.lent := by
  -- after the window and `stableTo` (if called), every field kept but the stable part: then
  -- `stableSnapTo` hits and `appliedTo` moves both to the snapshot's index
  have key : ∀ ls1 : LogState, ls1.snap = ls.snap → ls1.applying = ls.applying →
      ls1.applied = ls.applied → ls1.unpersisted = ls.unpersisted → ls1.prev = ls.prev →
      logStoreRec ls1 = logStoreRec ls → ls1.storage = ls.storage → ls1.fl = ls.fl →
      ls1.committed = ls.committed → ls1.lent = ls.lent →
      let ls2 := logAppliedTo (logStableSnap ls1 sv.Metadata'.Index') sv.Metadata'.Index' (W64 0)
      ls2.snap = none ∧ ls2.sip = false ∧ ls2.sat = false ∧
      ls2.applying = sv.Metadata'.Index' ∧ ls2.applied = sv.Metadata'.Index' ∧
      ls2.unpersisted = ls.unpersisted ∧ ls2.prev = ls.prev ∧ logStoreRec ls2 = logStoreRec ls ∧
      ls2.storage = ls.storage ∧ ls2.fl = ls.fl ∧ ls2.committed = ls.committed ∧
      ls2.lent = ls.lent := by
    intro ls1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have Hhit : snapHit ls1.snap sv.Metadata'.Index' = true := by
      rw [h1, Hsn]; simp [snapHit, snapId]
    have Hs2 : logStableSnap ls1 sv.Metadata'.Index' =
        { ls1 with snap := none, sip := false, sapp := false, aps := true, sat := false } := by
      unfold logStableSnap; rw [if_pos Hhit]
    rw [Hs2]
    have Hmax1 : w64Max sv.Metadata'.Index' ls1.applied = sv.Metadata'.Index' := by
      apply uint_Z_inj.1
      rw [w64Max_spec, h3]; omega
    have Hmax2 : w64Max ls1.applying sv.Metadata'.Index' = sv.Metadata'.Index' := by
      apply uint_Z_inj.1
      rw [w64Max_spec, h2]; omega
    simp only [logAppliedTo, Hmax1, Hmax2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | assumption | rfl
  have Ha : (ackLog ls (some sv)).snap = ls.snap ∧ (ackLog ls (some sv)).applying = ls.applying ∧
      (ackLog ls (some sv)).applied = ls.applied ∧
      (ackLog ls (some sv)).unpersisted = ls.unpersisted ∧ (ackLog ls (some sv)).prev = ls.prev ∧
      logStoreRec (ackLog ls (some sv)) = logStoreRec ls ∧ (ackLog ls (some sv)).storage = ls.storage ∧
      (ackLog ls (some sv)).fl = ls.fl ∧ (ackLog ls (some sv)).committed = ls.committed ∧
      (ackLog ls (some sv)).lent = ls.lent := by
    unfold ackLog
    by_cases h : ls.sat = true
    · rw [if_pos h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := Ha
  unfold ackSnapLog
  cases hst : ackStableId m t with
  | none => exact key _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | some id =>
    have Hc : (logStableTo (ackLog ls (some sv)) id).snap = ls.snap ∧
        (logStableTo (ackLog ls (some sv)) id).applying = ls.applying ∧
        (logStableTo (ackLog ls (some sv)) id).applied = ls.applied ∧
        (logStableTo (ackLog ls (some sv)) id).unpersisted = ls.unpersisted ∧
        (logStableTo (ackLog ls (some sv)) id).prev = ls.prev ∧
        logStoreRec (logStableTo (ackLog ls (some sv)) id) = logStoreRec ls ∧
        (logStableTo (ackLog ls (some sv)) id).storage = ls.storage ∧
        (logStableTo (ackLog ls (some sv)) id).fl = ls.fl ∧
        (logStableTo (ackLog ls (some sv)) id).committed = ls.committed ∧
        (logStableTo (ackLog ls (some sv)) id).lent = ls.lent := by
      unfold logStableTo
      by_cases hh : StableHit (ackLog ls (some sv)) id
      · rw [if_pos hh]; exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
      · rw [if_neg hh]; exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := Hc
    exact key _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

/-- (2026-11-01, durability stage II (m)) A snapshot's acknowledgement does not move
`offsetInProgress` back (`stableTo` raises it, the rest keep it). -/
private theorem ackSnapLog_inprogress (ls : LogState) (m : MessageM) (t : w64) (sv : SnapshotM) :
    uint.Z ls.inprogress ≤ uint.Z (ackSnapLog ls m t sv).inprogress := by
  have hl : (ackLog ls (some sv)).inprogress = ls.inprogress := by
    simp only [ackLog]; split <;> rfl
  have key : ∀ X : LogState, uint.Z ls.inprogress ≤ uint.Z X.inprogress →
      uint.Z ls.inprogress ≤
        uint.Z (logAppliedTo (logStableSnap X sv.Metadata'.Index') sv.Metadata'.Index' (W64 0)).inprogress := by
    intro X hX
    show uint.Z ls.inprogress ≤ uint.Z (logStableSnap X _).inprogress
    unfold logStableSnap
    split <;> exact hX
  unfold ackSnapLog
  apply key
  split
  · unfold logStableTo
    split
    · show uint.Z ls.inprogress ≤ uint.Z (w64Max _ _)
      rw [w64Max_spec, hl]; omega
    · rw [hl]; exact Int.le_refl _
  · rw [hl]; exact Int.le_refl _

/-- The bounds of `stepsOnAdvance[:0]`, from the slice's own (`word` alone, out of the proof's
context, which is too large for its time bound). -/
private theorem slice00_ok {l c : w64} (h : 0 ≤ sint.Z l ∧ sint.Z l ≤ sint.Z c) :
    (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z c) ∧
    (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z l) := by
  word

/-- The loop's counter at its end: the slice's length. -/
private theorem loop_done_nat {n len : w64} {k : Nat} (h1 : ¬ sint.Z n < sint.Z len)
    (h2 : 0 ≤ sint.Z n ∧ sint.Z n ≤ (k : Int)) (h3 : k = sint.nat len) (h4 : 0 ≤ sint.Z len) :
    sint.nat n = k := by
  word

/-- (D22 S-d3b, 2026-10-21) **After a restore, the acknowledgement misses** (`stableHit_miss`): the
records of what the storage holds after the `Ready`'s boundary `b` and of the log, at the restored
boundary, without its entry in what the storage holds (`ackBaseW`). -/
private theorem stableHit_restored (γ : RaftNames) (id : w64) (s : NState) {md : Bool}
    (b : entryID) (Hbp : uint.Z b.index' < uint.Z s.logst.prev.index')
    (Hnb : plogTermAt b s.logst.stored s.logst.prev.index' ≠ some s.logst.prev.term') :
    ⊢ storedRecs γ b s.logst.stored -∗ ownRaftGhost (GF := GF) γ id (toPState s) md -∗
      ⌜¬ StableHit s.logst (plogLast b s.logst.stored)⌝ ∗ ownRaftGhost γ id (toPState s) md := by
  iintro #Hst Hg
  icases ownRaftGhost_storedRecs_keep γ id (toPState s) $$ Hg with ⟨Hg, #Hlr⟩
  unfold storedRecs
  icases Hst with ⟨%HwL, #HrL⟩
  icases Hlr with ⟨%HwF, #HrF⟩
  icases logRecs_agree γ _ _ _ _ $$ HrL HrF with %HRA
  iframe Hg
  ipureintro
  exact stableHit_miss HwL HwF HRA Hbp Hnb

/-- (2026-10-26, D22 J2) A snapshot's acknowledgement keeps the pending snapshot or clears it
(`logStableSnap`): what keeps its receiver-local fact (`snapLocOk_keep`). -/
theorem ackSnapLog_snap (ls : LogState) (m : MessageM) (t : w64) (sv : SnapshotM) :
    (ackSnapLog ls m t sv).snap = ls.snap ∨ (ackSnapLog ls m t sv).snap = none := by
  have hl : (ackLog ls (some sv)).snap = ls.snap := by
    simp only [ackLog]; split <;> rfl
  have hA : (match ackStableId m t with
       | some id => logStableTo (ackLog ls (some sv)) id
       | none => ackLog ls (some sv)).snap = ls.snap := by
    split
    · unfold logStableTo; split <;> exact hl
    · exact hl
  have key : ∀ X : LogState, X.snap = ls.snap →
      (logAppliedTo (logStableSnap X sv.Metadata'.Index') sv.Metadata'.Index' (W64 0)).snap = ls.snap ∨
      (logAppliedTo (logStableSnap X sv.Metadata'.Index') sv.Metadata'.Index' (W64 0)).snap = none := by
    intro X hX
    show (logStableSnap X _).snap = _ ∨ (logStableSnap X _).snap = none
    unfold logStableSnap
    split
    · exact .inr rfl
    · exact .inl hX
  unfold ackSnapLog
  exact key _ hA

/-- (D22 S-d3b) What a snapshot's acknowledgement leaves of the log after a restore (`ackSnapLog`):
the restored snapshot still pending (`stableSnapTo` misses), the `stableTo` missed (`Hmiss`),
`applied` and `applying` at the acknowledged snapshot's index, the rest kept. -/
theorem ackSnapLog_facts_miss (ls : LogState) (m : MessageM) (t : w64) (sv : SnapshotM)
    (Hhit : snapHit ls.snap sv.Metadata'.Index' = false) (Hsat : ls.sat = false)
    (Hmiss : ∀ id', ackStableId m t = some id' → ¬ StableHit ls id')
    (Hap : uint.Z ls.applying ≤ uint.Z sv.Metadata'.Index')
    (Happ : uint.Z ls.applied ≤ uint.Z ls.applying) :
    (ackSnapLog ls m t sv).snap = ls.snap ∧ (ackSnapLog ls m t sv).sip = ls.sip ∧
    (ackSnapLog ls m t sv).sat = false ∧
    (ackSnapLog ls m t sv).applying = sv.Metadata'.Index' ∧
    (ackSnapLog ls m t sv).applied = sv.Metadata'.Index' ∧
    (ackSnapLog ls m t sv).unpersisted = ls.unpersisted ∧
    (ackSnapLog ls m t sv).prev = ls.prev ∧ logStoreRec (ackSnapLog ls m t sv) = logStoreRec ls ∧
    (ackSnapLog ls m t sv).storage = ls.storage ∧ (ackSnapLog ls m t sv).fl = ls.fl ∧
    (ackSnapLog ls m t sv).committed = ls.committed ∧ (ackSnapLog ls m t sv).lent = ls.lent := by
  have Hak : ackLog ls (some sv) = ls := by simp [ackLog, Hsat]
  have Hmid : ackSnapLog ls m t sv = logAppliedTo ls sv.Metadata'.Index' (W64 0) := by
    unfold ackSnapLog
    cases hst : ackStableId m t with
    | none =>
      simp only [Hak]
      rw [logStableSnap_miss ls _ Hhit]
    | some id =>
      simp only [Hak]
      unfold logStableTo
      rw [if_neg (Hmiss id hst), logStableSnap_miss ls _ Hhit]
  rw [Hmid]
  have Hmax1 : w64Max sv.Metadata'.Index' ls.applied = sv.Metadata'.Index' := by
    apply uint_Z_inj.1
    rw [w64Max_spec]; omega
  have Hmax2 : w64Max ls.applying sv.Metadata'.Index' = sv.Metadata'.Index' := by
    apply uint_Z_inj.1
    rw [w64Max_spec]; omega
  simp only [logAppliedTo, Hmax1, Hmax2, Hsat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

private theorem advRS_some {rs : RNState} (t : w64) (ca : Nat) {l : SnapLoan} (h : rs.slent = some l) :
    advRS rs t ca = { rs with steps := [], term := t, capplied := ca, flw := false, slent := none,
                              unpersisted := [], delivered := l.dlv,
                              cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg, bpend := false } := by
  unfold advRS; rw [h]

/-- (2026-10-28, stage U3c) A follower's campaign guard holds (it is a pre-candidate's). -/
private theorem preGuardF_of_fol {fp : List EntryM} {s : NState} (h : s.role = .follower) :
    PreGuardF fp s :=
  fun _ hr => absurd (h.symm.trans hr) (by decide)

/-- (2026-10-28, stage U3c) The mode after a snapshot's acknowledgement (`wp_step_snapack`'s post), at
the `RawNode`'s level: the snapshot's index and the fold of the committed log up to it. -/
private theorem snapack_mode {mode : RNMode} {ca j : Nat} {cfg : CCState} {fp D : List EntryM}
    {ds M : DecMap} {md' : GMode}
    (h1 : mode.toG ⟨ca, cfg, fp, ds⟩ = .static → md' = .static)
    (h2 : ∀ dec c0 h0 g, mode.toG ⟨ca, cfg, fp, ds⟩ = .dyn dec c0 h0 g →
      md' = .dyn dec c0 h0 ⟨j, (cfgFold (effDec dec M) c0 D).getD g.cfg, g.fp, g.decs⟩) :
    md' = mode.toG ⟨j, mode.foldCfg M D cfg, fp, ds⟩ := by
  cases mode with
  | static => exact h1 rfl
  | dyn dec c0 h0 _ => exact h2 dec c0 h0 _ rfl

/-- (2026-12-04, raft boot-pending route (A)) The `RawNode`'s configuration tie after a snapshot's
acknowledgement (`wp_step_snapack`'s post): the fold of the committed log is the snapshot's. -/
private theorem snapack_tie {mode : RNMode} {ca : Nat} {cfg : CCState} {fp D : List EntryM}
    {ds M : DecMap} {c : CfgM}
    (h : ∀ dec c0 h0 g, mode.toG ⟨ca, cfg, fp, ds⟩ = .dyn dec c0 h0 g →
      ((cfgFold (effDec dec M) c0 D).getD g.cfg).cfg = c) :
    mode.isDyn = true → (mode.foldCfg M D cfg).cfg = c := by
  intro hd
  cases mode with
  | static => cases hd
  | dyn dec c0 h0 _ => exact h dec c0 h0 _ rfl

/-- (2026-10-28, the decision switch) `wp_step_snapack`'s inclusion of the loan's decisions. -/
private theorem subDecs_of {mode : RNMode} {ca : Nat} {cfg : CCState} {fp : List EntryM} {ds M : DecMap}
    (h : M ⊆ ds ∪ M ∨ mode.isDyn = false) :
    ∀ dec c0 h0 g, mode.toG ⟨ca, cfg, fp, ds ∪ M⟩ = .dyn dec c0 h0 g → M ⊆ g.decs := by
  intro dec c0 h0 g hg
  cases mode with
  | static => cases hg
  | dyn =>
    simp only [RNMode.toG, GMode.dyn.injEq] at hg
    obtain ⟨-, -, -, rfl⟩ := hg
    rcases h with h | h
    · exact h
    · cases h

/-- In the static mode the ghost part is irrelevant. -/
private theorem RNMode.toG_static {mode : RNMode} (h : mode.isDyn = false) (g g' : RGh) :
    mode.toG g = mode.toG g' := by
  cases mode with
  | static => rfl
  | dyn => cases h

/-- (session bp7) `ownRawNode_bootPendR` at any ghost mode, `applied` given. -/
private theorem ownRawNode_bootPendR_g (γ : RaftNames) (rs : RNState) (md : GMode) (c : CfgM)
    {V : GSet w64} (r : Loc) (id : w64) (s : NState)
    (h : rs.mode.isDyn = true → rs.bpend = true → s.role = .follower ∧
      uint.nat s.logst.applied ≤ rs.capplied ∧ rs.capplied < γ.reBoot.length ∧
      γ.reBoot.length ≤ uint.nat s.logst.committed ∧ ∀ e ∈ γ.reBoot, IsConfEnt e) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownStepGhost γ md c id s -∗
      ⌜rs.mode.isDyn = true → rs.bpend = true → BootPendR γ rs s⌝ ∗ ownRaftPhysCV c V r id s ∗
        ownStepGhost γ md c id s := by
  iintro Hphys Hghost
  cases hd : rs.mode.isDyn
  · iframe Hphys Hghost; ipureintro; intro h'; cases h'
  cases hb : rs.bpend
  · iframe Hphys Hghost; ipureintro; intro _ h'; cases h'
  obtain ⟨hf, hap, hlt, hcm, hconf⟩ := h hd hb
  icases ownRawNode_bootFol γ md c r id s rs.capplied hf hap hlt hcm hconf $$ Hphys Hghost
    with ⟨%Hbf, Hphys, Hghost⟩
  iframe Hphys Hghost
  ipureintro
  intro _ _
  exact ⟨hap, hlt, hcm, hconf, Hbf⟩

/-- (session bp7) After a snapshot's acknowledgement the fold of the committed log is some
(`wp_step_snapack`'s post), so `RNMode.foldCfg`'s default does not matter: the ghost configuration's
fold is the tracker's. -/
private theorem snapack_fold {mode : RNMode} {ca : Nat} {cfg cfg' : CCState} {fp D : List EntryM}
    {ds M : DecMap}
    (h : ∀ dec c0 h0 g, mode.toG ⟨ca, cfg, fp, ds⟩ = .dyn dec c0 h0 g →
      ∃ cs, cfgFold (effDec dec M) c0 D = some cs) :
    mode.isDyn = true → mode.foldCfg M D cfg = mode.foldCfg M D cfg' := by
  intro hd
  cases mode with
  | static => cases hd
  | dyn dec c0 h0 _ =>
    obtain ⟨cs, hcs⟩ := h dec c0 h0 _ rfl
    simp only [RNMode.foldCfg, hcs, Option.getD_some]

/-- (session bp7) The node's ghost mode at two configurations equal in the dynamic mode. -/
private theorem snapack_mode_eq {mode : RNMode} {j : Nat} {c1 c2 : CCState} {fp : List EntryM}
    {ds : DecMap} (h : mode.isDyn = true → c1 = c2) :
    mode.toG ⟨j, c1, fp, ds⟩ = mode.toG ⟨j, c2, fp, ds⟩ := by
  cases hm : mode.isDyn
  · exact RNMode.toG_static hm _ _
  · rw [h hm]

-- (raft-final phase 2) the loop's re-established invariant, past the default budget
set_option maxHeartbeats 800000 in
theorem RawNode.Advance.tracedSpec_proof
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG)) :
    RawNode.Advance.spec (GF := GF) (hG := hG) := by
  intro γ rn id rs rd Hunp0 Hunst0 Hbpd HtrT
  wp_start as H
  iNamed H
  iNamed Hrn
  have Htcb : uint.Z s.gh.tc < 2 ^ 64 := by word
  rcases Option.eq_none_or_eq_some rs.slent with hsl | ⟨l, hsl⟩
  rotate_left
  · -- (D22 S-d3a) **after a snapshot `Ready`**: the application's receipt back, absorbed; the queue
    -- is the node's own responses, then the snapshot's acknowledgement. (Step 4) An untraced node:
    -- a traced one lends no snapshot (the premise `rs.slent = none`)
    have HtrG : γ.reTrace = none := by
      rcases Option.eq_none_or_eq_some γ.reTrace with h | ⟨_, h⟩
      · exact h
      · have := (HtrT (by rw [h]; simp)).2.2
        rw [this] at hsl; cases hsl
    have HtrS : s.gh.tr = none := Hgtr.trans HtrG
    obtain ⟨Hsnp, Hss, Hcm0, Hfl0, Hstu, Haplt, Hdlp, Hdll, pre, tA, eA, Hsteq, Hpre⟩ :=
      Hloan.2.2.1 l hsl
    have Hapl := Int.le_of_lt Haplt
    -- (D22 S-d3b) the lent snapshot pending, or a later one restored past it (`LoanOk`)
    have Hsnn : s.logst.snap ≠ none := by rcases Hss with h | ⟨_, h, -⟩ <;> rw [h] <;> simp
    have Hunst : s.gh.unst = false := by rw [← Hrs_unst]; exact Hunst0
    ihave #Hdlh : iprop(isCommitted γ l.dlv ∗ loanDec γ l ∗
        ⌜(∃ x, l.snap.Metadata'.ConfState'.lists.Has x) ∧ plogLast base0 l.dlv = snapId l.snap⌝)
      $$ [Hloanc]
    · iExactEq Hloanc; unfold loanCom; rw [hsl]
    icases Hdlh with ⟨#Hdl, #HlD, %Hhas0⟩
    iunfold loanDec at HlD
    icases HlD with ⟨#HlD, %HlDf⟩
    obtain ⟨Hhas, Hdlast⟩ := Hhas0
    -- the receipt: the application's half of the snapshot, and the storage at the snapshot
    ihave Hret : snapReceipt rs.storage l rs.unpersisted $$ [Hret]
    · iExactEq Hret; unfold loanRet; rw [hsl]
    unfold snapReceipt
    icases Hret with ⟨Hsv2, #Hcomp, ⟨%eR, %HeR, #HdR⟩, HoR, HendR⟩
    ihave Hpend : iprop(ownSnapM l.ptr (DFrac.own (1 : Qp).half) l.snap ∗
        (ownSnapM l.ptr (DFrac.own 1) l.snap -∗ pendList γ id rs.bw steps rs.steps)) $$ [Hpend]
    · iExactEq Hpend; unfold lentPend; rw [hsl]
    icases Hpend with ⟨Hsv1, Hpw⟩
    ihave Hsv := ownSnapM_combine l.ptr _ _ l.snap $$ [Hsv1 Hsv2]
    · iframe Hsv1 Hsv2
    ihave Hsv : ownSnapM l.ptr (DFrac.own 1) l.snap $$ [Hsv]
    · rw [← dfrac_half_half]; iexact Hsv
    ihave Hpend := Hpw $$ Hsv
    -- the log's facts at the snapshot: the boundary, the floor
    icases ownRaftPhysC_log_same cf rnv.raft' id s $$ Hphys with ⟨Hlog0, Hback0⟩
    icases ownRaftLog_snap_facts _ _ $$ Hlog0 with ⟨%Hsf0, Hlog0⟩
    icases ownRaftLog_fl _ _ $$ Hlog0 with ⟨%Hflb0, Hlog0⟩
    ihave Hphys := Hback0 $$ Hlog0
    have Hpvs : ∀ sp, s.logst.snap = some sp → s.logst.prev = sp := fun sp h => (Hsf0.2.2.2 _ h).1
    -- the storage back: absorbed, the log at the snapshot (`sat`), the mirror's lent flag down
    icases ownRaftPhysC_log_at_snp cf rnv.raft' id s $$ Hphys with ⟨Hlog, %Hgh0, Hback⟩
    have Hlt : s.logst.lent = true := by
      rw [Hgh0.1.2.1.1, Hloan.1, hsl]; rfl
    -- (U8 v2) the snapshot the storage is at: at most the boundary, strictly unless it is the pending
    -- one (in progress: `SnpOk`), or a later one was restored past it (`LoanOk`)
    have Hsid : uint.nat (snapId l.snap).index' ≤ uint.nat s.logst.prev.index' ∧
        (s.logst.sip = false → uint.nat (snapId l.snap).index' < uint.nat s.logst.prev.index') := by
      rcases Hss with h | ⟨s2, h2, hlt, -⟩
      · rw [Hpvs _ h]
        refine ⟨Nat.le_refl _, fun hs => ?_⟩
        have := ((Hgh0.1.2.1.2.1 _ Hsnp).1 h).1
        rw [hs] at this; cases this
      · rw [Hpvs _ h2]
        have e1 := uint_nat_eq s2.index'
        have e2 := uint_nat_eq (snapId l.snap).index'
        have : uint.Z (snapId l.snap).index' < uint.Z s2.index' := hlt
        constructor <;> omega
    -- (raft-final phase 2) the snapshot index last handed out (`LogState.sg`, set to the lent
    -- snapshot's by `ownRaftLog_lend`) at most the lent snapshot's (`SnpSg`)
    have Hsg : s.logst.sg ≤ uint.nat (snapId l.snap).index' :=
      Hgh0.1.2.1.2.2.2.2.2 Hlt _ Hsnp
    have Hst' : rs.storage = s.logst.storage := Hstor.1
    have Hstd : rs.unpersisted = s.logst.stored := by rw [Hunp, Hstu]
    ihave Hlog := ownRaftLog_absorb_snap s.log s.logst (snapId l.snap) eR Hlt HeR Hsg
      (by have := Int.le_of_lt Haplt; exact this) Hsid $$ Hlog [Hcomp] [HdR] [HoR] [HendR]
    · rw [← Hst']; simp only [snapId]; iexact Hcomp
    · rw [← Hst']; simp only [snapId]; iexact HdR
    · rw [← Hst', ← Hstd]; simp only [snapId]; iexact HoR
    · rw [← Hst', ← Hstd]; simp only [snapId]; iexact HendR
    have HghN : LogGhOk { s with gh := { s.gh with slent := false, snp := s.gh.snp } }
        (logAbsorbSnap s.logst (snapId l.snap)) := by
      refine ⟨⟨fun _ => .inr Hsnn, ⟨rfl,
          fun k hk => ?_, fun _ => by show s.gh.snp ≠ none; rw [Hsnp]; simp, fun h => ?_,
          fun k hk _ => ⟨fun _ => ?_, fun h => absurd h Hsnn⟩, fun h _ _ => absurd h (by simp [logAbsorbSnap])⟩, Hgh0.1.2.2⟩,
        fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
      rotate_right
      · -- (D22 S-d4 item 3) the storage at the snapshot handed out (`sxt`)
        have hk' : s.gh.snp = some k := hk
        rw [Hsnp] at hk'; cases hk'
        show uint.Z (snapId l.snap).index' ≤ uint.Z (snapId l.snap).index'
        exact Int.le_refl _
      · obtain ⟨a, b, c⟩ := Hgh0.1.2.1.2.1 k hk
        refine ⟨fun h => ⟨(a h).1, .inr ((logAbsorbSnap_sat s.logst (snapId l.snap)).2 ⟨?_, (a h).1⟩)⟩, b, c⟩
        rw [Hsnp] at hk; cases hk
        exact h
      · -- (D22 S-d3b) the storage at the pending snapshot only for the lent one
        rcases h with h | h
        · exact Hgh0.1.2.1.2.2.2.1 (.inl h)
        · obtain ⟨Hs, -⟩ := (logAbsorbSnap_sat s.logst (snapId l.snap)).1 h
          exact ⟨_, Hsnp, Hs⟩
    ihave Hphys := Hback $$ %(logAbsorbSnap s.logst (snapId l.snap)) %false %s.gh.snp Hlog %HghN
      %(fun _ => Int.le_refl _)
      %(fun _ _ => TermsKept.of_eq rfl rfl)
    generalize Hs0 : ({ s with
        logst := logAbsorbSnap s.logst (snapId l.snap)
        gh := { s.gh with slent := false, snp := s.gh.snp } } : NState) = s0
    have Hs0f : s0.logst.applying = s.logst.applying ∧ s0.logst.unpersisted = [] ∧
        s0.logst.snap = s.logst.snap ∧ s0.logst.prev = s.logst.prev ∧
        s0.logst.stored = s.logst.stored ∧ s0.logst.storage = s.logst.storage ∧
        s0.prevote = s.prevote ∧ s0.logst.committed = s.logst.committed ∧
        s0.logst.fl = s.logst.fl ∧ s0.logst.applied = s.logst.applied ∧ s0.term = s.term ∧
        s0.role = s.role ∧ s0.gh.tc = s.gh.tc ∧ s0.gh.unst = s.gh.unst ∧
        s0.gh.outlb = s.gh.outlb ∧ s0.gh.snp = s.gh.snp ∧ s0.gh.slent = false := by
      rw [← Hs0]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- (2026-10-28, stage U4a) the storage at the snapshot: no record of its terms after it
    have Hsd0 : s0.logst.sdt = [] := by rw [← Hs0]; rfl
    ihave Hghost := ownStepGhost_congr γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id (s := s) (s' := s0)
      (by rw [← Hs0] <;> rfl) (by rw [← Hs0] <;> rfl) (by rw [← Hs0] <;> rfl) (by rw [← Hs0] <;> rfl) (by rw [← Hs0] <;> rfl)
      (by rw [← Hs0] <;> rfl) (by rw [← Hs0] <;> rfl) (by rw [← Hs0] <;> rfl) (hxt := by rw [← Hs0]) (hak := by rw [← Hs0]) (hpe := by rw [← Hs0])
      (by rw [← Hs0]) $$ Hghost
    have Hwf0 : NStateWf s0 := by rw [← Hs0]; exact Hwf
    have Hstok0 : StepsOk s0 rs.steps :=
      stepsOk_mono s s0 rs.steps Hs0f.2.2.2.2.2.2.2.2.2.2.1
        ⟨Hs0f.2.2.2.1, Hs0f.2.2.2.2.1⟩ (by rw [Hs0f.2.2.2.2.2.2.2.1]; exact Int.le_refl _)
        Hs0f.1 (by rw [Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Int.le_refl _) Hstok
    have Htrm0 : rs.term = s0.term := Htrm.trans Hs0f.2.2.2.2.2.2.2.2.2.2.1.symm
    have Htcb0 : uint.Z s0.gh.tc < 2 ^ 64 := by word
    have Hs0sn : s0.gh.sn = s.gh.sn := by rw [← Hs0]
    have Hs0tr : s0.gh.tr = none := by rw [← Hs0]; exact HtrS
    have Hs0lq : s0.gh.lq = [] := by rw [← Hs0]; exact Hglq
    have Hs0out : s.outbox = s0.outbox := by rw [← Hs0]
    have Hs0ksn : s0.logst.ksn = s.logst.ksn := by rw [← Hs0]; rfl
    have Hs0dtk : s0.logst.dtk = s.logst.dtk := by rw [← Hs0]; rfl
    have Hs0v : HsLe (hsOf s) (hsOf s0) ∧ uint.Z s.logst.inprogress ≤ uint.Z s0.logst.inprogress ∧
        LogG s s0 := by
      rw [← Hs0]; exact ⟨HsLe.refl _, Int.le_refl _, LogG.of_eq rfl rfl⟩
    clear Hs0
    wp_auto
    rw [Hasync]
    wp_auto
    ihave %Hlen := BigSepL2.bigSepL2_length $$ Hpend
    ihave %Hsl := ownSlice_len _ _ _ $$ Hsteps
    rename_i ibp
    irename: (ibp ↦ (_ : w64)) => ib
    have Hlen2 : rs.steps.length = pre.length + 1 := by rw [Hsteq]; simp
    ihave IH : iprop(∃ (n : w64) (s1 : NState) (steps1 : List Loc) (mv : Loc) (iv : w64)
        (cf1 : CfgM) (md1 : GMode),
        "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mv ∗ "ib" ∷ ibp ↦ iv ∗
        "Hphys" ∷ ownRaftPhysCV cf1 cf1.voters rnv.raft' id s1 ∗
        "Hghost" ∷ ownStepGhost γ md1 cf1 id s1 ∗
        -- (2026-10-28, stage U3c) the mode at the `RawNode`'s ghost part until the snapshot's
        -- acknowledgement, at the snapshot's index and the fold of its committed log after it
        "%Hmd1" ∷ ⌜(sint.nat n ≤ pre.length → md1 = rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩ ∧
            -- (session bp7) the `RawNode`'s tie at the current state
            RNTie γ rs gc cf s1) ∧
          (pre.length < sint.nat n → md1 = rs.mode.toG
            ⟨uint.nat l.snap.Metadata'.Index', rs.mode.foldCfg l.decs l.dlv rs.cfg, fp, ds ∪ l.decs⟩ ∧
            -- (2026-12-04, raft boot-pending route (A)) and the configuration tie at `cf1`
            (rs.mode.isDyn = true → (rs.mode.foldCfg l.decs l.dlv rs.cfg).cfg = cf1))⌝ ∗
        "Hsteps" ∷ rnv.stepsOnAdvance' ↦* steps1 ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (steps.length : Int)⌝ ∗
        "%Hsteps1" ∷ ⌜steps1.length = steps.length ∧
                      steps1.drop (sint.nat n) = steps.drop (sint.nat n)⌝ ∗
        "%Hwf1" ∷ ⌜NStateWf s1⌝ ∗
        "%Hs1" ∷ ⌜s1.logst.unpersisted = [] ∧ s1.logst.prev = s0.logst.prev ∧
                  logStoreRec s1.logst = logStoreRec s0.logst ∧
                  (sint.nat n ≤ pre.length →
                    s1.logst.applying = s0.logst.applying ∧ s1.logst.snap = s0.logst.snap) ∧
                  (pre.length < sint.nat n →
                    (rs.psnap = false → s1.logst.snap = none) ∧
                    s1.logst.applying = l.snap.Metadata'.Index' ∧
                    s1.logst.applied = l.snap.Metadata'.Index' ∧ s1.logst.sip = false ∧
                    s1.logst.sat = false ∧ s1.logst.lent = false ∧
                    -- (2026-10-26, D22 J2) the pending snapshot kept or cleared (`ackSnapLog_snap`);
                    -- (2026-11-01, durability stage II (m)) kept only if it was not the lent one
                    ((s1.logst.snap = s.logst.snap ∧
                        snapHit s.logst.snap l.snap.Metadata'.Index' = false) ∨
                      (s1.logst.snap = none ∧ s.logst.snap = some (snapId l.snap))) ∧
                    -- (U3c) a follower (it was one, a snapshot pending)
                    s1.role = .follower)⌝ ∗
        "%Hsg1" ∷ ⌜s1.logst.storage = s0.logst.storage ∧ s1.prevote = s0.prevote ∧ s1.gh = s0.gh⌝ ∗
        "%Hc1" ∷ ⌜uint.Z s0.logst.committed ≤ uint.Z s1.logst.committed⌝ ∗
        "%Hq1" ∷ ⌜SnapQueueStep (toPState s0) (toPState s1)⌝ ∗
        -- (2026-11-01, durability stage II (m)) the hard state and `offsetInProgress` not back
        "%Hph1" ∷ ⌜HsLe (hsOf s0) (hsOf s1) ∧ uint.Z s0.logst.inprogress ≤ uint.Z s1.logst.inprogress ∧
          LogG s0 s1⌝ ∗
        "%Hok1" ∷ ⌜StepsOk s1 (rs.steps.drop (sint.nat n))⌝ ∗
        "%Hsb1" ∷ ⌜SelfBound s0 (rs.steps.drop (sint.nat n))⌝ ∗
        "%Hti1" ∷ ⌜TermInv s0 s1 (rs.steps.drop (sint.nat n))⌝ ∗
        "%Hfl1" ∷ ⌜s1.logst.fl = s0.logst.fl ∧ uint.Z s0.logst.applied ≤ uint.Z s1.logst.applied⌝ ∗
        -- (2026-10-28, stage U0) the configuration `cf` until the snapshot's acknowledgement,
        -- the snapshot's after it (`appliedSnap`); a node with a snapshot pending a follower
        "%Hcf1" ∷ ⌜sint.nat n ≤ pre.length → cf1 = cf⌝ ∗
        "%Hsf1" ∷ ⌜SnapFol s1⌝ ∗
        "Hpend" ∷ pendList γ id rs.bw (steps.drop (sint.nat n)) (rs.steps.drop (sint.nat n)))
      $$ [i m ib Hphys Hghost Hsteps Hpend]
    · iexists W64 0, s0, steps, null, zero_val w64, cf, rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩
      have H0 : sint.nat (W64 0) = 0 := rfl
      rw [H0, List.drop_zero, List.drop_zero]
      simp only [named]
      iframe
      ipureintro
      have Htc0 : s0.gh.tc = s.gh.tc := Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.1
      have Htie0 : RNTie γ rs gc cf s0 :=
        RNTie.mono Hcftie rfl rfl rfl rfl (fun _ _ h => BootPendR.mono h rfl
          (by rw [Hs0f.2.2.2.2.2.2.2.2.2.1]; exact h.1) (by rw [Hs0f.2.2.2.2.2.2.2.1]; exact Nat.le_refl _)
          ⟨Hs0f.2.2.2.2.2.2.2.2.2.2.2.1.trans h.2.2.2.2.1, .inr (by rw [Hs0f.2.2.1]; exact Hsnn)⟩)
      refine ⟨⟨fun _ => ⟨by first | rfl | trivial, Htie0⟩, fun h => absurd h (by omega)⟩, by word,
        ⟨trivial, trivial⟩, Hwf0,
        ⟨Hs0f.2.1, by simp, by simp, by simp,
          fun h => absurd h (by omega)⟩, by simp, Int.le_refl _, (fun _ h _ => .inl h), ⟨HsLe.refl _, Int.le_refl _, LogG.refl _⟩, Hstok0,
        stepsOk_selfBound s0 rs.steps Hstok0, ⟨Int.le_refl _, by omega, fun _ _ => rfl, ?_, ?_⟩,
        ⟨by simp, Int.le_refl _⟩, fun _ => by first | rfl | trivial,
        fun h => by
          rw [Hs0f.2.2.2.2.2.2.2.2.2.2.2.1]
          exact Hpvoff.2.2.2.2 (by rw [← Hs0f.2.2.1]; exact h)⟩
      · rw [Htc0, Hs0f.2.2.2.2.2.2.2.2.2.2.1]; exact Hpvoff.2.2.1
      · intro h
        rw [Htc0, Hs0f.2.2.2.2.2.2.2.2.2.2.1]
        exact Hpvoff.2.2.2.1 (by rw [← Hs0f.2.2.2.2.2.2.2.2.2.2.2.1]; exact h)
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.Z n < sint.Z rnv.stepsOnAdvance'.len := by
        first | exact Hif | exact of_decide_eq_true (GoGlobalContext.intoVal_inj_bool Hif)
      clear Hif
      list_elem steps (sint.nat n) as mm
      list_elem rs.steps (sint.nat n) as p
      have Hmm1 : steps1[sint.nat n]? = some mm := by
        have H := congrArg (fun l => l[0]?) Hsteps1.2
        simp only [List.getElem?_drop, Nat.add_zero] at H
        rw [H]; exact Hmm_lookup
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt⟩)]
      wp_apply (lc := 1) wp_load_slice_index rnv.stepsOnAdvance' (sint.Z n) steps1 (DFrac.own 1) mm Hn.1
        $$ [Hsteps] with Hsteps
      · iframe
        ipureintro
        exact Hmm1
      have Hnl : sint.nat n < pre.length + 1 := by
        rw [← Hlen2]; exact (List.getElem?_eq_some_iff.1 Hp_lookup).1
      -- (U0) before the snapshot's acknowledgement: still at `cf`; (U3c) and at the mode's
      have Hcfe := Hcf1 (by omega)
      subst cf1
      obtain ⟨Hmde, Htie1⟩ := Hmd1.1 (by omega)
      subst md1
      rw [drop_cons_of_lookup Hp_lookup] at Hok1 Hsb1 Hti1
      rw [drop_cons_of_lookup Hmm_lookup, drop_cons_of_lookup Hp_lookup]
      icases (BigSepL2.bigSepL2_cons (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗
          pendingRel γ id rs.bw st p))).1 $$ Hpend with ⟨⟨%st, Hmin, Hpm⟩, Hpend⟩
      have HnS : sint.nat n + 1 = sint.nat (n + W64 1) := by word
      rw [HnS] at Hok1 Hsb1 Hti1 ⊢
      obtain ⟨Hpok, Hrest⟩ := stepsOk_cons _ _ _ Hok1
      by_cases Hnp : sint.nat n < pre.length
      · -- one of the node's own responses
        have Hpp : p ∈ pre := by
          rw [Hsteq, List.getElem?_append_left Hnp] at Hp_lookup
          exact List.mem_of_getElem? Hp_lookup
        obtain ⟨pv0, t0, rfl⟩ := Hpre _ Hpp
        have Hnw1 : ∀ pv t, Pending.self pv0 t0 = .self pv t → s1.role = .preCandidate →
            uint.Z s1.term + 1 < 2 ^ 64 := by
          intro pv t _ hr
          have := Hti1.2.2.2.2 hr
          omega
        -- (U3c) a snapshot pending: a follower, whose campaign guard holds
        have Hfol1 : s1.role = .follower := Hsf1 (by
          rw [(Hs1.2.2.2.1 (by omega)).2, Hs0f.2.2.1]; exact Hsnn)
        icases ownRaftPhysC_preFacts cf rnv.raft' id s1
            (RNMode.guard_of (fun _ => preGuardF_of_fol Hfol1) rs.capplied gc) $$ Hphys
          with ⟨%Hpf1, Hphys⟩
        wp_apply wp_step_pending wp_raft_Step γ cf _ rnv.raft' id s1 mm st (.self pv0 t0) rs.bw Hwf1
          Hpok (fun _ _ _ _ h => by cases h) Hs1.1 Hnw1
          (by rw [Hsg1.2.2, Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hunst) Hpf1 (RNMode.toG_tie Htie1)
          (fun _ _ h => by cases h) HtrG
          (by tr_none) $$ [$Hphys $Hghost $Hmin $Hpm $Hlc1 $Hbw] as %err %s2 %md2 ⟨Hphys, Hghost, %Hst2⟩
        obtain ⟨Hwf2, Hout2, Hns2, Hna2, Ha2, Hu2, Hsn2, Ht2, Hps2, Hpv2, Hsd2, Hsg2, Hsg2', Hsg2'', Hrl2,
          -, Hfl2, Hap2, Hack2, Hsrb2, Hapa2, Hip2, Hlg2, -⟩ := Hst2
        have Hc12 := Hout2.commit_mono
        obtain ⟨ca', rfl, -, -, -, Hca4⟩ := RNMode.stepOut_ca Hout2 Hns2 Hapa2
        obtain rfl := Hca4 (Hna2 (fun _ h => by cases h))
        -- (session bp7) the tie at `s2`: a follower still (a snapshot pending), `BootPendR` re-derived
        have Hfol2 : s2.role = .follower := (Hsf1.step Hsrb2) (by
          rw [Hsn2, (Hs1.2.2.2.1 (by omega)).2, Hs0f.2.2.1]; exact Hsnn)
        icases ownRawNode_bootPendR γ rs gc fp ds cf rnv.raft' id s2
            (fun hd hb => BootPendR.local_step ((Htie1 hd).2.2 hb) rfl (Hfol2.trans Hfol1.symm) Hc12)
            $$ Hphys Hghost with ⟨%Hbp2, Hphys, Hghost⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt⟩)]
        wp_apply wp_store_slice_index rnv.stepsOnAdvance' (sint.Z n) steps1 (null : Loc)
          $$ [Hsteps] with Hsteps
        · iframe
          ipureintro
          constructor <;> word
        wp_for_post
        iframe
        iexists n + W64 1, s2, steps1.set (sint.Z n).toNat (null : Loc), mm, n, cf,
          rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩
        iframe
        ipureintro
        have Hle : sint.nat (n + W64 1) ≤ pre.length := by rw [← HnS]; omega
        refine ⟨⟨fun _ => ⟨rfl, RNTie.mono Htie1 rfl rfl rfl rfl (fun hd hb _ => Hbp2 hd hb)⟩,
            fun h => absurd h (by omega)⟩, by word, ⟨by rw [List.length_set]; exact Hsteps1.1, ?_⟩, Hwf2,
          ⟨Hu2.trans Hs1.1, Hpv2.trans Hs1.2.1, Hsd2.trans Hs1.2.2.1,
            fun _ => ⟨Ha2.trans (Hs1.2.2.2.1 (by omega)).1, Hsn2.trans (Hs1.2.2.2.1 (by omega)).2⟩,
            fun h => absurd h (by omega)⟩,
          ⟨Hsg2.trans Hsg1.1, Hsg2'.trans Hsg1.2.1, Hsg2''.trans Hsg1.2.2⟩,
          Int.le_trans Hc1 Hc12, Hq1.trans Hout2.snapQueue Hti1.1 Hc12,
      ⟨Hph1.1.trans (HsLe.of_step Hout2.voteLe Hc12), Int.le_trans Hph1.2.1 Hip2,
        LogG.trans Hph1.2.2 Hlg2 Hph1.1.1⟩,
          stepsOk_mono_le s1 s2 _ Ht2 ⟨Hpv2, logStoreRec_stored Hsd2⟩ Hc12 Ha2 (tc_le_of_gh Hsg2'') Hrest,
          fun pv t h => Hsb1 pv t (List.mem_cons_of_mem _ h),
          termInv_step s0 s1 s2 _ _ Hok1 Hsb1 Hti1 Ht2 Hps2 Hrl2,
          ⟨Hfl2.trans Hfl1.1, Int.le_trans Hfl1.2 Hap2⟩, fun _ => by first | rfl | trivial, Hsf1.step Hsrb2⟩
        rw [← HnS, List.drop_set_of_lt (by simp [sint.nat]), ← List.drop_drop, ← List.drop_drop,
          Hsteps1.2]
      · -- the snapshot's acknowledgement, last
        have Hne : sint.nat n = pre.length := by omega
        have Hpe : p = .appendAck tA (snapId l.snap) eA (some l.snap) := by
          rw [Hsteq, Hne] at Hp_lookup; simp at Hp_lookup; exact Hp_lookup.symm
        subst Hpe
        iunfold pendingRel at Hpm
        icases Hpm with ⟨%Hst, -⟩
        have Hst' : st = _ := Hst
        subst Hst'
        obtain ⟨Hap1, Hsn1⟩ := Hs1.2.2.2.1 (by omega)
        icases ownRaftPhysC_gh cf rnv.raft' id s1 $$ Hphys with ⟨%Hgh1, Hphys⟩
        have Hsnp1 : s1.gh.snp = some (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) := by
          rw [Hsg1.2.2, Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hsnp
        have Hsn1s : s1.logst.snap = s.logst.snap := by rw [Hsn1, Hs0f.2.2.1]
        have Hlt1 : s1.logst.lent = false := by
          rw [Hgh1.1.2.1.1, Hsg1.2.2]; exact Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        icases ownRaftPhysC_logwf cf rnv.raft' id s1 $$ Hphys with ⟨%Hlw1, Hphys⟩
        -- (U3c) what the dynamic mode's acknowledgement needs: `applied` below the snapshot's
        -- index, the index at most the commit index, the committed log up to it of its length
        have Happ1 : uint.Z s1.logst.applied < uint.Z l.snap.Metadata'.Index' := by
          have := Hlw1.1; rw [Hap1, Hs0f.1] at this; omega
        have Hcm1 : uint.Z l.snap.Metadata'.Index' ≤ uint.Z s1.logst.committed := by
          have := Hs0f.2.2.2.2.2.2.2.1; rw [this] at Hc1; omega
        have Hdlen' : l.dlv.length = uint.nat l.snap.Metadata'.Index' := by
          have := uint_nat_eq l.snap.Metadata'.Index'; omega
        -- (D22 S-d3b) the acknowledgement's facts (`ackInv`): the records of what the storage
        -- holds after the lent snapshot, and the arm
        have Hmem : Pending.appendAck tA (snapId l.snap) eA (some l.snap) ∈ rs.steps := by
          rw [Hsteq]; simp
        have HpoS := stepsOk_ack Hstok Hmem
        icases Hstrecs $$ %tA %(snapId l.snap) %eA %(some l.snap) %Hmem with ⟨#Hstr0, #Harm⟩
        ihave #Hstr1 : storedRecs γ (snapId l.snap) s1.logst.stored $$ []
        · rw [logStoreRec_stored Hs1.2.2.1, Hs0f.2.2.2.2.1]; iexact Hstr0
        have Hgt : pre.length < sint.nat (n + W64 1) := by rw [← HnS]; omega
        have Hdr : rs.steps.drop (sint.nat (n + W64 1)) = [] :=
          List.drop_eq_nil_of_le (by rw [Hlen2, ← HnS]; omega)
        iunfold ownStepGhost at Hghost
        icases Hghost with ⟨Hg, Hgr⟩
        rcases Hss with Hu | ⟨s2, Hs2, Hl2, Hps2⟩
        · -- the lent snapshot still pending: the storage at it (`sat`), the `sapp` window
          have Hsn1' : s1.logst.snap = some (snapId l.snap) := Hsn1s.trans Hu
          have Hsat1 : s1.logst.sat = true := by
            rcases ((Hgh1.1.2.1.2.1 _ Hsnp1).1 Hsn1').2 with h | h
            · rw [Hlt1] at h; cases h
            · exact h
          have Hpv1 : s1.logst.prev = snapId l.snap := by
            rw [Hs1.2.1, Hs0f.2.2.2.1]; exact Hpvs _ Hu
          have Hak : ackLog s1.logst (some l.snap) = { s1.logst with sapp := true } := by
            simp [ackLog, Hsat1]
          ihave #Hstr2 : storedRecs γ s1.logst.prev s1.logst.stored $$ []
          · rw [Hpv1]; iexact Hstr1
          icases stableOk_of_stored_ls γ id s1 (ackLog s1.logst (some l.snap)) _
              (by rw [Hak]; exact ⟨rfl, rfl, rfl⟩) rfl (.inr (by rw [Hak])) (by rw [Hak]; exact Hs1.1)
            $$ Hstr2 Hg with ⟨%Hsok, Hg⟩
          ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s1 $$ [Hg Hgr]
          · iunfold ownStepGhost; iframe Hg Hgr
          -- (2026-10-28, the decision switch) the loan's decisions join the ghost part
          icases ownStepGhost_absorbM γ rs.mode ⟨rs.capplied, gc, fp, ds⟩ cf id s1 l.decs
            $$ [$HlD $Hghost] with ⟨%Hsub, Hghost⟩
          wp_apply wp_step_snapack wp_raft_Step γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds ∪ l.decs⟩) cf rnv.raft'
            id s1 mm tA (snapId l.snap) eA l.snap l.dlv
            Hwf1 Hpok (by rw [Hsn1', Hsat1]; simp [snapHit, snapId])
            (by rw [Hpv1]; exact Int.le_refl _)
            (fun x hx _ => by rw [← (Hpok.2 x hx).1, ← Hpv1]; exact Hsok)
            (by rw [Hsg1.2.2, Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hunst)
            (fun hs hl => (Hgh1.1.2.1.2.2.2.2.1 _ Hsnp1 hl).1 hs)
            (fun k hk => by rw [Hsnp1] at hk; cases hk; exact Int.le_refl _)
            (Hsf1 (by rw [Hsn1']; simp)) (by rw [Hsn1']; simp) Hsnp1 Hhas
            (fun hd => ⟨Happ1, fun _ => by rw [Hpv1]; rfl, Hdlen', Hdlast, Hcm1⟩)
            l.decs HlDf (subDecs_of Hsub) (RNMode.toG_tie Htie1)
            (by tr_none) $$ [$Hphys $Hghost $Hmin $Hlc1 $Hdl] as %err %s2 %md2 ⟨Hphys, Hghost, %Hst2⟩
          obtain ⟨Hwf2, Hlg2, Hmds, Hmdd, Hmdc, Hmdf, prs2, pvs2, il2, Hs2⟩ := Hst2
          have Hmd2 := snapack_mode Hmds Hmdd
          have Hl2 : s2.logst =
              ackSnapLog s1.logst (appendAckM id tA (eA.getD ⟨W64 0, W64 0⟩)) s1.term l.snap := by
            rw [Hs2]
          have Hg2 : s2.gh = s1.gh := by rw [Hs2]
          have Ht2 : s2.term = s1.term := by rw [Hs2]
          have Hpv2 : s2.prevote = s1.prevote := by rw [Hs2]
          have Hr2 : s2.role = s1.role := by rw [Hs2]
          obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ :=
            ackSnapLog_facts s1.logst (appendAckM id tA (eA.getD ⟨W64 0, W64 0⟩)) s1.term
              l.snap Hsn1' (by rw [Hap1, Hs0f.1]; exact Hapl) Hlw1.1
          rw [← Hl2] at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt⟩)]
          wp_apply wp_store_slice_index rnv.stepsOnAdvance' (sint.Z n) steps1 (null : Loc)
            $$ [Hsteps] with Hsteps
          · iframe
            ipureintro
            constructor <;> word
          wp_for_post
          iframe
          iexists n + W64 1, s2, steps1.set (sint.Z n).toNat (null : Loc), mm, n,
            snapCfg l.snap l.snap.Metadata'.ConfState'.lists, md2
          iframe
          ipureintro
          have Hfe := snapack_fold (cfg' := rs.cfg) Hmdf
          refine ⟨⟨fun h => absurd h (by omega), fun _ => ⟨Hmd2.trans (snapack_mode_eq Hfe),
              fun hd => by rw [← Hfe hd]; exact snapack_tie Hmdc hd⟩⟩, by word,
            ⟨by rw [List.length_set]; exact Hsteps1.1, ?_⟩, Hwf2,
            ⟨b6.trans Hs1.1, b7.trans Hs1.2.1, b8.trans Hs1.2.2.1,
              fun h => absurd h (by omega), fun _ => ⟨fun _ => b1, b4, b5, b2, b3, b12.trans Hlt1,
                .inr ⟨b1, Hu⟩,
                Hr2.trans (Hsf1 (by rw [Hsn1']; simp))⟩⟩,
            ⟨b9.trans Hsg1.1, Hpv2.trans Hsg1.2.1, Hg2.trans Hsg1.2.2⟩,
            by rw [b11]; exact Hc1, Hq1.congr rfl rfl (by rw [Hs2]; rfl) b11,
            ⟨Hph1.1.trans (HsLe.of_eq Ht2 (by rw [Hs2]) b11),
              Int.le_trans Hph1.2.1 (by rw [Hl2]; exact ackSnapLog_inprogress _ _ _ _),
              LogG.trans Hph1.2.2 Hlg2 Hph1.1.1⟩,
            by rw [Hdr]; trivial,
            fun pv t h => Hsb1 pv t (List.mem_cons_of_mem _ h),
            termInv_step s0 s1 s2 _ _ Hok1 Hsb1 Hti1 (by rw [Ht2]; exact Int.le_refl _) Ht2
              (fun h => ⟨Hr2 ▸ h, Ht2⟩),
            ⟨by rw [b10]; exact Hfl1.1, ?_⟩, fun h => absurd h (by omega),
            fun _ => Hr2.trans (Hsf1 (by rw [Hsn1']; simp))⟩
          · rw [← HnS, List.drop_set_of_lt (by simp [sint.nat]), ← List.drop_drop, ← List.drop_drop,
              Hsteps1.2]
          · rw [b5]
            have := Hfl1.2
            have := Hlw1.1
            rw [Hap1, Hs0f.1] at this
            have := Hapl
            omega
        · -- (D22 S-d3b) a later snapshot restored: the storage shadowed (`sat` off), the
          -- acknowledgement's `stableTo` missing (`stableHit_restored`, the restore's mark)
          have Hsn1' : s1.logst.snap = some s2 := Hsn1s.trans Hs2
          have Hpv1 : s1.logst.prev = s2 := by rw [Hs1.2.1, Hs0f.2.2.2.1]; exact Hpvs _ Hs2
          have Hne2 : ∀ k, s1.gh.snp = some k → s1.logst.snap = some k.sid → False := by
            intro k hk hks
            rw [Hsnp1] at hk; cases hk
            rw [Hsn1'] at hks
            simp only [Option.some.injEq, snapTrip, snapId] at hks
            rw [hks] at Hl2; simp at Hl2
          have Hsat1 : s1.logst.sat = false := by
            cases h : s1.logst.sat
            · rfl
            · exfalso
              obtain ⟨k, hk, hks⟩ := Hgh1.1.2.1.2.2.2.1 (.inr h)
              exact Hne2 k hk hks
          have Hsip1 : s1.logst.sip = false := by
            cases h : s1.logst.sip
            · rfl
            · exfalso
              obtain ⟨k, hk, hks⟩ := Hgh1.1.2.1.2.2.2.1 (.inl h)
              exact Hne2 k hk hks
          have Hak : ackLog s1.logst (some l.snap) = s1.logst := by simp [ackLog, Hsat1]
          have Hbp1 : uint.Z (snapId l.snap).index' < uint.Z s1.logst.prev.index' := by
            rw [Hpv1]; exact Hl2
          ihave %Hnb : ⌜eA ≠ none ∧ s.term = tA →
              plogTermAt (snapId l.snap) s1.logst.stored s1.logst.prev.index' ≠
                some s1.logst.prev.term'⌝ $$ []
          · unfold ackArm
            icases Harm with (⟨%Hp, -⟩ | ⟨%Hbp, #Hb⟩)
            · exfalso
              have := Hpvs _ Hs2
              rw [Hp.1] at this
              rw [← this] at Hl2
              simp [snapId] at Hl2
            · by_cases hc : eA ≠ none ∧ s.term = tA
              · ihave #Hb' := Hb $$ %hc
                iunfold ackBaseW at Hb'
                icases Hb' with ⟨%H, -⟩
                ipureintro
                intro _
                rw [Hs1.2.1, logStoreRec_stored Hs1.2.2.1, Hs0f.2.2.2.1, Hs0f.2.2.2.2.1]
                exact H
              · ipureintro; exact fun h => absurd h hc
          ihave ⟨%Hmiss0, Hg⟩ : ⌜eA ≠ none ∧ s.term = tA →
              ¬ StableHit s1.logst (plogLast (snapId l.snap) s1.logst.stored)⌝ ∗
              ownRaftGhost γ id (toPState s1) (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩).isDyn $$ [Hg]
          · by_cases hc : eA ≠ none ∧ s.term = tA
            · icases stableHit_restored γ id s1 (snapId l.snap) Hbp1 (Hnb hc) $$ Hstr1 Hg
                with ⟨%Hm, Hg⟩
              iframe Hg; ipureintro; exact fun _ => Hm
            · iframe Hg; ipureintro; exact fun h => absurd h hc
          have Hts : s.term = s0.term := Hs0f.2.2.2.2.2.2.2.2.2.2.1.symm
          have Hnh : ∀ x, eA = some x → (tA = W64 0 ∨ tA = s1.term) → ¬ StableHit s1.logst x := by
            intro x hx ht
            have h1 := Hpok.2 x hx
            have Htn : tA = s1.term := ht.resolve_left (fun h => by have h2 := h1.2; rw [h] at h2; word)
            have Hst : s.term = tA :=
              ack_term_back HpoS.1 (by rw [Hts]; exact Hti1.1) Htn.symm
            rw [← h1.1]
            exact Hmiss0 ⟨by rw [hx]; simp, Hst⟩
          have Hmiss : ∀ id', ackStableId (appendAckM id tA (eA.getD ⟨W64 0, W64 0⟩)) s1.term =
              some id' → ¬ StableHit s1.logst id' := by
            intro id' h
            unfold ackStableId at h
            split at h
            · rename_i hc
              cases h
              cases hx : eA with
              | none => simp [hx, appendAckM] at hc
              | some x =>
                simp only [hx, Option.getD_some, appendAckM] at hc ⊢
                exact Hnh x hx hc.1
            · cases h
          ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s1 $$ [Hg Hgr]
          · iunfold ownStepGhost; iframe Hg Hgr
          -- (2026-10-28, the decision switch) the loan's decisions join the ghost part
          icases ownStepGhost_absorbM γ rs.mode ⟨rs.capplied, gc, fp, ds⟩ cf id s1 l.decs
            $$ [$HlD $Hghost] with ⟨%Hsub, Hghost⟩
          have Hhit1 : snapHit s1.logst.snap l.snap.Metadata'.Index' = false := by
            rw [Hsn1']
            simp only [snapHit, decide_eq_false_iff_not]
            intro h; rw [h] at Hl2; simp [snapId] at Hl2
          have Hsnb1 : s1.logst.snap = none ∨ snapHit s1.logst.snap l.snap.Metadata'.Index' = true →
              l.snap.Metadata'.Index' = s1.logst.prev.index' := by
            intro h
            rcases h with h | h
            · rw [Hsn1'] at h; cases h
            · rw [Hhit1] at h; cases h
          wp_apply wp_step_snapack wp_raft_Step γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds ∪ l.decs⟩) cf rnv.raft'
            id s1 mm tA (snapId l.snap) eA l.snap l.dlv
            Hwf1 Hpok (by rw [Hhit1, Hsat1])
            (by rw [Hpv1]; exact Int.le_of_lt Hl2)
            (fun x hx ht => by rw [Hak]; exact fun h => absurd h (Hnh x hx ht))
            (by rw [Hsg1.2.2, Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hunst)
            (fun hs hl => (Hgh1.1.2.1.2.2.2.2.1 _ Hsnp1 hl).1 hs)
            (fun k hk => by rw [Hsnp1] at hk; cases hk; exact Int.le_refl _)
            (Hsf1 (by rw [Hsn1']; simp)) (by rw [Hsn1']; simp) Hsnp1 Hhas
            (fun hd => ⟨Happ1, Hsnb1, Hdlen', Hdlast, Hcm1⟩)
            l.decs HlDf (subDecs_of Hsub) (RNMode.toG_tie Htie1)
            (by tr_none) $$ [$Hphys $Hghost $Hmin $Hlc1 $Hdl] as %err %s2' %md2 ⟨Hphys, Hghost, %Hst2⟩
          obtain ⟨Hwf2, Hlg2, Hmds, Hmdd, Hmdc, Hmdf, prs2, pvs2, il2, Hs2'⟩ := Hst2
          have Hmd2 := snapack_mode Hmds Hmdd
          have Hl2' : s2'.logst =
              ackSnapLog s1.logst (appendAckM id tA (eA.getD ⟨W64 0, W64 0⟩)) s1.term l.snap := by
            rw [Hs2']
          have Hg2 : s2'.gh = s1.gh := by rw [Hs2']
          have Ht2 : s2'.term = s1.term := by rw [Hs2']
          have Hpv2 : s2'.prevote = s1.prevote := by rw [Hs2']
          have Hr2 : s2'.role = s1.role := by rw [Hs2']
          obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ :=
            ackSnapLog_facts_miss s1.logst (appendAckM id tA (eA.getD ⟨W64 0, W64 0⟩)) s1.term
              l.snap Hhit1 Hsat1 Hmiss (by rw [Hap1, Hs0f.1]; exact Hapl) Hlw1.1
          rw [← Hl2'] at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt⟩)]
          wp_apply wp_store_slice_index rnv.stepsOnAdvance' (sint.Z n) steps1 (null : Loc)
            $$ [Hsteps] with Hsteps
          · iframe
            ipureintro
            constructor <;> word
          wp_for_post
          iframe
          iexists n + W64 1, s2', steps1.set (sint.Z n).toNat (null : Loc), mm, n,
            snapCfg l.snap l.snap.Metadata'.ConfState'.lists, md2
          iframe
          ipureintro
          have Hfe := snapack_fold (cfg' := rs.cfg) Hmdf
          refine ⟨⟨fun h => absurd h (by omega), fun _ => ⟨Hmd2.trans (snapack_mode_eq Hfe),
              fun hd => by rw [← Hfe hd]; exact snapack_tie Hmdc hd⟩⟩, by word,
            ⟨by rw [List.length_set]; exact Hsteps1.1, ?_⟩, Hwf2,
            ⟨b6.trans Hs1.1, b7.trans Hs1.2.1, b8.trans Hs1.2.2.1,
              fun h => absurd h (by omega),
              fun _ => ⟨(fun h => by rw [Hps2] at h; cases h), b4, b5, b2.trans Hsip1, b3,
                b12.trans Hlt1,
                .inl ⟨b1.trans Hsn1s, by rw [← Hsn1s]; exact Hhit1⟩,
                Hr2.trans (Hsf1 (by rw [Hsn1']; simp))⟩⟩,
            ⟨b9.trans Hsg1.1, Hpv2.trans Hsg1.2.1, Hg2.trans Hsg1.2.2⟩,
            by rw [b11]; exact Hc1, Hq1.congr rfl rfl (by rw [Hs2']; rfl) b11,
            ⟨Hph1.1.trans (HsLe.of_eq Ht2 (by rw [Hs2']) b11),
              Int.le_trans Hph1.2.1 (by rw [Hl2']; exact ackSnapLog_inprogress _ _ _ _),
              LogG.trans Hph1.2.2 Hlg2 Hph1.1.1⟩,
            by rw [Hdr]; trivial,
            fun pv t h => Hsb1 pv t (List.mem_cons_of_mem _ h),
            termInv_step s0 s1 s2' _ _ Hok1 Hsb1 Hti1 (by rw [Ht2]; exact Int.le_refl _) Ht2
              (fun h => ⟨Hr2 ▸ h, Ht2⟩),
            ⟨by rw [b10]; exact Hfl1.1, ?_⟩, fun h => absurd h (by omega),
            fun _ => Hr2.trans (Hsf1 (by rw [Hsn1']; simp))⟩
          · rw [← HnS, List.drop_set_of_lt (by simp [sint.nat]), ← List.drop_drop, ← List.drop_drop,
              Hsteps1.2]
          · rw [b5]
            have := Hfl1.2
            have := Hlw1.1
            rw [Hap1, Hs0f.1] at this
            have := Hapl
            omega
    · -- the loop is done: `stepsOnAdvance = stepsOnAdvance[:0]`
      have Hif' : ¬ sint.Z n < sint.Z rnv.stepsOnAdvance'.len := by
        first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
      clear Hif
      try (rw [if_pos (decide_eq_true (by rw [decide_eq_false Hif'] :
        (#(decide (sint.Z n < sint.Z rnv.stepsOnAdvance'.len)) : val) = #false))]; wp_auto)
      ihave %Hwfs := ownSlice_wf _ _ _ $$ Hsteps
      rw [ite_eq_left_of_eq_true _ _ (eq_true (slice00_ok Hwfs).1)]
      wp_auto
      icases (ownSlice_slice (W64 0) (W64 0) _ _ _ (slice00_ok Hwfs).2).1 $$ Hsteps
        with ⟨-, Hsl0, Hrest⟩
      ihave Hcap0 := ownSlice_slice_absorb_capacity _ _ (W64 0) (W64 0) (slice00_ok Hwfs).2
        $$ [$Hrest $Hsteps_cap]
      have Hsub : subslice (sint.nat (W64 0)) (sint.nat (W64 0)) steps1 = [] := by
        simp [subslice]
      rw [Hsub]
      have Hnn : sint.nat n = steps.length := loop_done_nat Hif' Hn Hsl.1 Hsl.2
      have Hgt : pre.length < sint.nat n := by rw [Hnn, Hlen, Hlen2]; omega
      obtain ⟨Hsn1, Hap1, Happ1, Hsip1, Hsat1, Hlt1, Hsk1, Hrl1⟩ := Hs1.2.2.2.2 Hgt
      -- (U3c) the configuration index after: dynamically the snapshot's, statically unmoved
      obtain ⟨CA, HCA⟩ : ∃ CA : Nat, CA = if rs.mode.isDyn then l.dlv.length else rs.capplied :=
        ⟨_, rfl⟩
      have Htie1 := (Hmd1.2 Hgt).2
      have Hmdf : md1 = rs.mode.toG ⟨CA, rs.mode.foldCfg l.decs l.dlv rs.cfg, fp, ds ∪ l.decs⟩ := by
        rw [(Hmd1.2 Hgt).1]
        cases hm : rs.mode.isDyn
        · exact RNMode.toG_static hm _ _
        · rw [HCA, if_pos hm, Hdll]; rfl
      subst md1
      ihave #Hhist' : restoredSnapHistory γ id s1.logst.ksn $$ []
      · rw [logStoreRec_ksn Hs1.2.2.1, Hs0ksn]; iexact Hhist
      ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s)
        (s' := { s1 with logst := s1.logst, gh := { s1.gh with slent := false, snp := none } })
        (by change uint.Z s.term ≤ uint.Z s1.term; rw [← Hs0f.2.2.2.2.2.2.2.2.2.2.1]; exact Hti1.1)
        ((logStoreRec_ksn Hs1.2.2.1).trans Hs0ksn)
        (by change uint.Z s.logst.committed ≤ uint.Z s1.logst.committed
            rw [← Hs0f.2.2.2.2.2.2.2.1]; exact Hc1)
        (Hq1.congr Hs0out Hs0f.2.2.2.2.2.2.2.2.2.2.1.symm rfl rfl) $$ Hledger
      ihave #Hsloc' := snapLocOk_keep γ id (Hsk1.imp And.left And.left) $$ Hsloc
      -- the snapshot handed out, acknowledged: the mirror's record of it dropped
      icases ownRaftPhysC_log_at_snp cf1 rnv.raft' id s1 $$ Hphys with ⟨Hlog1, %Hgh1, Hback1⟩
      ihave Hphys := Hback1 $$ %s1.logst %false %none Hlog1
        %(⟨⟨fun h => (by
              rw [Hsg1.2.2, Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; rw [Hunst] at h; cases h),
            SnpOk.of_none (g := { s1.gh with slent := false, snp := none }) Hlt1 rfl Hsip1 Hsat1, Hgh1.1.2.2⟩,
          fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩ :
          LogGhOk { s1 with gh := { s1.gh with slent := false, snp := none } } s1.logst)
        %(fun _ => Int.le_refl _)
        %(fun _ _ => TermsKept.of_eq rfl rfl)
      ihave Hghost := ownStepGhost_congr γ _ cf1 id (s := s1)
        (s' := { s1 with logst := s1.logst, gh := { s1.gh with slent := false, snp := none } })
        rfl rfl rfl rfl $$ Hghost
      ihave #Hstr1 : ackInv γ { rs with
              steps := [], term := s1.term, capplied := CA, flw := false, slent := none,
              unpersisted := [], delivered := l.dlv, cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg,
              bpend := false }
          { s1 with logst := s1.logst, gh := { s1.gh with slent := false, snp := none } } $$ []
      · iapply ackInv_none; intro _ _ _ _ h; cases h
      have Htc1 : s1.gh.tc = s.gh.tc := by rw [Hsg1.2.2]; exact Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.1
      have HrnflA : RNFl { rs with
              steps := [], term := s1.term, capplied := CA, flw := false, slent := none,
              unpersisted := [], delivered := l.dlv, cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg,
              bpend := false }
          { s1 with logst := s1.logst, gh := { s1.gh with slent := false, snp := none } } := by
        refine ⟨fun _ => ?_, fun h => absurd h (by show ¬ (uint.Z s1.logst.applied < _); rw [Hap1, Happ1]; omega)⟩
        show uint.Z s1.logst.fl ≤ uint.Z s1.logst.applied
        rw [Hfl1.1, Hs0f.2.2.2.2.2.2.2.2.1, Happ1]
        have := Hflb0.1
        omega
      have HloanA : LoanOk { rs with
              steps := [], term := s1.term, capplied := CA, flw := false, slent := none,
              unpersisted := [], delivered := l.dlv, cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg,
              bpend := false }
          { s1 with logst := s1.logst, gh := { s1.gh with slent := false, snp := none } } := by
        -- (2026-11-02, stage II (u)) the configuration index at most the snapshot's, below a later
        -- one pending (`CapOk`)
        have Hcl : CA ≤ l.dlv.length := by
          rw [HCA]; split
          · exact Nat.le_refl _
          · exact Hloan.2.2.2.2.1 l hsl
        have Hdl' : (l.dlv.length : Int) = uint.Z l.snap.Metadata'.Index' := by
          rw [Hdll]; have := uint_Z_nonneg l.snap.Metadata'.Index'; omega
        refine ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ h => (by cases h)⟩, fun l h => (by cases h), ?_⟩
        refine ⟨?_, ⟨fun l' (h : (none : Option SnapLoan) = some l') => by simp at h, fun _ p hp => ?_⟩⟩
        · show (CA : Int) ≤ uint.Z s1.logst.committed
          have := Hs0f.2.2.2.2.2.2.2.1
          rw [this] at Hc1
          omega
        · change s1.logst.snap = some p at hp
          show (CA : Int) ≤ uint.Z p.index' ∧ (l.dlv.length : Int) ≤ uint.Z p.index'
          rcases Hsk1 with ⟨h1, h2⟩ | ⟨h1, -⟩
          · rw [h1] at hp
            rw [hp] at h2
            rcases Hss with h | ⟨s2, h3, hlt, -⟩
            · rw [h] at hp; cases hp
              simp [snapHit, snapId] at h2
            · rw [h3] at hp; cases hp
              constructor <;> omega
          · rw [h1] at hp; cases hp
      iapply HΦ $$ %s1.term %CA
      rw [advRS_some _ _ hsl]
      isplitl
      · iapply ownRawNode_intro (Hcftie := RNTie.of_eq Htie1 rfl) γ rn id
          { rs with
              steps := [], term := s1.term, capplied := CA, flw := false, slent := none,
              unpersisted := [], delivered := l.dlv, cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg,
              bpend := false }
          { s1 with logst := s1.logst, gh := { s1.gh with slent := false, snp := none } }
          cf1 fp
          { rnv with stepsOnAdvance' :=
              slice.slice rnv.stepsOnAdvance' Loc (W64 0) (W64 0) }
          sv hprev [] Hwf1 Hin Hasync
          (by show l.dlv.length = _; rw [Hap1]; exact Hdll)
          Hs1.1.symm
          (fun h => Hsn1 h.1) trivial rfl
          ⟨by show rs.storage = _; rw [Hsg1.1, Hs0f.2.2.2.2.2.1]; exact Hstor.1,
            by show rs.sn = s1.logst.sn; rw [Hgh1.1.2.2, Hsg1.2.2, Hs0sn, ← Hgh0.1.2.2]; exact Hstor.2⟩
          (by
            refine ⟨fun _ => preGuardF_of_fol Hrl1, by show rs.tc = s1.gh.tc; rw [Htc1]; exact Hpvoff.2.1, ?_, ?_, Hsf1⟩
            · show uint.Z s1.term ≤ uint.Z s1.gh.tc
              rw [Htc1, ← Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hti1.2.2.2.1
            · intro h
              show uint.Z s1.term + 1 ≤ uint.Z s1.gh.tc
              rw [Htc1, ← Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hti1.2.2.2.2 h)
          (by show rs.outlb = _; rw [Hsg1.2.2, Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hrs_out)
          (by show rs.unst = _; rw [Hsg1.2.2, Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Hrs_unst)
          (by show uint.Z rs.clb ≤ _
              have := Hs0f.2.2.2.2.2.2.2.1; rw [this] at Hc1; exact Int.le_trans Hrs_clb Hc1)
          HrnflA HloanA
          (SdtTie.of_sdtLen Hsdt (by rw [logStoreRec_dtk Hs1.2.2.1, Hs0dtk])
            (by unfold sdtLen; rw [hsl]))
          Hrole
          (by
            have Hhs := Hs0v.1.trans Hph1.1
            refine ⟨Hphs.1.trans Hhs, Hphs.2.1.trans Hhs, fun hc => ?_, fun sid hs _ => ?_,
              Hphs.durTV.step Hhs⟩
            · have hsn1 : s1.logst.snap = none := by
                rcases hc with h | ⟨l', h, -⟩
                · exact h
                · cases h
              have hcs : SnapCond rs s := by
                rcases Hsk1 with ⟨h, -⟩ | ⟨-, h⟩
                · left; rw [← h]; exact hsn1
                · right; exact ⟨l, hsl, h⟩
              have := Hphs.2.2.1 hcs
              have := Hs0v.2.1
              have := Hph1.2.1
              show uint.Z rs.phs.Commit' < uint.Z s1.logst.inprogress
              omega
            · change s1.logst.snap = some sid at hs
              rcases Hsk1 with ⟨h, hh⟩ | ⟨h, -⟩
              · rw [h] at hs
                rw [hs] at hh
                apply Hphs.2.2.2.1 sid hs
                intro l' hl' heq
                rw [hsl] at hl'; cases hl'
                subst heq
                simp [snapHit, snapId] at hh
              · rw [h] at hs; cases hs)
          $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsl0 Hcap0 [] Hdl Hstr1 [] Hsloc' Hhist' Hledger' [Hdur] Hdd
        · iapply lentPend_none rfl; iapply pendList_nil
        · iapply loanCom_none γ rfl
        · -- (durability stage II (i)) the acknowledgement of the lent snapshot keeps `durTie`
          have Hsnk : s1.logst.snap = none → s.logst.snap = some (snapId l.snap) := by
            intro h
            rcases Hsk1 with ⟨h', -⟩ | ⟨-, h'⟩
            · obtain ⟨-, Hd, -⟩ := Hloan.2.2.1 l hsl
              rcases Hd with Hd | ⟨s2, Hd, -⟩
              · exact Hd
              · rw [← h', h] at Hd; cases Hd
            · exact h'
          iapply durTie_ack γ (rs := rs) (s := s)
            (rs' := { rs with
              steps := [], term := s1.term, capplied := CA, flw := false, slent := none,
              unpersisted := [], delivered := l.dlv, cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg,
              bpend := false })
            (s' := { s1 with logst := s1.logst, gh := { s1.gh with slent := false, snp := none } })
            rfl hsl rfl (Hs1.2.1.trans Hs0f.2.2.2.1)
            ((logStoreRec_stored Hs1.2.2.1).trans Hs0f.2.2.2.2.1) Hsnk
            (fun y hy => by
              have hy1 : s1.logst.snap = some y := hy
              rcases Hsk1 with ⟨h', hh⟩ | ⟨h', -⟩
              · have hy' : s.logst.snap = some y := by rw [← h']; exact hy1
                refine ⟨hy', fun heq => ?_⟩
                rw [hy', heq] at hh; simp [snapHit, snapId] at hh
              · rw [h'] at hy1; cases hy1)
            (Hs0v.1.trans Hph1.1).1 (Int.le_trans Hs0v.2.1 Hph1.2.1)
            (LogG.trans Hs0v.2.2 Hph1.2.2 Hs0v.1.1) $$ Hdur
      isplitr
      · ipureintro
        rw [Htrm0]
        exact ⟨Hti1.1, Hti1.2.1⟩
      isplitr
      · ipureintro
        rw [Hpvoff.2.1, ← Hs0f.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact Hti1.2.2.2.1
      ipureintro
      refine ⟨⟨(fun h => by rw [hsl] at h; cases h), fun l' h hd => ?_, fun hm => ?_⟩,
        fun h => by rw [hsl] at h; cases h⟩
      · rw [hsl] at h; cases h; rw [HCA, if_pos hd]
      · rw [HCA, if_neg (by rw [hm]; exact Bool.false_ne_true)]
  -- no snapshot `Ready`: the queue holds no snapshot acknowledgement, a non-empty one no restore
  have Hunp' : s.logst.unpersisted = [] := Hunp ▸ Hunp0 hsl
  icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hsn0, Hphys⟩
  -- (2026-10-28, the decision switch) A1's decisions join the ghost part; (raft-final, the design's
  -- A1) A1 only after a `Ready` without a snapshot
  ihave #HA1n := HA1 $$ %hsl
  iunfold cfgKeepIn at HA1n
  icases HA1n with ⟨%Ma, #HMa, %HMa⟩
  icases ownStepGhost_absorbM γ rs.mode ⟨rs.capplied, gc, fp, ds⟩ cf id s Ma
    $$ [$HMa $Hghost] with ⟨%Hsuba, Hghost⟩
  have Ha1 : ∀ dec c0 h0 h1, rs.mode = .dyn dec c0 h0 h1 →
      CfgKeep (effDec dec (ds ∪ Ma)) rs.delivered rs.capplied rs.delivered.length rs.cfg := by
    intro dec c0 h0 h1 hm
    rcases Hsuba with h | h
    · exact (HMa dec c0 h0 h1 hm).mono_dec (effDec_mono dec h)
    · rw [hm] at h; cases h
  generalize ds ∪ Ma = ds at Ha1 ⊢
  -- (2026-11-24, option D of `notes/raft-restart-confpoint.md`) dynamically, the configuration index
  -- jumps to the committed log handed out (A1: the configuration kept up to it), so that every
  -- acknowledgement of the queue, at most there, passes no entry (`ownStepGhost_cidxJump`)
  obtain ⟨cj, Hcj1, Hcj2, Hcj3, Hcj4, Hcj5⟩ : ∃ cj, rs.capplied ≤ cj ∧
      cj ≤ max rs.capplied rs.delivered.length ∧ (rs.mode = .static → cj = rs.capplied) ∧
      (rs.mode.isDyn = true → rs.delivered.length ≤ cj) ∧
      (rs.mode.isDyn = true → cj = max rs.capplied rs.delivered.length) := by
    cases hm : rs.mode with
    | static => exact ⟨rs.capplied, Nat.le_refl _, Nat.le_max_left _ _, fun _ => rfl,
        fun h => by simp [RNMode.isDyn] at h, fun h => by simp [RNMode.isDyn] at h⟩
    | dyn _ _ _ _ => exact ⟨max rs.capplied rs.delivered.length, Nat.le_max_left _ _,
        Nat.le_refl _, fun h => by simp at h, fun _ => Nat.le_max_right _ _, fun _ => rfl⟩
  icases ownRaftPhysC_logwf cf rnv.raft' id s $$ Hphys with ⟨%Hlw0, Hphys⟩
  have Hdc : rs.delivered.length ≤ uint.nat s.logst.committed := by
    have := Hlw0.2; have := uint_nat_eq s.logst.committed
    have := uint_Z_nonneg s.logst.applying; rw [Hdlen]; omega
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨cj, gc, fp, ds⟩) cf id s $$ [Hghost]
  · cases hm : rs.mode with
    | static =>
      have e : cj = rs.capplied := Hcj3 hm
      iExactEq Hghost; rw [e]
    | dyn dec c0 h0 h1 =>
      rw [hm] at Hcj5
      have hd : rs.mode.isDyn = true := by rw [hm]; rfl
      cases hb : rs.bpend
      rotate_left
      · -- (session bp7) boot-pending: nothing handed out past the configuration index (`Hbpd`), so
        -- it does not move
        have e : cj = rs.capplied := by rw [Hcj5 rfl]; exact Nat.max_eq_left (Hbpd hb hsl)
        iExactEq Hghost; rw [e]
      have Hgc : gc = rs.cfg := Hcftie.gc_eq hb hd
      subst Hgc
      ihave Hghost : ownStepGhost γ (.dyn dec c0 h0 ⟨rs.capplied, rs.cfg, fp, ds⟩) cf id s
        $$ [Hghost]
      · iExactEq Hghost; rfl
      simp only [RNMode.toG]
      icases ownStepGhost_deliv γ dec c0 h0 ⟨rs.capplied, rs.cfg, fp, ds⟩ cf id s rs.delivered
        (by have := uint_nat_eq s.logst.committed; omega)
        $$ Hdeliv Hghost with ⟨%Hpre, Hghost⟩
      rw [Hcj5 rfl]
      icases ownStepGhost_rinv γ dec c0 h0 _ cf id s $$ Hghost with ⟨%HI, Hghost⟩
      have Hb2 : max rs.capplied rs.delivered.length ≤ uint.nat s.logst.committed :=
        Nat.max_le.2 ⟨HI.cidx_commit, Hdc⟩
      have Hk : CfgKeep (effDec dec ds) (rOf s ⟨rs.capplied, rs.cfg, fp, ds⟩).full rs.capplied
          (max rs.capplied rs.delivered.length) rs.cfg := by
        rcases Nat.le_total rs.delivered.length rs.capplied with h | h
        · rw [Nat.max_eq_left h]; exact CfgKeep.of_le (Nat.le_refl _)
        · rw [Nat.max_eq_right h]
          exact (Ha1 dec c0 h0 h1 hm).prefix Hpre (Nat.le_refl _)
      iapply ownStepGhost_cidxJump γ dec c0 h0 ⟨rs.capplied, rs.cfg, fp, ds⟩ cf id s _
        (Nat.le_max_left _ _) Hb2 Hk
      iexact Hghost
  ihave Hpend := lentPend_none_elim hsl _ $$ Hpend
  iclear Hret
  wp_auto
  rw [Hasync]
  wp_auto
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hpend
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsteps
  -- the range construct's own counter `i_ptr` (Rocq's `j`) and the body's `i` share a
  -- Go name; rename the body's
  rename_i ibp
  irename: (ibp ↦ (_ : w64)) => ib
  ihave IH : iprop(∃ (n : w64) (s1 : NState) (steps1 : List Loc)
        (mv : Loc) (iv : w64) (ca : Nat),
      "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mv ∗ "ib" ∷ ibp ↦ iv ∗
      "Hphys" ∷ ownRaftPhysCV cf cf.voters rnv.raft' id s1 ∗
      "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨ca, gc, fp, ds⟩) cf id s1 ∗
      "Hsteps" ∷ rnv.stepsOnAdvance' ↦* steps1 ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (steps.length : Int)⌝ ∗
      "%Hsteps1" ∷ ⌜steps1.length = steps.length ∧
                    steps1.drop (sint.nat n) = steps.drop (sint.nat n)⌝ ∗
      "%Hwf1" ∷ ⌜NStateWf s1⌝ ∗
      "%Hs1" ∷ ⌜s1.logst.applying = s.logst.applying ∧
                s1.logst.unpersisted = s.logst.unpersisted ∧ s1.logst.snap = s.logst.snap ∧
                s1.logst.prev = s.logst.prev ∧ logStoreRec s1.logst = logStoreRec s.logst⌝ ∗
      "%Hsg1" ∷ ⌜s1.logst.storage = s.logst.storage ∧ s1.prevote = s.prevote ∧ s1.gh = s.gh⌝ ∗
      "%Hc1" ∷ ⌜uint.Z s.logst.committed ≤ uint.Z s1.logst.committed⌝ ∗
        "%Hq1" ∷ ⌜SnapQueueStep (toPState s) (toPState s1)⌝ ∗
      -- (2026-11-01, durability stage II (m)) the hard state and `offsetInProgress` not back
      "%Hph1" ∷ ⌜HsLe (hsOf s) (hsOf s1) ∧ uint.Z s.logst.inprogress ≤ uint.Z s1.logst.inprogress ∧
        LogG s s1⌝ ∗
      "%Hca" ∷ ⌜rs.capplied ≤ ca ∧ ca ≤ max rs.capplied rs.delivered.length ∧
                (rs.mode = .static → ca = rs.capplied) ∧
                (rs.mode.isDyn = true → rs.delivered.length ≤ ca)⌝ ∗
      "%Hok1" ∷ ⌜StepsOk s1 (rs.steps.drop (sint.nat n))⌝ ∗
      "%Hsb1" ∷ ⌜SelfBound s (rs.steps.drop (sint.nat n))⌝ ∗
      "%Hti1" ∷ ⌜TermInv s s1 (rs.steps.drop (sint.nat n))⌝ ∗
      -- (D19i part 1) the floor kept, `applied` not moved back, and still short of `applying`
      -- only with an acknowledgement up to it ahead
      "%Hfl1" ∷ ⌜s1.logst.fl = s.logst.fl ∧ uint.Z s.logst.applied ≤ uint.Z s1.logst.applied ∧
        (uint.Z s1.logst.applied < uint.Z s.logst.applying →
          ∃ ce e, Pending.applyAck ce ∈ rs.steps.drop (sint.nat n) ∧ ce.getLast? = some e ∧
            uint.Z s.logst.applying ≤ uint.Z e.Index')⌝ ∗
      -- (2026-10-25, T-M M2b) a pre-candidate's campaign guard kept
      "%Hpg1" ∷ ⌜∀ fp, PreGuardF fp s → PreGuardF fp s1⌝ ∗
      -- (2026-10-28, stage U0) a node with a snapshot pending a follower
      "%Hsf1" ∷ ⌜SnapFol s1⌝ ∗
      -- (session bp7) the `RawNode`'s tie at the current state
      "%Htie1" ∷ ⌜RNTie γ rs gc cf s1⌝ ∗
      "Hpend" ∷ pendList γ id rs.bw (steps.drop (sint.nat n)) (rs.steps.drop (sint.nat n)) ∗
      -- (step 4) the trace capability at the current state
      "Hrntr" ∷ rnTrace γ rnv.raft' id cf rs.delivered s1)
    $$ [i m ib Hphys Hghost Hsteps Hpend Hrntr]
  · iexists W64 0, s, steps, null, zero_val w64, cj
    have H0 : sint.nat (W64 0) = 0 := rfl
    rw [H0, List.drop_zero, List.drop_zero]
    simp only [named]
    iframe
    ipureintro
    refine ⟨by word, ⟨trivial, trivial⟩, Hwf, by simp, ⟨trivial, trivial, trivial⟩, Int.le_refl _, (fun _ h _ => .inl h),
      ⟨HsLe.refl _, Int.le_refl _, LogG.refl _⟩,
      ⟨Hcj1, Hcj2, Hcj3, Hcj4⟩,
      Hstok,
      stepsOk_selfBound s rs.steps Hstok, ⟨Int.le_refl _, by omega, fun _ _ => rfl,
      Hpvoff.2.2.1, Hpvoff.2.2.2.1⟩, ?_, fun _ h => h, Hpvoff.2.2.2.2, Hcftie⟩
    exact ⟨trivial, Int.le_refl _, Hrnfl.2⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.Z n < sint.Z rnv.stepsOnAdvance'.len := by
      first | exact Hif | exact of_decide_eq_true (GoGlobalContext.intoVal_inj_bool Hif)
    clear Hif
    -- the next pending message
    list_elem steps (sint.nat n) as mm
    list_elem rs.steps (sint.nat n) as p
    -- no snapshot handed out, so no snapshot acknowledgement queued
    have Hnoack : ∀ t b e sn, p = .appendAck t b e sn → sn = none := by
      intro t b e sn hp
      cases sn with
      | none => rfl
      | some sv =>
        exfalso
        exact (Hloan.none_noack hsl).2 t b e sv (hp ▸ List.mem_of_getElem? Hp_lookup)
    have Hpmem : p ∈ rs.steps := List.mem_of_getElem? Hp_lookup
    have Hmm1 : steps1[sint.nat n]? = some mm := by
      have H := congrArg (fun l => l[0]?) Hsteps1.2
      simp only [List.getElem?_drop, Nat.add_zero] at H
      rw [H]; exact Hmm_lookup
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt⟩)]
    wp_apply (lc := 1) wp_load_slice_index rnv.stepsOnAdvance' (sint.Z n) steps1 (DFrac.own 1) mm Hn.1
      $$ [Hsteps] with Hsteps
    · iframe
      ipureintro
      exact Hmm1
    rw [drop_cons_of_lookup Hp_lookup] at Hok1 Hsb1 Hti1 Hfl1
    rw [drop_cons_of_lookup Hmm_lookup, drop_cons_of_lookup Hp_lookup]
    icases (BigSepL2.bigSepL2_cons (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗
        pendingRel γ id rs.bw st p))).1 $$ Hpend with ⟨⟨%st, Hmin, Hpm⟩, Hpend⟩
    have HnS : sint.nat n + 1 = sint.nat (n + W64 1) := by word
    rw [HnS] at Hok1 Hsb1 Hti1 Hfl1 ⊢
    obtain ⟨Hpok, Hrest⟩ := stepsOk_cons _ _ _ Hok1
    -- a pre-candidate stepping its own pre-vote response is at `s`'s term
    have Hnw1 : ∀ pv t, p = .self pv t → s1.role = .preCandidate →
        uint.Z s1.term + 1 < 2 ^ 64 := by
      intro pv t _ hr
      have := Hti1.2.2.2.2 hr
      omega
    -- (D22 S-d3b) the acknowledgement's `StableOk`, at the state it is stepped at: with no restore
    -- since the `Ready`, by Log Matching with what the storage holds (`stableOk_of_stored`); after
    -- one, its miss (`stableHit_restored`, the restore's mark)
    ihave ⟨%Hack, Hghost⟩ : ⌜∀ t b e sn, p = .appendAck t b e sn → sn = none ∧
        ∀ x, e = some x → (t = W64 0 ∨ t = s1.term) → StableOk s1.logst x⌝ ∗
        ownStepGhost γ (rs.mode.toG ⟨ca, gc, fp, ds⟩) cf id s1 $$ [Hghost]
    · cases hp : p with
      | appendAck t b e sn =>
        have Hmem : Pending.appendAck t b e sn ∈ rs.steps := hp ▸ Hpmem
        have Hsn0 := Hnoack t b e sn hp
        subst Hsn0
        rw [hp] at Hpok
        have HpoS := stepsOk_ack Hstok Hmem
        icases Hstrecs $$ %t %b %e %none %Hmem with ⟨#Hr0, #Harm⟩
        iunfold ownStepGhost at Hghost
        icases Hghost with ⟨Hg, Hgr⟩
        unfold ackArm
        icases Harm with (⟨%Hp, -⟩ | ⟨%Hbp, #Hb⟩)
        · -- no restore: the boundary the `Ready`'s, no snapshot pending
          obtain ⟨Hpb, Hsnn⟩ := Hp
          ihave #Hr1 : storedRecs γ s1.logst.prev s1.logst.stored $$ []
          · rw [Hs1.2.2.2.1, logStoreRec_stored Hs1.2.2.2.2, Hpb]; iexact Hr0
          icases stableOk_of_stored γ id s1 _ rfl (by rw [Hs1.2.2.1]; exact Hsnn)
              (Hs1.2.1.trans Hunp') $$ Hr1 Hg with ⟨%Hsok, Hg⟩
          ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨ca, gc, fp, ds⟩) cf id s1 $$ [Hg Hgr]
          · iunfold ownStepGhost; iframe Hg Hgr
          iframe Hghost
          ipureintro
          intro t' b' e' sn' h
          cases h
          refine ⟨rfl, fun x hx _ => ?_⟩
          rw [← (Hpok.2 x hx).1, ← Hpb, ← Hs1.2.2.2.1]
          exact Hsok
        · -- a restore since: the acknowledgement misses
          ihave ⟨%Hmiss0, Hg⟩ : ⌜e ≠ none ∧ s.term = t →
              ¬ StableHit s1.logst (plogLast b s1.logst.stored)⌝ ∗
              ownRaftGhost γ id (toPState s1) (rs.mode.toG ⟨ca, gc, fp, ds⟩).isDyn $$ [Hg]
          · by_cases hc : e ≠ none ∧ s.term = t
            · ihave #Hb' := Hb $$ %hc
              iunfold ackBaseW at Hb'
              icases Hb' with ⟨%H, -⟩
              ihave #Hr1 : storedRecs γ b s1.logst.stored $$ []
              · rw [logStoreRec_stored Hs1.2.2.2.2]; iexact Hr0
              icases stableHit_restored γ id s1 b (by rw [Hs1.2.2.2.1]; exact Hbp)
                  (by rw [Hs1.2.2.2.1, logStoreRec_stored Hs1.2.2.2.2]; exact H) $$ Hr1 Hg with ⟨%Hm, Hg⟩
              iframe Hg; ipureintro; exact fun _ => Hm
            · iframe Hg; ipureintro; exact fun h => absurd h hc
          ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨ca, gc, fp, ds⟩) cf id s1 $$ [Hg Hgr]
          · iunfold ownStepGhost; iframe Hg Hgr
          iframe Hghost
          ipureintro
          intro t' b' e' sn' h
          cases h
          refine ⟨rfl, fun x hx ht Hhit => ?_⟩
          have h1 := Hpok.2 x hx
          have Htn : t = s1.term := ht.resolve_left (fun h => by have h2 := h1.2; rw [h] at h2; word)
          have Hst : s.term = t := ack_term_back HpoS.1 Hti1.1 Htn.symm
          rw [← h1.1] at Hhit
          exact absurd Hhit (Hmiss0 ⟨by rw [hx]; simp, Hst⟩)
      | self pv t =>
        iframe Hghost; ipureintro; intro _ _ _ _ h; cases h
      | applyAck ce =>
        iframe Hghost; ipureintro; intro _ _ _ _ h; cases h
    icases ownRaftPhysC_preFacts cf rnv.raft' id s1
        (RNMode.guard_of (fun h => Hpg1 fp (Hpvoff.1 h)) ca gc) $$ Hphys
      with ⟨%Hpf1, Hphys⟩
    icases ownRaftPhysC_logwf cf rnv.raft' id s1 $$ Hphys with ⟨%Hlw1, Hphys⟩
    -- A1 for the `MsgStorageApplyResp`, at the node's full log (dynamic mode)
    ihave Hres : (⌜∀ ce (m' : MessageM), p = .applyAck ce → m'.Type' = MsgStorageApplyResp →
        (rs.mode.toG ⟨ca, gc, fp, ds⟩).Pre cf m' ce s1⌝ ∗
        ownStepGhost γ (rs.mode.toG ⟨ca, gc, fp, ds⟩) cf id s1) $$ [Hghost]
    · cases hm : rs.mode with
      | static =>
        iframe Hghost
        ipureintro; intro _ _ _ _; trivial
      | dyn dec c0 h0 _ =>
        simp only [RNMode.toG]
        icases ownStepGhost_deliv γ dec c0 h0 ⟨ca, gc, fp, ds⟩ cf id s1 rs.delivered
          (by rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; rw [← Hs1.1] at *; omega)
          $$ Hdeliv Hghost with ⟨%Hpre, Hghost⟩
        iframe Hghost
        ipureintro
        intro ce m' hp hty
        subst hp
        refine ⟨by have ht := RNMode.toG_tie (ca := ca) (fp := fp) (ds := ds) Htie1; rw [hm] at ht; exact ht,
          by have H := Hpf1.1; rw [hm] at H; exact H,
          fun _ e He => ?_,
          fun h => absurd (hty.symm.trans h) (by simp [MsgStorageApplyResp, MsgProp])⟩
        have He' := (Hpok e He).2
        rw [Hs1.1] at He'
        -- (2026-11-24, option D) the index already at the committed log handed out (the jump above)
        have Hdl := Hca.2.2.2 (by rw [hm]; rfl)
        apply CfgKeep.of_le
        show uint.nat e.Index' ≤ ca
        have := uint_nat_eq e.Index'; have := uint_Z_nonneg s.logst.applying
        rw [Hdlen] at Hdl; omega
    icases Hres with ⟨%Hpre1, Hghost⟩
    -- (step 4) at a traced node, the term within the ceiling, below the trace's bound
    have HtB1 : γ.reTrace ≠ none →
        uint.Z s1.term + 1 < traceNumBound ∧ receiptBound GF + γ.reBoot.length ≤ traceNumBound := by
      intro hne
      obtain ⟨Hb, Hfit, -⟩ := HtrT hne
      have h1 := Hti1.2.2.2.1
      have h2 : rs.tc = s.gh.tc := Hpvoff.2.1
      rw [h2] at Hb
      exact ⟨by omega, Hfit⟩
    wp_apply wp_step_pending_g wp_raft_Step γ cf _ rnv.raft' id s1 mm st p rs.bw Hwf1 Hpok
      Hack (Hs1.2.1.trans Hunp') Hnw1
      (by rw [Hsg1.2.2, ← Hrs_unst]; exact Hunst0) Hpf1 (RNMode.toG_tie Htie1) Hpre1 rs.delivered
      (by rw [Hsg1.2.2]; exact Hgtr) HtB1
      $$ [$Hphys $Hghost $Hmin $Hpm $Hlc1 $Hbw $Hrntr] as %err %s2 %md2 ⟨Hphys, Hghost, Hrntr, %Hst2⟩
    obtain ⟨Hwf2, Hout2, Hns2, Hna2, Ha2, Hu2, Hsn2, Ht2, Hps2, Hpv2, Hsd2, Hsg2, Hsg2', Hsg2'', Hrl2,
      Hpg2, Hfl2, Hap2, Hack2, Hsrb2, Hapa2, Hip2, Hlg2, Hfk2⟩ := Hst2
    have Hsg2 := And.intro Hsg2 (And.intro Hsg2' Hsg2'')
    have Hd : (rs.delivered.length : Int) = uint.Z s.logst.applying := by
      rw [Hdlen]; exact Int.toNat_of_nonneg (uint_Z_nonneg _)
    have Hc12 := Hout2.commit_mono
    obtain ⟨ca', rfl, Hca1, Hca2, Hca3, -⟩ := RNMode.stepOut_ca Hout2 Hns2 Hapa2
    icases ownRaftPhysC_logwf cf rnv.raft' id s2 $$ Hphys with ⟨%Hlw2, Hphys⟩
    -- (session bp7) the tie at `s2`: a boot-pending follower stays one, `applied` within the committed
    -- log handed out, at most the configuration index (`Hbpd`)
    icases ownRawNode_bootPendR_g γ rs _ cf rnv.raft' id s2
        (fun hd hb => by
          obtain ⟨-, h2, h3, h4, hf, -⟩ := (Htie1 hd).2.2 hb
          refine ⟨Hfk2 hf, ?_, h2, ?_, h4⟩
          · have h1 : uint.Z s2.logst.applied ≤ uint.Z s.logst.applying := by
              rw [← Hs1.1, ← Ha2]; exact Hlw2.1
            have h5 := Hbpd hb hsl
            have := uint_nat_eq s2.logst.applied; have := uint_Z_nonneg s.logst.applying
            omega
          · have := uint_nat_eq s1.logst.committed; have := uint_nat_eq s2.logst.committed; omega)
        $$ Hphys Hghost with ⟨%Hbp2, Hphys, Hghost⟩
    have Htie2 : RNTie γ rs gc cf s2 := RNTie.mono Htie1 rfl rfl rfl rfl (fun hd hb _ => Hbp2 hd hb)
    -- `stepsOnAdvance[i] = nil`
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt⟩)]
    wp_apply wp_store_slice_index rnv.stepsOnAdvance' (sint.Z n) steps1 (null : Loc)
      $$ [Hsteps] with Hsteps
    · iframe
      ipureintro
      exact ⟨Hn.1, by rw [Hsteps1.1, Hsl.1]; have := Hsl.2; show sint.Z n < ((sint.Z rnv.stepsOnAdvance'.len).toNat : Int); omega⟩
    wp_for_post
    iframe
    iexists n + W64 1, s2, steps1.set (sint.Z n).toNat (null : Loc), mm, n, ca'
    iframe
    ipureintro
    refine ⟨by word, ⟨by rw [List.length_set]; exact Hsteps1.1, ?_⟩, Hwf2,
      ⟨Ha2.trans Hs1.1, Hu2.trans Hs1.2.1, Hsn2.trans Hs1.2.2.1, Hpv2.trans Hs1.2.2.2.1,
        Hsd2.trans Hs1.2.2.2.2⟩,
      ⟨Hsg2.1.trans Hsg1.1, Hsg2.2.1.trans Hsg1.2.1, Hsg2.2.2.trans Hsg1.2.2⟩,
      Int.le_trans Hc1 Hc12, Hq1.trans Hout2.snapQueue Hti1.1 Hc12,
      ⟨Hph1.1.trans (HsLe.of_step Hout2.voteLe Hc12), Int.le_trans Hph1.2.1 Hip2,
        LogG.trans Hph1.2.2 Hlg2 Hph1.1.1⟩,
      ⟨Nat.le_trans Hca.1 Hca1, ?_, fun h => (Hca3 h).trans (Hca.2.2.1 h),
        fun h => Nat.le_trans (Hca.2.2.2 h) Hca1⟩,
      stepsOk_mono_le s1 s2 _ Ht2 ⟨Hpv2, logStoreRec_stored Hsd2⟩ Hc12 Ha2 (tc_le_of_gh Hsg2.2.2) Hrest,
      fun pv t h => Hsb1 pv t (List.mem_cons_of_mem _ h),
      termInv_step s s1 s2 p _ Hok1 Hsb1 Hti1 Ht2 Hps2 Hrl2,
      ⟨Hfl2.trans Hfl1.1, Int.le_trans Hfl1.2.1 Hap2, ?_⟩, fun fp h => Hpg2 fp (Hpg1 fp h),
      Hsf1.step Hsrb2, Htie2⟩
    · rw [← HnS, List.drop_set_of_lt (by simp [sint.nat]), ← List.drop_drop, ← List.drop_drop,
        Hsteps1.2]
    · -- the configuration index stays at most the committed log handed out
      clear Hack2 Hfl1 Hfl2 Hap2
      have Happ2 : uint.Z s2.logst.applied ≤ uint.Z s.logst.applying := by
        rw [← Hs1.1, ← Ha2]; exact Hlw2.1
      have := uint_nat_eq s2.logst.applied
      have := uint_Z_nonneg s.logst.applying
      have Hd : (rs.delivered.length : Int) = uint.Z s.logst.applying := by rw [Hdlen]; omega
      omega
    · -- (D19i part 1) the acknowledgement ahead is not `p`'s, or `p` moved `applied` past it
      intro hlt
      obtain ⟨ce, e, Hm, He, Hle⟩ := Hfl1.2.2 (Int.lt_of_le_of_lt Hap2 hlt)
      rcases List.mem_cons.1 Hm with Hm | Hm
      · exact absurd (Hack2 ce Hm.symm e He) (by omega)
      · exact ⟨ce, e, Hm, He, Hle⟩
  · -- the loop is done: `stepsOnAdvance = stepsOnAdvance[:0]`
    have Hif' : ¬ sint.Z n < sint.Z rnv.stepsOnAdvance'.len := by
      first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
    clear Hif
    try (rw [if_pos (decide_eq_true (by rw [decide_eq_false Hif'] :
      (#(decide (sint.Z n < sint.Z rnv.stepsOnAdvance'.len)) : val) = #false))]; wp_auto)
    ihave %Hwfs := ownSlice_wf _ _ _ $$ Hsteps
    rw [ite_eq_left_of_eq_true _ _ (eq_true (slice00_ok Hwfs).1)]
    wp_auto
    icases (ownSlice_slice (W64 0) (W64 0) _ _ _ (slice00_ok Hwfs).2).1 $$ Hsteps
      with ⟨-, Hsl0, Hrest⟩
    ihave Hcap0 := ownSlice_slice_absorb_capacity _ _ (W64 0) (W64 0) (slice00_ok Hwfs).2
      $$ [$Hrest $Hsteps_cap]
    have Hsub : subslice (sint.nat (W64 0)) (sint.nat (W64 0)) steps1 = [] := by
      simp [subslice]
    rw [Hsub]
    ihave #Hstr1 : ackInv γ { rs with steps := [], term := s1.term, capplied := ca, flw := false } s1
        $$ []
    · iapply ackInv_none; intro _ _ _ _ h; cases h
    -- (D19i part 1) the queue stepped, `applied` is at least `applying`, so at least the floor
    have Hdrop : rs.steps.drop (sint.nat n) = [] := by
      apply List.drop_eq_nil_of_le
      have := loop_done_nat Hif' Hn Hsl.1 Hsl.2
      rw [← Hlen]
      omega
    icases ownRaftPhysC_log_same cf rnv.raft' id s1 $$ Hphys with ⟨Hlog1, Hback1⟩
    icases ownRaftLog_fl _ _ $$ Hlog1 with ⟨%Hflb1, Hlog1⟩
    ihave Hphys := Hback1 $$ Hlog1
    have Hge : uint.Z s.logst.applying ≤ uint.Z s1.logst.applied := by
      apply Int.not_lt.1
      intro h
      obtain ⟨_, _, Hm, -⟩ := Hfl1.2.2 h
      rw [Hdrop] at Hm
      simp at Hm
    have HrnflA : RNFl { rs with steps := [], term := s1.term, capplied := ca, flw := false } s1 :=
      ⟨fun _ => by have := Hflb1.1; rw [Hs1.1] at this; omega,
       fun h => absurd Hge (by rw [Hs1.1] at h; omega)⟩
    -- (2026-11-02, stage II (u)) the configuration index up to at most the committed log handed out,
    -- below the commit index and a pending snapshot (`CapOk`)
    icases ownRaftPhysC_applying cf rnv.raft' id s1 $$ Hphys with ⟨%Hac1, Hphys⟩
    have HcapA : CapOk { rs with steps := [], term := s1.term, capplied := ca, flw := false } s1 := by
      have H4 := Hloan.2.2.2
      have Hdc : (rs.delivered.length : Int) ≤ uint.Z s1.logst.committed := by
        rw [Hdlen, ← Hs1.1]; have := uint_Z_nonneg s1.logst.applying; omega
      refine ⟨?_, fun l h => (by simp only at h; rw [hsl] at h; cases h), fun _ p hp => ?_⟩
      · show (ca : Int) ≤ _
        have := H4.1; have := Hca.2.1
        omega
      · change s1.logst.snap = some p at hp
        rw [Hs1.2.2.1] at hp
        have h3 := H4.2.2 hsl p hp
        show (ca : Int) ≤ _ ∧ (rs.delivered.length : Int) ≤ _
        have := Hca.2.1
        constructor <;> omega
    have HloanA : LoanOk { rs with steps := [], term := s1.term, capplied := ca, flw := false } s1 :=
      ⟨by rw [Hsg1.2.2]; exact Hloan.1, fun h => ⟨by rw [Hsg1.2.2]; exact (Hloan.2.1 h).1,
        fun _ _ _ _ h => (by cases h)⟩, fun l h => (by simp only at h; rw [hsl] at h; cases h), HcapA⟩
    ihave #Hhist' := restoredSnapHistory_keep γ id Hs1.2.2.2.2 $$ Hhist
    ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s1) Hti1.1
      (logStoreRec_ksn Hs1.2.2.2.2) Hc1 Hq1 $$ Hledger
    ihave #Hsloc' := snapLocOk_keep γ id (.inl Hs1.2.2.1) $$ Hsloc
    icases ownRaftPhysC_sn cf rnv.raft' id s1 $$ Hphys with ⟨%Hsn1, Hphys⟩
    -- (trace-check revision 3's N2, Probe B item 5) dynamically the configuration index is at least
    -- `applied` (`RInv`'s `applied_cidx`), which is at least `applying`, the committed log handed out
    icases ownStepGhost_applied_le γ rs.mode ⟨ca, gc, fp, ds⟩ cf id s1 $$ Hghost with ⟨%Hap, Hghost⟩
    have Hcmax : rs.mode.isDyn = true → ca = max rs.capplied rs.delivered.length := fun hd => by
      have h1 := Hap hd
      have h2 := Hca.1
      have h3 := Hca.2.1
      have h4 : (uint.nat s1.logst.applied : Int) = uint.Z s1.logst.applied := uint_nat_eq _
      have h5 := uint_Z_nonneg s.logst.applying
      have h6 := Hge
      have h7 : (rs.delivered.length : Int) = uint.Z s.logst.applying := by
        rw [Hdlen, Int.toNat_of_nonneg h5]
      have h1' : (uint.nat s1.logst.applied : Int) ≤ (ca : Int) := by exact_mod_cast h1
      rw [h4] at h1'
      have h8 : (rs.delivered.length : Int) ≤ (ca : Int) := by omega
      have h8' : rs.delivered.length ≤ ca := by exact_mod_cast h8
      omega
    iapply HΦ $$ %s1.term %ca
    rw [advRS_none s1.term ca hsl]
    isplitl
    · iapply ownRawNode_intro_tr (Hcftie := RNTie.mono Htie1 rfl rfl rfl rfl (fun _ hb h => BootPendR.mono h
          (by show ca = rs.capplied; have := Hca.1; have := Hca.2.1; have := Hbpd hb hsl; omega) h.1
          (Nat.le_refl _) h.2.2.2.2)) γ rn id
        { rs with steps := [], term := s1.term, capplied := ca, flw := false } s1
        cf fp
        { rnv with stepsOnAdvance' :=
            slice.slice rnv.stepsOnAdvance' Loc (W64 0) (W64 0) }
        sv hprev [] Hwf1 Hin Hasync (by rw [Hs1.1]; exact Hdlen) (by rw [Hs1.2.1]; exact Hunp)
        (fun h => by rw [Hs1.2.2.1]; exact Hsnap h) trivial rfl
        ⟨by rw [Hsg1.1]; exact Hstor.1, by show rs.sn = _; rw [Hsn1.2, Hsg1.2.2, ← Hsn0.2]; exact Hstor.2⟩
        ⟨fun h => Hpg1 fp (Hpvoff.1 h), by rw [Hsg1.2.2]; exact Hpvoff.2.1,
          by rw [Hsg1.2.2]; exact Hti1.2.2.2.1, fun h => by rw [Hsg1.2.2]; exact Hti1.2.2.2.2 h, Hsf1⟩
        (by rw [Hsg1.2.2]; exact Hrs_out)
        (by rw [Hsg1.2.2]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc1) HrnflA HloanA
        (Hsdt.ofRec Hs1.2.2.1 Hs1.2.2.2.2)
        Hrole (Hphs.keep rfl rfl rfl Hph1.1 Hs1.2.2.1 (.inl Hph1.2.1))
        (by rw [Hsg1.2.2]; exact Hgtr) (by rw [Hsg1.2.2]; exact Hglq)
        $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsl0 Hcap0 [] Hdeliv Hstr1 Hloanc Hsloc' Hhist' Hledger' [Hdur] Hrntr Hdd
      · iapply lentPend_none hsl; iapply pendList_nil
      · -- (durability stage II (i)) the queue's steps keep `durTie`'s fields
        iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hs1.2.2.1 Hs1.2.2.2.1 (logStoreRec_stored Hs1.2.2.2.2)
          Hph1.1.1 Hph1.2.1 Hph1.2.2 $$ Hdur
    isplitr
    · ipureintro
      rw [Htrm]
      exact ⟨Hti1.1, Hti1.2.1⟩
    isplitr
    · ipureintro
      rw [Hpvoff.2.1]
      exact Hti1.2.2.2.1
    ipureintro
    exact ⟨⟨fun _ => ⟨Hca.1, Hca.2.1⟩, (fun l (h : rs.slent = some l) => by rw [hsl] at h; cases h),
      Hca.2.2.1⟩, fun _ => Hcmax⟩

end proof

end EtcdGrove
end Perennial
