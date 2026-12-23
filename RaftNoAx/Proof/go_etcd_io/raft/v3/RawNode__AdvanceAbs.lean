-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RawNode__AdvanceAbs.lean` (etc/copy-part.py; rerun it, do not edit).
/-
#33 S4 (P-raft-3), `notes/antithesis-rawnode-design.md` §2.2, §2.6, §2.7. **`RawNode.Advance`, the
strengthened triple**; the old spec is its corollary. Outside the harness's scope (`sc = false`) it is
the old proof (`RawNode.Advance.wp_proofTraced`) between `ownRawNodeAt_ownRawNode` and
`ownRawNode_at`. In the scope (no snapshot lent, untraced) it is the old proof's no-snapshot arm with
each queued message through `raft.Step` at the no-snapshot flag (`wp_step_pending_ns`,
`AdvanceAbsStep.lean`), the loop invariant gaining:
- the queue's states named (`pendAt`'s `sts`) and its protocol messages still to step (`advQ` of the
  rest), with the prefix already stepped as `AdvanceEndRNoSnap` from `ps` (a continuation: whatever ends the
  rest from the current reading ends `qs` from `ps`); the current reading is `toRState` with `applied`
  frozen at the start's (`advR`: antithesis parity B1 stage 3b);
- the scope (`RnScopeBasic`) at the current state, kept by each step (`advStep_pure`: a self-addressed
  response's `StepEnd` read as `RecvEndR` at the node's configuration, `recvEnd_of_stepEnd_net` and
  `bk_of_stepEnd_net`; a storage acknowledgement's `AckEnd`, the protocol reading and
  `pendingConfIndex` unchanged).
At the end the acknowledgements' `applied` is `AckEndRNoSnap`'s second arm (`StepR.advance`), at the
caller's premise, the configuration kept over the entries applied (option D's `CfgKeep`); `AdvanceEndR` follows (`AdvanceEndRNoSnap.advanceEndR`).
The in-progress boundary is read off the end state (`adv_ip_end`): with the boundary at the log's end at
the start, the storage holds the whole log (`ownRaftPhysC_ipFacts`); no step moves what it holds, nor the
boundary back; and the log up to the boundary is a prefix of what it holds (`ownRaftPhysC_ipStored`), so
the boundary stays and the log is only appended to.

**The pre-vote premise** (2026-11-24, ledger): `RawNode.Advance.form` takes, in the scope, no queued
pre-vote response (`∀ q ∈ qs, q.ty ≠ .preVoteResp`). A self-addressed `MsgPreVoteResp` of the next term
has no `RecvEnd` (Go's `Step` keeps the term for a granted pre-vote response, `PreEnd` raises it), and
nothing in `ownRawNodeAt` says the queue has none at a node with pre-vote off; the harness's queue is
`QsOk`'s (a self-acknowledgement or a self-vote).
-/
module

public import Proof.AbstractBullets
public import RaftNoAx.Proof.go_etcd_io.raft.v3.AdvanceAbsStep
public import RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeAbsSpecs
public import RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeAtLemmas
public import RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeAtScope
public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepEndIp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepEndRole

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -6% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section pure
variable {k : NodeK}
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The protocol message a queued step carries (`PendAbs`'s): a self-addressed response's reading. -/
def advHead (st : MsgSt) (p : Pending) : List Msg :=
  match p with
  | .self _ _ => (absMsgOf st).toList
  | _ => []

/-- The protocol messages of a queue (`PendAbs`'s `qs`). -/
def advQ (sts : List MsgSt) (ps : List Pending) : List Msg :=
  (sts.zip ps).filterMap fun x =>
    match x.2 with
    | .self _ _ => absMsgOf x.1
    | _ => none

theorem advQ_cons (st : MsgSt) (sts : List MsgSt) (p : Pending) (ps : List Pending) :
    advQ (st :: sts) (p :: ps) = advHead st p ++ advQ sts ps := by
  unfold advQ advHead
  rw [List.zip_cons_cons, List.filterMap_cons]
  cases p <;> simp only [List.nil_append]
  cases absMsgOf st <;> rfl

theorem advQ_nil_left (ps : List Pending) : advQ [] ps = [] := by
  unfold advQ; rfl

theorem pendAbs_advQ {sts : List MsgSt} {ps : List Pending} {qs : List Msg} (h : PendAbs sts ps qs) :
    qs = advQ sts ps := h.2

theorem absMsg_ty (ty : MsgType) (m : MessageM) (ents : List EntryM) (ctx : List w8) :
    (absMsg ty m ents ctx).ty = ty := by
  simp [absMsg, absMsgFrom, Msg.mkV]

/-- (antithesis parity B1 stage 3b) **The loop's `RState` reading**: `toRState` with `applied` frozen
at `a` (the start's), which the storage acknowledgements move only at the end (`AckEndR`). -/
def advR (rs : RNState) (fp : List EntryM) (a : w64) (s : NState) : RState :=
  { toRState rs fp s with applied := a }

/-- A received message's `RState` end at a frozen `applied` (`recvEndR_of_bk`'s). -/
theorem recvEndR_advR {Adm : List EntryM → CCState → Prop} {id : w64} {rs : RNState}
    {fp : List EntryM} {a : w64} {s s' : NState} {m : Msg}
    (hR : RecvEnd k rs.cfg.cfg id (toPState s) m (toPState s')) (hbk : BkStep s s')
    (hsn : s'.logst.snap = s.logst.snap) (hprev : s'.logst.prev = s.logst.prev)
    (hnp : m.ty ≠ .propose) :
    RecvEndR Adm k id (advR rs fp a s) m (advR rs fp a s') :=
  ⟨hR, ⟨rfl, rfl, rfl⟩,
    .inl ⟨hprev, rfl, show s'.logst.snap.isSome = s.logst.snap.isSome by rw [hsn]⟩,
    fun h => absurd h.1 hnp, fun _ => by
      have h := pciR_of_bk (rs := rs) (fp := fp) hbk
      unfold PciNext at h ⊢
      exact h⟩

/-- A storage acknowledgement's end (`AckEnd`, with the pending snapshot kept) leaves the loop's
reading as it is: the protocol reading, the role with it, and `pendingConfIndex`. -/
theorem advR_ack {rs : RNState} {fp : List EntryM} {a : w64} {s s' : NState}
    (h : toPState s' = toPState s ∧ s'.lt = s.lt ∧ s'.rd = s.rd ∧ s'.pci = s.pci ∧
      s'.lead = s.lead ∧ s'.votes = s.votes)
    (hsn : s'.logst.snap = s.logst.snap) : advR rs fp a s' = advR rs fp a s := by
  have e : proleRole s'.role = proleRole s.role := congrArg PState.role h.1
  have hl : s'.role = .leader ↔ s.role = .leader := by
    constructor
    · intro h1; have h2 := (proleRole_leader s'.role).2 h1; rw [e] at h2
      exact (proleRole_leader _).1 h2
    · intro h1; have h2 := (proleRole_leader s.role).2 h1; rw [← e] at h2
      exact (proleRole_leader _).1 h2
  have hp : pciR s' = pciR s := by
    unfold pciR
    rw [h.2.2.2.1]
    by_cases h1 : s.role = .leader
    · rw [if_pos h1, if_pos (hl.2 h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hl.1 h2))]
  unfold advR toRState
  rw [h.1, hp, hsn]

/-- (antithesis parity B1, step C3) **A self-addressed response's handled protocol leader**: kept,
cleared, or the node as a new leader (no response type records its sender as leader). -/
theorem handleEnd_lead_resp {c : CfgM} {id : w64} {s : PState} {m : Msg} {s' : PState}
    (hty : m.ty = .appResp ∨ m.ty = .voteResp ∨ m.ty = .preVoteResp) (h : HandleEnd k c id s m s') :
    s'.lead = s.lead ∨ s'.lead = W64 0 ∨ (s'.lead = id ∧ s'.role = .leader) := by
  unfold HandleEnd at h
  rcases hty with e | e | e <;> rw [e] at h <;> simp only at h
  · split at h
    · left
      unfold AppRespEnd at h
      rcases h with ⟨-, rfl⟩ | ⟨-, -, hs⟩ | ⟨-, x, n, -, -, hs⟩ | ⟨-, x, n, s2, -, -, hr, hs⟩
      · rfl
      · exact hs.lead
      · exact hs.lead
      · exact hs.lead.trans hr.lead
    · subst h; exact .inl rfl
  · split at h
    · rcases h with ⟨-, rfl⟩ | ⟨-, mt, ms, -, -, rfl⟩ | ⟨-, rfl⟩
      · exact .inl rfl
      · exact .inr (.inr ⟨rfl, rfl⟩)
      · exact .inr (.inl rfl)
    · subst h; exact .inl rfl
  · split at h
    · rcases h with rfl | ⟨-, peers, -, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · subst h; exact .inl rfl

/-- (step C3) `handleEnd_lead_resp` through `RecvEnd` (the preamble's `becomeFollower` records no leader
for a response). -/
theorem recvEnd_lead_resp {c : CfgM} {id : w64} {s : PState} {m : Msg} {s' : PState}
    (hty : m.ty = .appResp ∨ m.ty = .voteResp ∨ m.ty = .preVoteResp) (h : RecvEnd k c id s m s') :
    s'.lead = s.lead ∨ s'.lead = W64 0 ∨ (s'.lead = id ∧ s'.role = .leader) := by
  rcases h with ⟨-, h⟩ | ⟨-, -, hs⟩ | ⟨-, -, rfl⟩ | ⟨-, s1, hpre, h⟩
  · exact handleEnd_lead_resp hty h
  · left; rcases hs with rfl | ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  · exact .inl rfl
  · have h1 : s1.lead = s.lead ∨ s1.lead = W64 0 := by
      rcases hpre with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩
      · show (if fromLeader m.ty then m.src else W64 0) = s.lead ∨ _
        rw [if_neg (by rcases hty with e | e | e <;> simp [e, fromLeader])]
        exact .inr rfl
      · exact .inl rfl
      · exact .inl rfl
    rcases handleEnd_lead_resp hty h with h2 | h2 | h2
    · rw [h2]; exact h1.elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inl h2)
    · exact .inr (.inr h2)

/-- (step C3) **A storage acknowledgement's role facts** (`RoleFn`): the protocol reading, the leader and
the tally kept (`AckEnd`), a pre-candidate after one before. -/
theorem roleFn_ack {c : CfgM} {id : w64} {s s' : NState}
    (h : toPState s' = toPState s ∧ s'.lt = s.lt ∧ s'.rd = s.rd ∧ s'.pci = s.pci ∧
      s'.lead = s.lead ∧ s'.votes = s.votes)
    (hrl : s'.role = .preCandidate → s.role = .preCandidate) : RoleFn c id s s' := by
  refine ⟨fun hr => ⟨hrl hr, h.2.2.2.2.1, .inl h.2.2.2.2.2⟩, fun hf hnf => ?_⟩
  have e : proleRole s'.role = proleRole s.role := congrArg PState.role h.1
  rw [hf] at e
  cases h2 : s'.role with
  | follower => exact absurd h2 hnf
  | preCandidate => have := hrl h2; rw [hf] at this; cases this
  | candidate => rw [h2] at e; simp [proleRole] at e
  | leader => rw [h2] at e; simp [proleRole] at e

/-- **The in-progress boundary after the queue**: at the log's end at the start (the storage then
holding the whole log), not moved back, what the storage holds not moved, and the log up to it a
prefix of what the storage holds: it stays, and the log is only appended to. -/
theorem adv_ip_end {ls ls1 : LogState} {ip : Nat}
    (hp1 : uint.Z ls1.prev.index' = 0)
    (hip : uint.nat ls.inprogress = ip + 1) (hlen : ip = (ls.sents ++ ls.uents).length)
    (hst : ls.stored = ls.sents ++ ls.uents) (hst1 : ls1.stored = ls.stored)
    (hmono : uint.Z ls.inprogress ≤ uint.Z ls1.inprogress)
    (hhi1 : uint.Z ls1.inprogress ≤ uint.Z ls1.prev.index' + (ls1.sents.length : Int)
      + (ls1.uents.length : Int) + 1)
    (hpre : (ls1.sents ++ ls1.uents).take
      ((uint.Z ls1.inprogress - uint.Z ls1.prev.index' - 1).toNat) <+: ls1.stored) :
    uint.nat ls1.inprogress - 1 = ip ∧
      ip = min ip (lcpLen (ls.sents ++ ls.uents) (ls1.sents ++ ls1.uents)) := by
  rw [hst1, hst] at hpre
  generalize hL : ls.sents ++ ls.uents = L at hpre hlen
  generalize hL1 : ls1.sents ++ ls1.uents = L1 at hpre
  have hl1 : L1.length = ls1.sents.length + ls1.uents.length := by rw [← hL1, List.length_append]
  have e1 := uint_nat_eq ls.inprogress
  have e2 := uint_nat_eq ls1.inprogress
  have hk : (uint.Z ls1.inprogress - uint.Z ls1.prev.index' - 1).toNat = uint.nat ls1.inprogress - 1 := by
    omega
  rw [hk] at hpre
  have hlen1 := hpre.length_le
  rw [List.length_take] at hlen1
  have hkip : uint.nat ls1.inprogress - 1 = ip := by omega
  refine ⟨hkip, ?_⟩
  rw [hkip] at hpre
  have heq : L1.take ip = L := hpre.eq_of_length (by rw [List.length_take]; omega)
  have hL1' : L1 = L ++ L1.drop ip := by rw [← heq, List.take_append_drop]
  rw [hL1', lcpLen_append_self, ← hlen, Nat.min_self]

end pure

section ghost
variable {k : NodeK}
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `pendAt` with no snapshot lent: the queue's states named. -/
theorem pendAt_none_elim (γ : RaftNames) (id : w64) (W : DurMaps) {o : Option SnapLoan}
    (h : o = none) (steps : List Loc) (ps : List Pending) (qs : List Msg) :
    pendAt (GF := GF) γ id W o steps ps qs ⊢ ∃ sts : List MsgSt, ⌜PendAbs sts ps qs⌝ ∗
      [∗list] l;x ∈ steps;sts.zip ps, msgIn l DFrac.discard x.1 ∗ pendingRel γ id W x.1 x.2 := by
  subst h; simp only [pendAt]; exact .rfl

/-- The empty queue with no snapshot lent. -/
theorem pendAt_none_nil (γ : RaftNames) (id : w64) (W : DurMaps) {o : Option SnapLoan}
    (h : o = none) : ⊢ pendAt (GF := GF) γ id W o [] [] [] := by
  subst h; simp only [pendAt]
  iexists []
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  simp only [List.zip_nil_left]
  iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- An empty queue's protocol messages are none (with no snapshot lent; with one, `pendAt` does not
read them). -/
theorem pendAt_steps_nil (γ : RaftNames) (id : w64) (W : DurMaps) (o : Option SnapLoan)
    (steps : List Loc) (qs : List Msg) :
    pendAt (GF := GF) γ id W o steps [] qs ⊢ pendAt γ id W o steps [] [] := by
  cases o with
  | none =>
    simp only [pendAt]
    iintro ⟨%sts, %Hpa, H⟩
    iexists sts
    iframe H
    ipureintro
    refine ⟨Hpa.1, ?_⟩
    have : sts = [] := List.eq_nil_of_length_eq_zero Hpa.1
    subst this; rfl
  | some lo => simp only [pendAt]; exact .rfl

/-- `ownRawNodeAt` at an empty queue has no queued protocol message. -/
theorem ownRawNodeAt_steps_nil (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (ps : RState)
    (qs : List Msg) (ip : Nat) (sc : Option RnMode) (h : rs.steps = []) :
    ownRawNodeAt (GF := GF) γ rn id rs ps qs ip sc ⊢ ownRawNodeAt γ rn id rs ps [] ip sc := by
  iintro H
  iNamed H
  ihave Hpend : pendAt γ id rs.bw rs.slent steps rs.steps [] $$ [Hpend]
  · rw [h]; iapply pendAt_steps_nil; rw [← h]; iexact Hpend
  iapply ownRawNodeAt_intro γ rn id rs ps [] ip sc s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen
    Hunp Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs Hps Hip
    Hgtr Hglq
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist
      Hledger Hdur Hrntr Hsc Hdd

/-- (antithesis parity B1, item 2b) The commit index within the log (`ownRaftLog_committed`). -/
theorem ownRaftPhysC_commitLe (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜uint.Z s.logst.committed ≤ uint.Z s.logst.prev.index' + (s.logst.sents.length : Int)
          + (s.logst.uents.length : Int)⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_committed _ _ $$ Hlog with ⟨%Hw, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro; exact Hw.1.2.2

/-- `pendingRel`'s pure part, read out. -/
theorem pendingRel_pure (γ : RaftNames) (id : w64) (W : DurMaps) (st : MsgSt) (p : Pending) :
    pendingRel (GF := GF) γ id W st p ⊢ ⌜pendSt id st p⌝ ∗ pendingRel γ id W st p := by
  unfold pendingRel
  iintro ⟨%H, R⟩
  isplitr
  · ipureintro; exact H
  iframe R
  ipureintro; exact H

end ghost

section proof
variable {k : NodeK}
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **One queued step at the protocol level** (antithesis parity B1, step C3: at the node's flags,
`LiftScopeK`, a pre-candidate's tally not a quorum): a self-addressed response (an append, vote or
pre-vote response) is `RecvEndR` at the node's configuration, `applied` frozen; a storage
acknowledgement keeps the loop's reading (`advR_ack`). Both keep the read-index requests and an empty
read-only queue, give the role facts (`RoleFn`), and keep, clear or take as the node itself the
protocol leader. -/
theorem advStep_pure {cf : CfgM} {rs : RNState} {fp : List EntryM} {a : w64} {id : w64}
    {s1 s2 : NState} {st : MsgSt} {p : Pending}
    (Hcfe : rs.cfg.cfg = cf) (Hl : LiftScopeK k cf id s1)
    (hq : s1.role = .preCandidate → ¬ JQuorum cf (granted s1.votes)) (Hpst : pendSt id st p)
    (Hend : StepEnd cf id st.msg st.ents st.ctx s1 s2) (Hack : AckEnd st.msg s1 s2)
    (Hns : NoSnapL s2.outbox) (Hsn : s2.logst.snap = s1.logst.snap)
    (Hpv : s2.logst.prev = s1.logst.prev)
    (Hrl : s2.role = .preCandidate → s1.role = .preCandidate) :
    (∀ (Adm : List EntryM → CCState → Prop) (dec : CCDec) rest re,
      AdvanceEndRNoSnap Adm dec k id (advR rs fp a s2) rest re →
      AdvanceEndRNoSnap Adm dec k id (advR rs fp a s1) (advHead st p ++ rest) re) ∧
    (s1.rd.pend = [] → (toPState s1).rd.ro.pending = [] →
      s2.rd.pend = s1.rd.pend ∧ (toPState s2).rd.ro.pending = []) ∧
    RoleFn cf id s1 s2 ∧
    ((toPState s2).lead = (toPState s1).lead ∨ (toPState s2).lead = W64 0 ∨
      ((toPState s2).lead = id ∧ (toPState s2).role = .leader)) := by
  cases p with
  | self pv t =>
    obtain ⟨⟨Hty, Hfrid, -, Hnz, -, Hcx, -⟩, -, -⟩ := Hpst
    have hnk : st.msg.Type' ∈ netTypesK := by
      rcases Hty with h | h | h <;> rw [h] <;> simp [netTypesK]
    obtain ⟨ty, hty, hq', hnp, hresp⟩ : ∃ ty, mtypeOf st.msg.Type' = some ty ∧
        absMsgOf st = some (absMsg ty st.msg st.ents st.ctx) ∧ ty ≠ .propose ∧
        (ty = .appResp ∨ ty = .voteResp ∨ ty = .preVoteResp) := by
      rcases Hty with h | h | h
      · exact ⟨.appResp, by rw [h]; rfl, by unfold absMsgOf; rw [h]; rfl, (fun h => by cases h), .inl rfl⟩
      · exact ⟨.voteResp, by rw [h]; rfl, by unfold absMsgOf; rw [h]; rfl, (fun h => by cases h),
          .inr (.inl rfl)⟩
      · exact ⟨.preVoteResp, by rw [h]; rfl, by unfold absMsgOf; rw [h]; rfl, (fun h => by cases h),
          .inr (.inr rfl)⟩
    have h0r : st.msg.Type' = MsgReadIndex → st.msg.Term' = W64 0 := fun e => by
      exfalso
      rcases Hty with h | h | h <;> rw [h] at e <;>
        simp [MsgAppResp, MsgVoteResp, MsgPreVoteResp, MsgReadIndex] at e
    have HR := recvEnd_of_stepEnd_netK Hl hq hnk (fun _ => Hnz) h0r (noSnapSent_of_noSnapL Hns) Hend
      ty hty
    have HR' : RecvEnd k rs.cfg.cfg id (toPState s1) (absMsg ty st.msg st.ents st.ctx) (toPState s2) := by
      rw [Hcfe]; exact HR
    have Hbk : BkStep s1 s2 := (bkLog_of_stepEnd_netK Hl hnk Hns Hend).1
    have hresp' : (absMsg ty st.msg st.ents st.ctx).ty = .appResp ∨
        (absMsg ty st.msg st.ents st.ctx).ty = .voteResp ∨
        (absMsg ty st.msg st.ents st.ctx).ty = .preVoteResp := by rw [absMsg_ty]; exact hresp
    refine ⟨fun Adm dec rest re H => ?_, fun hpd hp => ?_, roleFn_of_stepEnd hnk Hl.2.2.2.2.2.2 Hns Hend,
      recvEnd_lead_resp hresp' HR⟩
    · simp only [advHead, hq', Option.toList_some, List.singleton_append]
      exact .cons _ _ _ _ _ (recvEndR_advR HR' Hbk Hsn Hpv (by rw [absMsg_ty]; exact hnp)) H
    · rw [← toPState_rd_pend s2, ← toPState_rd_pend s1]
      refine recvEnd_rd_nr (k := k) ?_ HR (by rw [toPState_rd_pend]; exact hpd) hp
      rw [absMsg_ty]
      rcases hresp with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  | appendAck t b e sn =>
    have Hst : st = ⟨appendAckM id t (e.getD (entryID.mk (W64 0) (W64 0))), [], sn, [], []⟩ := Hpst
    have Ha := Hack (by rw [Hst]; exact .inl rfl)
    refine ⟨fun Adm dec rest re H => ?_, fun _ hp => ⟨by rw [Ha.2.2.1], by rw [Ha.1]; exact hp⟩,
      roleFn_ack Ha Hrl, .inl (by rw [Ha.1])⟩
    simp only [advHead, List.nil_append]
    rw [← advR_ack Ha Hsn]; exact H
  | applyAck ce =>
    have Hst : st = ⟨applyAckM id, ce, none, [], []⟩ := Hpst
    have Ha := Hack (by rw [Hst]; exact .inr rfl)
    refine ⟨fun Adm dec rest re H => ?_, fun _ hp => ⟨by rw [Ha.2.2.1], by rw [Ha.1]; exact hp⟩,
      roleFn_ack Ha Hrl, .inl (by rw [Ha.1])⟩
    simp only [advHead, List.nil_append]
    rw [← advR_ack Ha Hsn]; exact H

/-- (antithesis parity B1, item 2b) A log at base `0` holding the committed log `D` handed out, read
entry by entry (`ownStepGhost_cmt_ents`), starts with it. -/
theorem AdvAbs.take_eq_of_ents {prev : entryID} {L D : List EntryM}
    (hp : uint.Z prev.index' = 0) (hlen : D.length ≤ L.length)
    (hent : ∀ k e, L[k]? = some e → uint.nat prev.index' + k < D.length →
      D[uint.nat prev.index' + k]? = some e) :
    L.take D.length = D := by
  have h0 : uint.nat prev.index' = 0 := by have := uint_nat_eq prev.index'; omega
  apply List.ext_getElem?
  intro k
  by_cases hk : k < D.length
  · rw [List.getElem?_take_of_lt hk]
    obtain ⟨e, he⟩ : ∃ e, L[k]? = some e := ⟨L[k]'(by omega), List.getElem?_eq_getElem _⟩
    have := hent k e he (by omega)
    rw [h0, Nat.zero_add] at this
    rw [he, this]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- (antithesis parity B1, item 2b) A common prefix in front of two lists that agree on their first
`n` entries. -/
theorem AdvAbs.take_append_congr {fp a b : List EntryM} {n : Nat} (h : a.take n = b.take n) :
    (fp ++ a).take n = (fp ++ b).take n := by
  rw [List.take_append, List.take_append]
  congr 1
  have ha : a.take (n - fp.length) = (a.take n).take (n - fp.length) := by
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
  have hb : b.take (n - fp.length) = (b.take n).take (n - fp.length) := by
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
  rw [ha, hb, h]

/-- Outside the harness's scope: the old proof. -/
theorem RawNode.Advance.absProofOut (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG)) :
    RawNode.Advance.form (GF := GF) (hG := hG)
      (fun γ rn id rs ps qs ip => ownRawNodeAt (GF := GF) γ rn id rs ps qs ip none)
      (fun md => (none : Option RnMode) = some md) := by
  intro γ rn id rs ps qs ip rd H1 H2 Hb H3 _
  wp_start_folded as H
  iNamed H
  ihave Hrn := ownRawNodeAt_ownRawNode γ rn id rs ps qs ip none rfl $$ Hrn
  wp_apply RawNode.Advance.wp_proofTraced wp_raft_Step γ rn id rs rd H1 H2
    (Hb (fun _ h => by cases h)) H3
    $$ [$Hrn $Hret $HA1 $Hbw] as %t %ca ⟨Hrn, %Ht1, %Ht2, %Hca, %Hca2⟩
  icases ownRawNode_at γ rn id (advRS rs t ca) $$ Hrn with ⟨%ps', %qs', %ip', Hrn⟩
  ihave Hrn := ownRawNodeAt_steps_nil γ rn id (advRS rs t ca) ps' qs' ip' none
    (by unfold advRS; split <;> rfl) $$ Hrn
  iapply HΦ $$ %t %ca %ps' %ip'
  iframe Hrn
  ipureintro
  exact ⟨Ht1, Ht2, Hca, Hca2, fun md h => by cases h⟩


set_option maxHeartbeats 2000000 in
/-- In the harness's scope `some md` (see the file header). (antithesis parity B1, step C3) At every
mode without snapshots, conf changes, forwarding or async writes: a queued pre-vote response (a
pre-candidate's self answer) is stepped as any self-addressed response (`advStep_pure`); the scope's
pre-candidate facts are kept by the storage acknowledgements (`AckEnd`'s leader and tally). -/
theorem RawNode.Advance.wp_proofAbsIn (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (md : RnMode) (hmd : md.snapshots = false ∧ md.confChanges = false ∧
      md.async = false) :
    RawNode.Advance.form (GF := GF) (hG := hG)
      (fun γ rn id rs ps qs ip => ownRawNodeAt (GF := GF) γ rn id rs ps qs ip (some md))
      (fun md' => some md = some md') := by
  intro γ rn id rs ps qs ip rd Hunp0 Hunst0 _ _ _
  wp_start as H
  iNamed H
  iNamed Hrn
  have Htcb : uint.Z s.gh.tc < 2 ^ 64 := by word
  -- the scope's facts at the start state
  icases rnScopeAt_pureOpt (some md) rs s $$ Hsc with ⟨%Hscope0, Hsc⟩
  icases rnScopeAt_capOpt (sc := some md) rfl hmd.1 rs s $$ Hsc with ⟨#Hcap, Hsc⟩
  obtain ⟨Hscope, Hcin, Hkt, Hxs0⟩ := Hscope0 md rfl
  -- (session bp7) in the scope no node is boot-pending (`RnCfgIn`): the ghost configuration the tracker
  have Hgc : gc = rs.cfg := Hcftie.gc_eq Hcin.2.2.2.2 Hcin.2.2.2.1
  subst Hgc
  have Hsn5 := Hscope.2.2.2.2.1 hmd.1
  have hsl : rs.slent = none := Hsn5.1
  have HtrG : γ.reTrace = none := Hcin.2.2.1
  have HtrS : s.gh.tr = none := Hgtr.trans HtrG
  icases ownStepGhost_cfgScope γ rs fp _ cf id s Hcftie $$ Hghost with ⟨%Hcfm, Hghost⟩
  obtain ⟨HC, HCl, Hcfe⟩ := cfgScope_ofMd hmd.2.1 Hscope Hcin Hcfm
  icases ownRaftPhysC_ackScope cf rnv.raft' id s $$ Hphys with ⟨%Hal0, Hphys⟩
  have Hal : AckScope cf := Hal0 HC.2.1
  icases ownRaftPhysC_cq cf rnv.raft' id s $$ Hphys with ⟨#Hcq0, Hphys⟩
  icases ownRaftPhysC_sdr cf rnv.raft' id s $$ Hphys with ⟨#Hsd0, Hphys⟩
  icases ownRaftPhysC_ipFacts cf rnv.raft' id s $$ Hphys with ⟨%Hipf, Hphys⟩
  have Hprev0 : uint.Z s.logst.prev.index' = 0 := by rw [Hsn5.2.1]; rfl
  have Hsnn : s.logst.snap = none := Hsn5.2.2.1
  -- the storage holds the whole log when the boundary is at the log's end
  have Hst0 : ip = ps.p.log.length → s.logst.stored = s.logst.sents ++ s.logst.uents := by
    intro hl
    apply Hipf.2 Hsnn
    rw [← Hps] at hl
    simp only [toRState_p, toPState, List.length_append] at hl
    have := uint_nat_eq s.logst.inprogress
    rw [Hprev0]; omega
  -- no snapshot `Ready`: the queue holds no snapshot acknowledgement
  have Hunp' : s.logst.unpersisted = [] := Hunp ▸ Hunp0 hsl
  icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hsn0, Hphys⟩
  -- (antithesis parity B1, item 2b) the log starts with the committed log handed out
  icases ownRaftPhysC_logwf cf rnv.raft' id s $$ Hphys with ⟨%Hlw0, Hphys⟩
  icases ownRaftPhysC_commitLe cf rnv.raft' id s $$ Hphys with ⟨%Hcm0, Hphys⟩
  icases ownStepGhost_cmt_ents γ _ cf id s rs.delivered
    (by rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; omega) $$ Hdeliv Hghost
    with ⟨%Hen0, Hghost⟩
  have Htk0 : (s.logst.sents ++ s.logst.uents).take rs.delivered.length = rs.delivered :=
    AdvAbs.take_eq_of_ents (prev := s.logst.prev) Hprev0
      (by simp only [List.length_append]; rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; omega)
      Hen0
  ihave #HA1n := HA1 $$ %hsl
  iunfold cfgKeepIn at HA1n
  icases HA1n with ⟨%Ma, #HMa, %HMa⟩
  icases ownStepGhost_absorbM γ rs.mode ⟨rs.capplied, rs.cfg, fp, ds⟩ cf id s Ma
    $$ [$HMa $Hghost] with ⟨%Hsuba, Hghost⟩
  have Ha1 : ∀ dec c0 h0 h1, rs.mode = .dyn dec c0 h0 h1 →
      CfgKeep (effDec dec (ds ∪ Ma)) rs.delivered rs.capplied rs.delivered.length rs.cfg := by
    intro dec c0 h0 h1 hm
    rcases Hsuba with h | h
    · exact (HMa dec c0 h0 h1 hm).mono_dec (effDec_mono dec h)
    · rw [hm] at h; cases h
  generalize ds ∪ Ma = ds at Ha1 ⊢
  -- (2026-11-24, option D of `notes/raft-restart-confpoint.md`, as `RawNode.Advance`'s proof)
  -- dynamically, the configuration index jumps to the committed log handed out (A1: the
  -- configuration kept up to it), so that every acknowledgement of the queue, at most there, passes
  -- no entry (`ownStepGhost_cidxJump`)
  obtain ⟨cj, Hcj1, Hcj2, Hcj3, Hcj4, Hcj5⟩ : ∃ cj, rs.capplied ≤ cj ∧
      cj ≤ max rs.capplied rs.delivered.length ∧ (rs.mode = .static → cj = rs.capplied) ∧
      (rs.mode.isDyn = true → rs.delivered.length ≤ cj) ∧
      (rs.mode.isDyn = true → cj = max rs.capplied rs.delivered.length) := by
    cases hm : rs.mode with
    | static => exact ⟨rs.capplied, Nat.le_refl _, Nat.le_max_left _ _, fun _ => rfl,
        fun h => by simp [RNMode.isDyn] at h, fun h => by simp [RNMode.isDyn] at h⟩
    | dyn _ _ _ _ => exact ⟨max rs.capplied rs.delivered.length, Nat.le_max_left _ _,
        Nat.le_refl _, fun h => by simp at h, fun _ => Nat.le_max_right _ _, fun _ => rfl⟩
  have Hdc : rs.delivered.length ≤ uint.nat s.logst.committed := by
    have := Hlw0.2; have := uint_nat_eq s.logst.committed
    have := uint_Z_nonneg s.logst.applying; rw [Hdlen]; omega
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨cj, rs.cfg, fp, ds⟩) cf id s $$ [Hghost]
  · cases hm : rs.mode with
    | static =>
      have e : cj = rs.capplied := Hcj3 hm
      iExactEq Hghost; rw [e]
    | dyn dec c0 h0 h1 =>
      rw [hm] at Hcj5
      ihave Hghost : ownStepGhost γ (.dyn dec c0 h0 ⟨rs.capplied, rs.cfg, fp, ds⟩) cf id s
        $$ [Hghost]
      · iExactEq Hghost; rfl
      simp only [RNMode.toG]
      icases ownStepGhost_deliv γ dec c0 h0 ⟨rs.capplied, rs.cfg, fp, ds⟩ cf id s rs.delivered
        (by have := uint_nat_eq s.logst.committed; omega)
        $$ Hdeliv Hghost with ⟨%Hpre, Hghost⟩
      rw [Hcj5 rfl]
      icases AdvAbs.ownStepGhost_rinv γ dec c0 h0 _ cf id s $$ Hghost with ⟨%HI, Hghost⟩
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
  ihave Hpend := pendAt_none_elim γ id rs.bw hsl steps rs.steps qs $$ Hpend
  icases Hpend with ⟨%sts, %Hpa, Hpend⟩
  iclear Hret
  wp_auto
  rw [Hasync, show scAsync (some md) = false from hmd.2.2]
  wp_auto
  ihave %Hlen0 := BigSepL2.bigSepL2_length $$ Hpend
  have Hlen : steps.length = rs.steps.length := by
    rw [Hlen0, List.length_zip, Hpa.1, Nat.min_self]
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsteps
  rename_i ibp
  irename: (ibp ↦ (_ : w64)) => ib
  ihave IH : iprop(∃ (n : w64) (s1 : NState) (steps1 : List Loc)
        (mv : Loc) (iv : w64) (ca : Nat),
      "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mv ∗ "ib" ∷ ibp ↦ iv ∗
      "Hphys" ∷ ownRaftPhysCV cf cf.voters rnv.raft' id s1 ∗
      "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨ca, rs.cfg, fp, ds⟩) cf id s1 ∗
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
      "%Hph1" ∷ ⌜HsLe (hsOf s) (hsOf s1) ∧ uint.Z s.logst.inprogress ≤ uint.Z s1.logst.inprogress ∧
                -- (2026-12-01, #66 T3, helper s) the log grown only by entries of the node's term
                LogG s s1⌝ ∗
      "%Hca" ∷ ⌜rs.capplied ≤ ca ∧ ca ≤ max rs.capplied rs.delivered.length ∧
                (rs.mode = .static → ca = rs.capplied) ∧
                (rs.mode.isDyn = true → rs.delivered.length ≤ ca)⌝ ∗
      "%Hok1" ∷ ⌜StepsOk s1 (rs.steps.drop (sint.nat n))⌝ ∗
      "%Hsb1" ∷ ⌜AdvAbs.SelfBound s (rs.steps.drop (sint.nat n))⌝ ∗
      "%Hti1" ∷ ⌜AdvAbs.TermInv s s1 (rs.steps.drop (sint.nat n))⌝ ∗
      "%Hfl1" ∷ ⌜s1.logst.fl = s.logst.fl ∧ uint.Z s.logst.applied ≤ uint.Z s1.logst.applied ∧
        (uint.Z s1.logst.applied < uint.Z s.logst.applying →
          ∃ ce e, Pending.applyAck ce ∈ rs.steps.drop (sint.nat n) ∧ ce.getLast? = some e ∧
            uint.Z s.logst.applying ≤ uint.Z e.Index')⌝ ∗
      "%Hpg1" ∷ ⌜∀ fp, PreGuardF fp s → PreGuardF fp s1⌝ ∗
      "%Hsf1" ∷ ⌜SnapFol s1⌝ ∗
      -- (#33 S4) the protocol messages still to step, a suffix of `qs`, and the prefix stepped
      -- (antithesis parity B1 stage 3b) over `RState`, `applied` frozen at the start's (`advR`)
      "%Hae1" ∷ ⌜advQ (sts.drop (sint.nat n)) (rs.steps.drop (sint.nat n)) <:+ qs ∧
        ∀ (Adm : List EntryM → CCState → Prop) (dec : CCDec) re,
          AdvanceEndRNoSnap Adm dec rs.k id (advR rs fp s.logst.applied s1)
            (advQ (sts.drop (sint.nat n)) (rs.steps.drop (sint.nat n))) re →
          AdvanceEndRNoSnap Adm dec rs.k id ps qs re⌝ ∗
      -- (#33 S4) the scope at the current state; (antithesis parity B1, step C3) at the mode `md`, with
      -- the transfer facts
      "%Hsc1" ∷ ⌜RnScope md id rs s1 ∧ (md.transfer = true → XScopeOk γ md s1)⌝ ∗
      "Hpend" ∷ ([∗list] l;x ∈ steps.drop (sint.nat n);(sts.drop (sint.nat n)).zip
          (rs.steps.drop (sint.nat n)),
        msgIn l DFrac.discard x.1 ∗ pendingRel γ id rs.bw x.1 x.2))
    $$ [i m ib Hphys Hghost Hsteps Hpend]
  · iexists W64 0, s, steps, null, zero_val w64, cj
    have H0 : sint.nat (W64 0) = 0 := rfl
    rw [H0, List.drop_zero, List.drop_zero, List.drop_zero]
    simp only [named]
    iframe
    ipureintro
    refine ⟨by word, ⟨trivial, trivial⟩, Hwf, by simp, ⟨trivial, trivial, trivial⟩, Int.le_refl _, (fun _ h _ => .inl h),
      ⟨HsLe.refl _, Int.le_refl _, LogG.refl _⟩,
      ⟨Hcj1, Hcj2, Hcj3, Hcj4⟩,
      Hstok,
      AdvAbs.stepsOk_selfBound s rs.steps Hstok, ⟨Int.le_refl _, by omega, fun _ _ => rfl,
      Hpvoff.2.2.1, Hpvoff.2.2.2.1⟩, ?_, fun _ h => h, Hpvoff.2.2.2.2,
      ⟨by rw [← pendAbs_advQ Hpa]; exact List.suffix_refl _,
        fun Adm dec re h => by rw [← Hps, pendAbs_advQ Hpa]; exact h⟩, Hscope, Hxs0⟩
    exact ⟨trivial, Int.le_refl _, Hrnfl.2⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.Z n < sint.Z rnv.stepsOnAdvance'.len := by
      first | exact Hif | exact of_decide_eq_true (GoGlobalContext.intoVal_inj_bool Hif)
    clear Hif
    -- the next pending message
    list_elem steps (sint.nat n) as mm
    list_elem rs.steps (sint.nat n) as p
    have Hnst : sint.nat n < sts.length := by
      have := (List.getElem?_eq_some_iff.1 Hp_lookup).1; rw [Hpa.1]; exact this
    have Hst_lookup : sts[sint.nat n]? = some sts[sint.nat n] := List.getElem?_eq_getElem Hnst
    generalize sts[sint.nat n] = st at Hst_lookup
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
    rw [AdvAbs.drop_cons_of_lookup Hp_lookup] at Hok1 Hsb1 Hti1 Hfl1 Hae1
    rw [AdvAbs.drop_cons_of_lookup Hst_lookup, advQ_cons] at Hae1
    rw [AdvAbs.drop_cons_of_lookup Hmm_lookup, AdvAbs.drop_cons_of_lookup Hp_lookup,
      AdvAbs.drop_cons_of_lookup Hst_lookup, List.zip_cons_cons]
    icases (BigSepL2.bigSepL2_cons (Φ := fun _ l (x : MsgSt × Pending) =>
        iprop(msgIn (GF := GF) l DFrac.discard x.1 ∗ pendingRel γ id rs.bw x.1 x.2))).1 $$ Hpend
      with ⟨⟨Hmin, Hpm⟩, Hpend⟩
    have HnS : sint.nat n + 1 = sint.nat (n + W64 1) := by word
    rw [HnS] at Hok1 Hsb1 Hti1 Hfl1 Hae1 ⊢
    obtain ⟨Hpok, Hrest⟩ := stepsOk_cons _ _ _ Hok1
    have Hnw1 : ∀ pv t, p = .self pv t → s1.role = .preCandidate →
        uint.Z s1.term + 1 < 2 ^ 64 := by
      intro pv t _ hr
      have := Hti1.2.2.2.2 hr
      omega
    -- the acknowledgement's `StableOk`: no restore since the `Ready` (the boundary at `0`)
    ihave ⟨%Hack, Hghost⟩ : ⌜∀ t b e sn, p = .appendAck t b e sn → sn = none ∧
        ∀ x, e = some x → (t = W64 0 ∨ t = s1.term) → StableOk s1.logst x⌝ ∗
        ownStepGhost γ (rs.mode.toG ⟨ca, rs.cfg, fp, ds⟩) cf id s1 $$ [Hghost]
    · cases hp : p with
      | appendAck t b e sn =>
        have Hmem : Pending.appendAck t b e sn ∈ rs.steps := hp ▸ Hpmem
        have Hsn0 := Hnoack t b e sn hp
        subst Hsn0
        rw [hp] at Hpok
        icases Hstrecs $$ %t %b %e %none %Hmem with ⟨#Hr0, #Harm⟩
        iunfold ownStepGhost at Hghost
        icases Hghost with ⟨Hg, Hgr⟩
        unfold ackArm
        icases Harm with (⟨%Hp, -⟩ | ⟨%Hbp, -⟩)
        · obtain ⟨Hpb, Hsnn'⟩ := Hp
          ihave #Hr1 : storedRecs γ s1.logst.prev s1.logst.stored $$ []
          · rw [Hs1.2.2.2.1, logStoreRec_stored Hs1.2.2.2.2, Hpb]; iexact Hr0
          icases stableOk_of_stored γ id s1 _ rfl (by rw [Hs1.2.2.1]; exact Hsnn')
              (Hs1.2.1.trans Hunp') $$ Hr1 Hg with ⟨%Hsok, Hg⟩
          ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨ca, rs.cfg, fp, ds⟩) cf id s1 $$ [Hg Hgr]
          · iunfold ownStepGhost; iframe Hg Hgr
          iframe Hghost
          ipureintro
          intro t' b' e' sn' h
          cases h
          refine ⟨rfl, fun x hx _ => ?_⟩
          rw [← (Hpok.2 x hx).1, ← Hpb, ← Hs1.2.2.2.1]
          exact Hsok
        · exfalso
          have := uint_Z_nonneg b.index'
          omega
      | self pv t =>
        iframe Hghost; ipureintro; intro _ _ _ _ h; cases h
      | applyAck ce =>
        iframe Hghost; ipureintro; intro _ _ _ _ h; cases h
    icases ownRaftPhysC_preFacts cf rnv.raft' id s1
        (RNMode.guard_of (fun h => Hpg1 fp (Hpvoff.1 h)) ca rs.cfg) $$ Hphys
      with ⟨%Hpf1, Hphys⟩
    icases ownRaftPhysC_logwf cf rnv.raft' id s1 $$ Hphys with ⟨%Hlw1, Hphys⟩
    -- A1 for the `MsgStorageApplyResp`, at the node's full log (dynamic mode)
    ihave Hres : (⌜∀ ce (m' : MessageM), p = .applyAck ce → m'.Type' = MsgStorageApplyResp →
        (rs.mode.toG ⟨ca, rs.cfg, fp, ds⟩).Pre cf m' ce s1⌝ ∗
        ownStepGhost γ (rs.mode.toG ⟨ca, rs.cfg, fp, ds⟩) cf id s1) $$ [Hghost]
    · cases hm : rs.mode with
      | static =>
        iframe Hghost
        ipureintro; intro _ _ _ _; trivial
      | dyn dec c0 h0 _ =>
        simp only [RNMode.toG]
        icases ownStepGhost_deliv γ dec c0 h0 ⟨ca, rs.cfg, fp, ds⟩ cf id s1 rs.delivered
          (by rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; rw [← Hs1.1] at *; omega)
          $$ Hdeliv Hghost with ⟨%Hpre, Hghost⟩
        iframe Hghost
        ipureintro
        intro ce m' hp hty
        subst hp
        refine ⟨.inl (Hcftie (by rw [hm]; rfl)).1, by have H := Hpf1.1; rw [hm] at H; exact H,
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
    -- (#33 S4) the scope's facts at `s1`, for the protocol reading of the step
    icases pendingRel_pure γ id rs.bw st p $$ Hpm with ⟨%Hpst, Hpm⟩
    icases ownRaftPhysC_precand cf rnv.raft' id s1 $$ Hphys with ⟨%Hpc1, Hphys⟩
    icases ownRaftPhysC_trkDoms cf rnv.raft' id s1 $$ Hphys with ⟨%Hdom1, Hphys⟩
    icases ownStepGhost_followerVotes γ _ cf id s1 $$ Hghost with ⟨%Hfv1, Hghost⟩
    icases ownRaftPhysC_cq cf rnv.raft' id s1 $$ Hphys with ⟨#Hcqs1, Hphys⟩
    icombine Hcq0 Hcqs1 gives %Hcqe1
    have Hcq1 : s1.cq = s.cq := by first | exact Hcqe1.symm | exact Hcqe1
    icases ownRaftPhysC_sdr cf rnv.raft' id s1 $$ Hphys with ⟨#Hsds1, Hphys⟩
    icombine Hsd0 Hsds1 gives %Hsde1
    have Hsd1e : s1.sdr = s.sdr := by first | exact Hsde1.symm | exact Hsde1
    have Hkt1 : KTie rs s1 := by
      unfold KTie at Hkt ⊢; rw [Hsg1.2.1, Hcq1, Hsd1e]; exact Hkt
    have Hlift1 : LiftScopeK rs.k cf id s1 :=
      liftScopeK_of hmd.2.1 Hsc1.1 Hcin Hkt1 HC Hpc1 Hfv1 Hdom1.1 Hdom1.2
    have hq1 := preCand_noQuorum_of hmd.2.1 Hsc1.1 Hcfe Hpc1
    ihave #Hcap1 : storCapF s1.logst.storage 0 $$ []
    · rw [Hsg1.1]; iexact Hcap
    wp_apply wp_step_pending_ns wp_raft_Step γ cf _ rnv.raft' id s1 mm st p rs.bw Hwf1 Hpok
      Hack (Hs1.2.1.trans Hunp') Hnw1
      (by rw [Hsg1.2.2, ← Hrs_unst]; exact Hunst0) Hpf1 (RNMode.toG_tie_eq (fun hd => (Hcftie hd).1)) Hpre1
      (by rw [Hsg1.2.2]; exact HtrS) Hal (by rw [Hs1.2.2.2.1]; exact Hprev0)
      (Hsc1.1.2.2.2.2.1 hmd.1).2.2.2
      $$ [$Hphys $Hghost $Hmin $Hpm $Hlc1 $Hbw $Hcap1] as %err %s2 %md2 ⟨Hphys, Hghost, %Hst2⟩
    obtain ⟨⟨Hwf2, Hout2, Hns2, Hna2, Ha2, Hu2, Hsn2, Ht2, Hps2, Hpv2, Hsd2, Hsg2, Hsg2', Hsg2'', Hrl2,
      Hpg2, Hfl2, Hap2, Hack2, Hsrb2, Hapa2, Hip2, Hlg2⟩, Hend2, HAk2, HNs2⟩ := Hst2
    have Hsg2 := And.intro Hsg2 (And.intro Hsg2' Hsg2'')
    have Hc12 := Hout2.commit_mono
    obtain ⟨ca', rfl, Hca1, Hca2, Hca3, -⟩ := RNMode.stepOut_ca Hout2 Hns2 Hapa2
    icases ownRaftPhysC_logwf cf rnv.raft' id s2 $$ Hphys with ⟨%Hlw2, Hphys⟩
    -- (#33 S4) the step at the protocol level, and the scope kept
    icases ownRaftPhysC_cq cf rnv.raft' id s2 $$ Hphys with ⟨#Hcqs2, Hphys⟩
    icombine Hcq0 Hcqs2 gives %Hcqe
    have Hcqv : s2.cq = s1.cq := by
      rw [Hcq1]
      first | exact Hcqe.symm | exact Hcqe
    have HP := advStep_pure (k := rs.k) (rs := rs) (fp := fp) (a := s.logst.applied)
      Hcfe Hlift1 hq1 Hpst Hend2 HAk2 HNs2 Hsn2 Hpv2 (fun h => (Hrl2 h).1)
    icases ownRaftPhysC_trkDoms cf rnv.raft' id s2 $$ Hphys with ⟨%Hdom2, Hphys⟩
    icases ownStepGhost_leadNz γ _ cf id s2 $$ Hghost with ⟨%Hlt2, Hghost⟩
    have Hsc2 : RnScope md id rs s2 ∧ (md.transfer = true → XScopeOk γ md s2) := by
      refine ⟨RnScope.step hmd.2.1 Hsc1.1 Hcin HC HCl Hcfe ⟨rfl, rfl, rfl⟩ Hsg2.2.1 Hcqv
        (fun hr => ?_) (fun _ => ⟨Hpv2, Hsn2, HNs2⟩) (fun _ => by rw [Hsg2.2.2]) HP.2.2.1 Hdom1 Hdom2,
        fun ht => ?_⟩
      · obtain ⟨hpd, hp⟩ := Hsc1.1.2.2.2.1 hr
        have H := HP.2.1 hpd ((roEmpty_iff s1).1 hp)
        exact ⟨H.1, fun _ => H.2⟩
      · obtain ⟨hl0, hw0, -, hs0⟩ := Hsc1.2 ht
        refine ⟨fun hnv => ?_, fun p hp => hw0 p (by rw [Hsg2.2.2] at hp; exact hp), Hlt2,
          fun f hf => hs0 f (by rw [Hsg2.2.2] at hf; exact hf)⟩
        rcases HP.2.2.2 with e | e | ⟨e, hr⟩
        · rw [e]; exact hl0 hnv
        · exact .inl e
        · rw [e]; right
          refine id_mem_of_roleFn hmd.2.1 Hsc1.1 Hcin HC HCl HP.2.2.1.2 Hdom1 (fun hf => ?_)
          rw [toPState_role, hf] at hr; cases hr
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
      AdvAbs.termInv_step s s1 s2 p _ Hok1 Hsb1 Hti1 Ht2 Hps2 Hrl2,
      ⟨Hfl2.trans Hfl1.1, Int.le_trans Hfl1.2.1 Hap2, ?_⟩, fun fp h => Hpg2 fp (Hpg1 fp h),
      Hsf1.step Hsrb2,
      ⟨(List.suffix_append _ _).trans Hae1.1,
        fun Adm dec re h => Hae1.2 Adm dec re (HP.1 Adm dec _ re h)⟩, Hsc2⟩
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
    · intro hlt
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
    rw [ite_eq_left_of_eq_true _ _ (eq_true (AdvAbs.slice00_ok Hwfs).1)]
    wp_auto
    icases (ownSlice_slice (W64 0) (W64 0) _ _ _ (AdvAbs.slice00_ok Hwfs).2).1 $$ Hsteps
      with ⟨-, Hsl0, Hrest⟩
    ihave Hcap0 := ownSlice_slice_absorb_capacity _ _ (W64 0) (W64 0) (AdvAbs.slice00_ok Hwfs).2
      $$ [$Hrest $Hsteps_cap]
    have Hsub : subslice (sint.nat (W64 0)) (sint.nat (W64 0)) steps1 = [] := by
      simp [subslice]
    rw [Hsub]
    ihave #Hstr1 : ackInv γ { rs with steps := [], term := s1.term, capplied := ca, flw := false } s1
        $$ []
    · iapply ackInv_none; intro _ _ _ _ h; cases h
    have Hdrop : rs.steps.drop (sint.nat n) = [] := by
      apply List.drop_eq_nil_of_le
      have := AdvAbs.loop_done_nat Hif' Hn Hsl.1 Hsl.2
      rw [← Hlen]
      omega
    have Hdrop' : sts.drop (sint.nat n) = [] := by
      apply List.drop_eq_nil_of_le
      have := AdvAbs.loop_done_nat Hif' Hn Hsl.1 Hsl.2
      rw [Hpa.1, ← Hlen]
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
    icases ownRaftPhysC_applying cf rnv.raft' id s1 $$ Hphys with ⟨%Hac1, Hphys⟩
    icases ownRaftPhysC_logwf cf rnv.raft' id s1 $$ Hphys with ⟨%HlwE, Hphys⟩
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
    icases AdvAbs.ownStepGhost_applied_le γ rs.mode ⟨ca, rs.cfg, fp, ds⟩ cf id s1 $$ Hghost with ⟨%Hap, Hghost⟩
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
    -- (#33 S4) the in-progress boundary, the scope and the trace capability at the end state
    icases ownRaftPhysC_ipFacts cf rnv.raft' id s1 $$ Hphys with ⟨%Hipf1, Hphys⟩
    icases ownRaftPhysC_ipStored cf rnv.raft' id s1 $$ Hphys with ⟨%Hips1, Hphys⟩
    icases ownRaftPhysC_inprogress_pos cf rnv.raft' id s1 $$ Hphys with ⟨%Hipp1, Hphys⟩
    icases ownRaftPhysC_sdr cf rnv.raft' id s1 $$ Hphys with ⟨#Hsd1, Hphys⟩
    icombine Hsd0 Hsd1 gives %Hsde
    have Hsdr1 : s1.sdr = s.sdr := by first | exact Hsde.symm | exact Hsde
    icases ownRaftPhysC_cq cf rnv.raft' id s1 $$ Hphys with ⟨#Hcqs1, Hphys⟩
    icombine Hcq0 Hcqs1 gives %Hcqe1
    have Hcq1 : s1.cq = s.cq := by first | exact Hcqe1.symm | exact Hcqe1
    -- (antithesis parity B1, item 2b) the log still starts with the committed log handed out
    icases ownRaftPhysC_commitLe cf rnv.raft' id s1 $$ Hphys with ⟨%Hcm1, Hphys⟩
    icases ownStepGhost_cmt_ents γ _ cf id s1 rs.delivered
      (by rw [Hdlen, ← Hs1.1]; have := uint_Z_nonneg s1.logst.applying; omega) $$ Hdeliv Hghost
      with ⟨%Hen1, Hghost⟩
    have Htk1 : (s1.logst.sents ++ s1.logst.uents).take rs.delivered.length = rs.delivered :=
      AdvAbs.take_eq_of_ents (prev := s1.logst.prev) (by rw [Hs1.2.2.2.1]; exact Hprev0)
        (by simp only [List.length_append]; rw [Hdlen, ← Hs1.1]
            have := uint_Z_nonneg s1.logst.applying
            have hp1 : uint.Z s1.logst.prev.index' = 0 := by rw [Hs1.2.2.2.1]; exact Hprev0
            have := HlwE.2
            omega)
        Hen1
    ihave Hsc' := rnScopeAt_keepOpt (some md) rs
      { rs with steps := [], term := s1.term, capplied := ca, flw := false } s s1
      (fun _ h _ => by cases h; exact Hsc1.1) Hsg1.1 (hfl := ⟨Hsg1.2.1, Hcq1, Hsdr1⟩)
      (hx := fun _ h _ _ => by cases h; exact Hsc1.2 ‹_›) $$ Hsc
    ihave Hrntr := rnTrace_none (GF := GF) γ rnv.raft' id cf rs.delivered s1
      (by rw [Hsg1.2.2]; exact HtrS)
    iapply HΦ $$ %s1.term %ca
      %(toRState { rs with steps := [], term := s1.term, capplied := ca, flw := false } fp s1)
      %(uint.nat s1.logst.inprogress - 1)
    rw [advRS_none s1.term ca hsl]
    isplitl
    · iapply ownRawNodeAt_intro γ rn id
        { rs with steps := [], term := s1.term, capplied := ca, flw := false }
        (toRState { rs with steps := [], term := s1.term, capplied := ca, flw := false } fp s1) []
        (uint.nat s1.logst.inprogress - 1) (some md) s1
        cf fp
        { rnv with stepsOnAdvance' :=
            slice.slice rnv.stepsOnAdvance' Loc (W64 0) (W64 0) }
        sv hprev [] (Hcftie := RNTie.of_eq (fun hd => (Hcftie hd).1) Hcin.2.2.2.2)
        Hwf1 Hin Hasync (by rw [Hs1.1]; exact Hdlen) (by rw [Hs1.2.1]; exact Hunp)
        (fun h => by rw [Hs1.2.2.1]; exact Hsnap h) trivial rfl
        ⟨by rw [Hsg1.1]; exact Hstor.1, by show rs.sn = _; rw [Hsn1.2, Hsg1.2.2, ← Hsn0.2]; exact Hstor.2⟩
        ⟨fun h => Hpg1 fp (Hpvoff.1 h), by rw [Hsg1.2.2]; exact Hpvoff.2.1,
          by rw [Hsg1.2.2]; exact Hti1.2.2.2.1, fun h => by rw [Hsg1.2.2]; exact Hti1.2.2.2.2 h, Hsf1⟩
        (by rw [Hsg1.2.2]; exact Hrs_out)
        (by rw [Hsg1.2.2]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc1) HrnflA HloanA
        (Hsdt.ofRec Hs1.2.2.1 Hs1.2.2.2.2)
        Hrole (Hphs.keep rfl rfl rfl Hph1.1 Hs1.2.2.1 (.inl Hph1.2.1)) rfl (by omega)
        (by rw [Hsg1.2.2]; exact Hgtr) (by rw [Hsg1.2.2]; exact Hglq)
        $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsl0 Hcap0 [] Hdeliv Hstr1 Hloanc Hsloc' Hhist' Hledger' [Hdur] Hrntr Hsc' Hdd
      · iapply pendAt_none_nil γ id rs.bw hsl
      · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hs1.2.2.1 Hs1.2.2.2.1 (logStoreRec_stored Hs1.2.2.2.2) Hph1.1.1 Hph1.2.1 Hph1.2.2 $$ Hdur
    isplitr
    · ipureintro
      rw [Htrm]
      exact ⟨Hti1.1, Hti1.2.1⟩
    isplitr
    · ipureintro
      rw [Hpvoff.2.1]
      exact Hti1.2.2.2.1
    isplitr
    · ipureintro
      exact ⟨fun _ => ⟨Hca.1, Hca.2.1⟩, (fun l (h : rs.slent = some l) => by rw [hsl] at h; cases h),
        Hca.2.2.1⟩
    isplitr
    · ipureintro; exact fun _ => Hcmax
    ipureintro
    intro _ _ _
    refine ⟨fun Adm dec Hnu => (fun h => ⟨h.advanceEndR, fun _ => h⟩) (Hae1.2 Adm dec _ ?_),
      fun hl => ?_⟩
    · -- the queue stepped; the acknowledgements' `applied` (`StepR.advance`), with the configuration
      -- index at the entries handed out, which `applied` reached
      rw [Hdrop, Hdrop', advQ_nil_left]
      have Hcae : ca = max rs.capplied (uint.nat s1.logst.applied) := by
        rw [Hcmax Hcin.2.2.2.1]
        congr 1
        have h1 : uint.Z s1.logst.applied = uint.Z s.logst.applying :=
          Int.le_antisymm (by rw [← Hs1.1]; exact HlwE.1) Hge
        have h3 : (rs.delivered.length : Int) = (uint.nat s1.logst.applied : Int) := by
          rw [uint_nat_eq, h1, Hdlen, Int.toNat_of_nonneg (uint_Z_nonneg _)]
        exact_mod_cast h3
      have Hdl1 : uint.nat s1.logst.applied = rs.delivered.length := by
        have h1 : uint.Z s1.logst.applied = uint.Z s.logst.applying :=
          Int.le_antisymm (by rw [← Hs1.1]; exact HlwE.1) Hge
        have h3 : (rs.delivered.length : Int) = (uint.nat s1.logst.applied : Int) := by
          rw [uint_nat_eq, h1, Hdlen, Int.toNat_of_nonneg (uint_Z_nonneg _)]
        exact_mod_cast h3.symm
      subst Hcae
      refine .nil _ _ (.inr ⟨s1.logst.applied, .advance _ _ Hfl1.2.1
        (Int.le_trans HlwE.1 HlwE.2) ?_, rfl⟩)
      rw [← Hps] at Hnu
      rw [Hdl1]
      refine CfgKeep.congr (AdvAbs.take_append_congr ?_) Hnu
      show (s.logst.sents ++ s.logst.uents).take _ = (s1.logst.sents ++ s1.logst.uents).take _
      rw [Htk0, Htk1]
    · have Hpz1 : uint.Z s1.logst.prev.index' = 0 := by rw [Hs1.2.2.2.1]; exact Hprev0
      have hlen : ip = (s.logst.sents ++ s.logst.uents).length := by rw [hl, ← Hps]; rfl
      obtain ⟨h1, h2⟩ := adv_ip_end Hpz1 Hip hlen (Hst0 hl) (logStoreRec_stored Hs1.2.2.2.2)
        Hph1.2.1 Hipf1.1.2 (Hips1 (by rw [Hs1.2.2.1]; exact Hsnn))
      rw [h1, ← Hps]
      exact h2

/-- **`RawNode.Advance`, strengthened** (`RawNode.Advance.absSpec`). -/
theorem RawNode.Advance.wp_absProof (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG)) :
    RawNode.Advance.absSpec (GF := GF) (hG := hG) := by
  intro sc hsc
  cases sc with
  | none => exact RawNode.Advance.absProofOut wp_raft_Step
  | some md => exact RawNode.Advance.wp_proofAbsIn wp_raft_Step md (hsc md rfl)

end proof

end EtcdGrove
end Perennial
