-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RawNode__acceptReady.lean` (etc/copy-part.py; rerun it, do not edit).
/- `RawNode.acceptReady`, Lean-first (2026-10-10): the second half of the proof of
`RawNode.Ready` (`RawNode__Ready.lean` until then, itself the port of
election_proof/proof_RawNode__Ready.v at 857d09190, finished in Lean), from the call of
`acceptReady` on, starting from `ownRawNodeReady`. The node after `Ready` is
`readyNstate`, the queue `readySteps`, both internal to this proof.

Lean notes: `ready_rnstate`, `ready_nstate` are `readySteps` (only the queue: the
previous `SoftState`/`HardState` are no longer in `RNState`), `readyNstate`; Rocq's
`pending.self <$> selfs` is `selfs.map Pending.self`. `needStorageAppendRespMsg`,
`newStorageAppendRespMsg` and `newStorageApplyRespMsg`, stepped through inline in Rocq,
got local specs (`wp_*_inline`) until 2026-10-16 (raft v3.7: specs of their own, so
`hasNextOrInProgressUnstableEnts`, `IsEmptySnap` and `lastEntryID` are no longer this
proof's callees); the Rocq `wp_if_join`s are `wp_join`s.
`to_pstate_ready`, `nstate_rel_ready`, `ready_ce_last`, `selfmsgs`, `selfmsgs_take_S`,
`self_pending`, `self_pending_own` are `toPState_ready`, `nstateRel_ready`,
`ready_ce_last`, `selfmsgs`, `selfmsgs_take_succ`, `self_pending`, `self_pending_own`
(Rocq's `selfabs`, the self-addressed messages' abstractions, went on 2026-10-10: the
queue records the messages' terms, `selfPending`).

Raft v3.7 (2026-10-16, stage R5, `notes/decisions.md` D8): `rd.HardState` is `nil` or a
read-only hard state, stored into `prevHardSt` when not empty (`hsRO_of_hsOpt`); each
`msgsAfterAppend` message's `GetTo` reads its ownership (the self-addressed ones owned in
`Hself`, a half of the others in `Hother`: the other halves were handed out); the
self-addressed ones move to `stepsOnAdvance` as `msgIn`s (`self_pending`, `LemmasReadyR`);
the acknowledgements are built by `newStorageAppendRespMsg`/`newStorageApplyRespMsg`, whose
specs replace the old inline ones, and own nothing beyond their `msgIn` (no `pendingOwn`: an
apply acknowledgement is not a `MsgApp`, so no capacity); the last committed entry's index
is read with `GetIndex` through its read-only pointer (`entsRO_lookup`).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasReadyR
public import RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeReadyAt
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedReady
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasMemstorage
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__acceptReady
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsEmptyHardState
public import RaftNoAx.Spec.go_etcd_io.raft.v3.needStorageApplyRespMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__acceptUnstable
public import RaftNoAx.Spec.go_etcd_io.raft.v3.entsSize
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__acceptApplying
public import RaftNoAx.Spec.go_etcd_io.raft.v3.traceReady
public import RaftNoAx.Spec.go_etcd_io.raft.v3.needStorageAppendRespMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.newStorageAppendRespMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.newStorageApplyRespMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetTo
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section helpers
variable [GooseExts]

/-- (D22 S-d3a) The log a `Ready` accepts: with a snapshot, the storage lent (`ownRaftLog_lend`);
(U8 v2, raft-final) the terms of the committed log handed out certified up to `dk`
(`ownRaftLog_certify`), as `rdyLog`. -/
def rdyLs (L : Option SnapLoan) (ls : LogState) (dk : Nat := ls.dtk) : LogState :=
  if L.isSome then lendLog { ls with dtk := dk } else { ls with dtk := dk }

theorem rdyLog_true (L : Option SnapLoan) (ls : LogState) (dk : Nat := ls.dtk) :
    rdyLog true L.isSome ls dk = logHanded (rdyLs L ls dk) := by
  unfold rdyLog rdyLs; cases L <;> rfl

/-- (D22 S-d3a) The trip of a loan's snapshot (`NGhost.snp`). -/
def loanTrip (L : Option SnapLoan) : Option SnapTrip :=
  L.map (fun l => snapTrip l.snap l.snap.Metadata'.ConfState'.lists)

/-- The node after `Ready`: the outbox handed to the application, the unstable entries
in progress and the handed-out ones the application's to persist (`logAcceptUnstable`),
`applying` at the last committed entry handed out (`logAcceptApplying`; `sz` is
`entsSize` of them), and (2026-10-13) the `ReadState`s handed out (`r.readStates = nil`). -/
def readyNstate (s : NState) (L : Option SnapLoan) (ce : List EntryM) (sz : w64)
    (dk : Nat := s.logst.dtk) : NState :=
  { s with outbox := [],
           logst := logAcceptApplying (logAcceptUnstable (rdyLs L s.logst dk)) ce sz,
           gh := { s.gh with outlb := 0, unst := false, slent := L.isSome, snp := loanTrip L },
           rd := { s.rd with states := [] } }

/-- (2026-10-25, T-M M2b) A `Ready` keeps what a pre-candidate's campaign guard reads: the log's
boundary, entries, commit index, `applied`, pending snapshot and the role (`PreGuardF`). -/
theorem readyNstate_guard {fp : List EntryM} {s : NState} {L : Option SnapLoan} {ce : List EntryM}
    {sz : w64} {dk : Nat} (h : PreGuardF fp s) : PreGuardF fp (readyNstate s L ce sz dk) := by
  have e : (readyNstate s L ce sz dk).logst.prev = s.logst.prev ∧
      (readyNstate s L ce sz dk).logst.sents = s.logst.sents ∧
      (readyNstate s L ce sz dk).logst.uents = s.logst.uents ∧
      (readyNstate s L ce sz dk).logst.committed = s.logst.committed ∧
      (readyNstate s L ce sz dk).logst.applied = s.logst.applied ∧
      (readyNstate s L ce sz dk).logst.snap = s.logst.snap := by
    unfold readyNstate logAcceptApplying logAcceptUnstable rdyLs lendLog
    split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := e
  intro hl hp
  rw [h1] at hl
  obtain ⟨hs, hn, hc⟩ := h hl hp
  refine ⟨by rw [h6]; exact hs, ?_, ?_⟩
  · rw [h2, h3, h4, h5]; exact hn
  · rw [h2, h3, h5]; exact hc

/-- (2026-10-28, stage U0) A `Ready` keeps the role and the pending snapshot (`SnapFol`). -/
private theorem readyNstate_snapFol {s : NState} {L : Option SnapLoan} {ce : List EntryM}
    {sz : w64} {dk : Nat} (h : SnapFol s) : SnapFol (readyNstate s L ce sz dk) := by
  have e : (readyNstate s L ce sz dk).logst.snap = s.logst.snap := by
    unfold readyNstate logAcceptApplying logAcceptUnstable rdyLs lendLog
    split <;> split <;> rfl
  intro hs
  exact h (e ▸ hs)

/-- The local messages `acceptReady` queues for `Advance`: the self-addressed responses
from `msgsAfterAppend` (`selfs`, each `selfPending`), an acknowledgement of the log up to
its last entry if there were unstable entries, and an acknowledgement of the committed
entries handed out, if any. -/
def readySteps (s : NState) (L : Option SnapLoan) (selfs : List Pending) (ce : List EntryM) :
    List Pending :=
  selfs ++
  (if s.logst.uents = [] ∧ L = none then []
   else [Pending.appendAck s.term s.logst.prev
     (if s.logst.uents ≠ [] then some (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents))
      else none) (L.map SnapLoan.snap)]) ++
  (if ce = [] then [] else [Pending.applyAck ce])

/-- `StepsOk` of the acknowledgements `Ready` queues after the self-addressed
responses. -/
theorem ready_stepsOk (s' : NState) (t : w64) (b : entryID) (last : Option entryID)
    (sn : Option SnapshotM) (ce : List EntryM)
    (u : Prop) [Decidable u]
    (Ht : uint.Z t ≤ uint.Z s'.term)
    (Hl : ¬ u → ∀ x, last = some x → plogLast b s'.logst.stored = x ∧ 1 ≤ uint.Z t)
    (Hce : ∀ e, ce.getLast? = some e →
      uint.Z e.Index' ≤ uint.Z s'.logst.committed ∧ uint.Z e.Index' ≤ uint.Z s'.logst.applying) :
    StepsOk s' ((if u then [] else [Pending.appendAck t b last sn]) ++
                (if ce = [] then [] else [Pending.applyAck ce])) := by
  by_cases hu : u <;> by_cases hc : ce = [] <;>
    simp only [hu, hc, ↓reduceIte, List.nil_append, List.singleton_append]
  · trivial
  · intro p Hp
    rw [List.mem_singleton] at Hp
    subst Hp
    exact Hce
  · exact ⟨⟨Ht, Hl hu⟩, fun p Hp => by cases Hp⟩
  · refine ⟨⟨Ht, Hl hu⟩, fun p Hp => ?_⟩
    rw [List.mem_singleton] at Hp
    subst Hp
    exact Hce

/-- `StepsOk` of self-addressed responses in front of a `StepsOk` queue. -/
theorem stepsOk_selfs (s : NState) (selfs rest : List Pending)
    (Hs : ∀ p ∈ selfs, (∃ pv t, p = .self pv t) ∧ PendingOk s p) (Hr : StepsOk s rest) :
    StepsOk s (selfs ++ rest) := by
  induction selfs with
  | nil => exact Hr
  | cons p ps IH =>
    obtain ⟨⟨pv, t, rfl⟩, Hp⟩ := Hs p List.mem_cons_self
    exact ⟨Hp, IH (fun q Hq => Hs q (List.mem_cons_of_mem _ Hq))⟩

/-- (D22 S-d3a) What `acceptUnstable` and `acceptApplying` keep of the log. -/
theorem accept_fields (ls : LogState) (ce : List EntryM) (sz : w64) :
    (logAcceptApplying (logAcceptUnstable ls) ce sz).prev = ls.prev ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).snap = ls.snap ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).storage = ls.storage ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).committed = ls.committed ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).lent = ls.lent ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).ksn = ls.ksn ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).sat = false ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).sip = (ls.sip || ls.snap.isSome) ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).fl = ls.fl ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).applied = ls.applied ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).stored = ls.sents ++ ls.uents ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).unpersisted = nextUnstable ls ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).uents = ls.uents ∧
    (logAcceptApplying (logAcceptUnstable ls) ce sz).sents = ls.sents := by
  unfold logAcceptApplying logAcceptUnstable
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Ready` changes nothing the protocol sees but the outbox and (2026-10-13) the
`ReadState`s. -/
theorem toPState_ready (s : NState) (L : Option SnapLoan) (ce : List EntryM) (sz : w64)
    {dk : Nat} :
    toPState (readyNstate s L ce sz dk) =
      { toPState s with outbox := [], rd := { (toPState s).rd with states := [] } } := by
  have e := accept_fields (rdyLs L s.logst dk) ce sz
  have hr : (rdyLs L s.logst dk).prev = s.logst.prev ∧ (rdyLs L s.logst dk).sents = s.logst.sents ∧
      (rdyLs L s.logst dk).uents = s.logst.uents ∧
      (rdyLs L s.logst dk).committed = s.logst.committed := by
    unfold rdyLs lendLog; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have h1 : (readyNstate s L ce sz dk).logst.prev = s.logst.prev := e.1.trans hr.1
  have h2 : (readyNstate s L ce sz dk).logst.sents = s.logst.sents := e.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr.2.1
  have h3 : (readyNstate s L ce sz dk).logst.uents = s.logst.uents := e.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hr.2.2.1
  have h4 : (readyNstate s L ce sz dk).logst.committed = s.logst.committed := e.2.2.2.1.trans hr.2.2.2
  unfold toPState
  rw [h1, h2, h3, h4]
  by_cases h : s.role = .leader <;> simp [readyNstate, h, rdNL] <;> exact ⟨rfl, rfl⟩

/-- (antithesis parity B1) `Ready` over `RState`: the protocol reading as `toPState_ready`, the
bookkeeping (`applied`, `pendingConfIndex`, the pending snapshot) kept. -/
theorem toRState_ready (rs rs' : RNState) (fp : List EntryM) (s : NState) (L : Option SnapLoan)
    (ce : List EntryM) (sz : w64) {dk : Nat} (hc : rs'.capplied = rs.capplied ∧ rs'.cfg = rs.cfg)
    {gc : CCState} :
    toRState rs' fp (readyNstate s L ce sz dk) gc =
      { toRState rs fp s gc with
          p := { toPState s with outbox := [], rd := { (toPState s).rd with states := [] } } } := by
  have e : (readyNstate s L ce sz dk).logst.applied = s.logst.applied ∧
      (readyNstate s L ce sz dk).logst.snap = s.logst.snap := by
    unfold readyNstate logAcceptApplying logAcceptUnstable rdyLs lendLog
    split <;> split <;> exact ⟨rfl, rfl⟩
  unfold toRState
  rw [toPState_ready, e.1, e.2, hc.1]
  rfl

end helpers

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

-- (2026-11-11, slice 28n) the `Ready` line's fire and tokens raised the proof past the default budget
set_option maxHeartbeats 400000 in
theorem RawNode.acceptReady.wp_proof
    (wp_IsEmptyHardState : IsEmptyHardState.spec (GF := GF) (hG := hG))
    (wp_needStorageApplyRespMsg : needStorageApplyRespMsg.spec (GF := GF) (hG := hG))
    (wp_raftLog_acceptUnstable : raftLog.acceptUnstable.spec (GF := GF) (hG := hG))
    (wp_entsSize : entsSize.spec (GF := GF) (hG := hG))
    (wp_raftLog_acceptApplying : raftLog.acceptApplying.spec (GF := GF) (hG := hG))
    (wp_traceReady : traceReady.spec (GF := GF) (hG := hG))
    (wp_needStorageAppendRespMsg : needStorageAppendRespMsg.spec (GF := GF) (hG := hG))
    (wp_newStorageAppendRespMsg : newStorageAppendRespMsg.spec (GF := GF) (hG := hG))
    (wp_newStorageApplyRespMsg : newStorageApplyRespMsg.spec (GF := GF) (hG := hG))
    (wp_Message_GetTo : raftpb.Message.GetTo.spec (GF := GF) (hlc := HasLC.hasLC))
    (wp_Entry_GetIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hlc := HasLC.hasLC)) :
    RawNode.acceptReady.spec (GF := GF) (hG := hG) := by
  intro γ rn id rs rd ce es ms h L s sc hsc0 Hbnd
  have Hsa0 := scAsync_of4 hsc0
  wp_start as H
  iNamed H
  -- (2026-10-28, stage U3c) a lent snapshot's committed log ends at its id
  ihave %HlastL : ⌜∀ l, L = some l → plogLast base0 l.dlv = snapId l.snap⌝ $$ [Hrn]
  · cases L with
    | none => ipureintro; intro l hl; cases hl
    | some l0 =>
      ihave Hrn' : ownRawNodeReady γ rn id rs rd ce es ms true (some l0) $$ [Hrn]
      · iunfold ownRawNodeReady; iexists s; iexact Hrn
      icases ownRawNodeReady_loanLast γ rn id rs rd ce es ms true l0 $$ Hrn' with ⟨%Hx, -⟩
      ipureintro; intro l hl; cases hl; exact Hx
  -- (#33 S4) the scope, read
  icases rnScopeAt_pureOpt sc rs s $$ Hsc with ⟨%Hscope, Hsc⟩
  iNamed Hrn
  iunfold ownRaftPhysReady at Hphys
  icases Hphys with ⟨%rss, %sl1, %sl2, %ms1, %ms2, Hv⟩
  iNamed Hv
  -- (D22 S-d3a) the log as the hand-out left it: with a snapshot, the storage lent
  generalize Hls0 : rdyLs L s.logst (max s.logst.dtk (dlvAfter rs.delivered ce L).length) = ls0
  have Hls0f : ls0.prev = s.logst.prev ∧ ls0.sents = s.logst.sents ∧ ls0.uents = s.logst.uents ∧
      ls0.committed = s.logst.committed ∧ ls0.applying = s.logst.applying ∧
      ls0.applied = s.logst.applied ∧ ls0.snap = s.logst.snap ∧ ls0.fl = s.logst.fl ∧
      ls0.storage = s.logst.storage ∧ ls0.unpersisted = s.logst.unpersisted ∧
      ls0.inprogress = s.logst.inprogress ∧ ls0.ksn = s.logst.ksn ∧ ls0.sip = s.logst.sip ∧
      ls0.lent = L.isSome := by
    rw [← Hls0]; unfold rdyLs
    cases L with
    | none =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      show s.logst.lent = false
      have h1 := Hgh_unst.1.2.1.1
      have h2 := Hloan.1.1
      rw [Hloan.2] at h2
      rw [h1, h2]; rfl
    | some _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ihave Hlog : ownRaftLog s.log (logHanded ls0) $$ [Hlog]
  · iExactEq Hlog
    rw [rdyLog_true L s.logst (max s.logst.dtk (dlvAfter rs.delivered ce L).length), Hls0]
  subst Hes
  -- ghost facts, read before anything moves; the ghost state is at the drained outbox
  -- (`ownRawNodeReady_handout`, 2026-10-13), the outbox's messages' facts in `Hout`
  simp only [↓reduceIte]
  iunfold ownStepGhost at Hghost
  icases Hghost with ⟨Hghost, Hrest⟩
  icases ghostRest_nsLink γ _ cf id _ $$ Hrest with ⟨%Hnl, Hrest⟩
  -- (D22 S-b′3) the queued messages' certificates, through the storage's link
  icases ghostRest_certLink γ _ cf id _ $$ Hrest with ⟨#Hlink, Hrest⟩
  -- (raft-final) the transfer records' witnesses, for the self-addressed responses' `isRaftMsg`
  icases ghostRest_xfW γ _ cf id _ $$ Hrest with ⟨#Hxw, Hrest⟩
  ihave #HscertAll := qSrcs_mono _ (ms1 ++ ms2) (· ∈ s.logst.ksn) (fun _ => True)
    (fun _ _ => trivial) $$ Hscert
  imod qCerts_of_srcs γ _ (ms1 ++ ms2) ⊤ CoPset.subseteq_top $$ Hlink HscertAll with #Hqc
  icases ownRaftGhost_storedRecs_keep _ _ _ $$ Hghost with ⟨Hghost, #Hlr⟩
  icases ownRaftGhost_terms_le _ _ _ $$ Hghost with ⟨%Htle, Hghost⟩
  -- (2026-12-01, #66 T3b) a full prefix of the boundary with its records, for `durTie_intro`
  icases (entails_wand (persistent_entails_left (ownRaftGhost_cmt γ id _))) $$ Hghost
    with ⟨Hghost, %fpR, %HfpR, #HfrR, -⟩
  -- (2026-11-11, slice 28n) at a traced cluster, the log's numbers within the trace's bound, for the
  -- `Ready` line's event (`Hbnd`'s receipts' fit)
  imod ownRaftGhost_traceBoundIf γ id _ (γ.reTrace ≠ none) (fun h => (Hbnd h).2) $$ Hghost
    with ⟨%Hnb, Hghost⟩
  icases ownRaftLog_ready_wf _ _ $$ Hlog with ⟨%Hwf1, Hlog⟩
  icases ownRaftLog_committed _ _ $$ Hlog with ⟨%Hwf2, Hlog⟩
  icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hwf3, Hlog⟩
  icases ownRaftLog_wf _ _ $$ Hlog with ⟨%Hidx, Hlog⟩
  icases ownRaftLog_snap_facts _ _ $$ Hlog with ⟨%Hsfa, Hlog⟩
  simp only [logHanded] at Hwf1 Hwf2 Hwf3 Hidx
  obtain ⟨Hf_prev, Hf_sents, Hf_uents, Hf_cm, Hf_apg, Hf_ap, Hf_snap, Hf_fl, Hf_st, Hf_unp, Hf_ip,
    Hf_ksn, Hf_sip, Hf_lent⟩ := Hls0f
  rw [Hf_prev, Hf_sents, Hf_uents] at Hidx
  rw [Hf_prev, Hf_sents, Hf_uents, Hf_cm] at Hwf2
  -- (D22 S-d3b) with unstable entries, the term past `0`: the last entry's term, at most the
  -- term (`TermsLe`), is a record's (`storedRecs_last_term`)
  ihave %Hterm1 : ⌜s.logst.uents ≠ [] → 1 ≤ uint.Z s.term⌝ $$ []
  · by_cases hu : s.logst.uents = []
    · ipureintro; exact fun h => absurd hu h
    · have Hw := Hwf3
      rw [Hf_prev, Hf_sents, Hf_uents] at Hw
      icases storedRecs_last_term γ _ _ (by simp [toPState, hu])
          (by simp only [toPState, List.length_append]; push_cast; omega) $$ Hlr with %Hlt
      ipureintro
      intro _
      have h2 := Htle _ _ Hlt.2
      have h1 := Hlt.1
      simp only [toPState] at h2 h1 ⊢
      apply Int.not_lt.1
      intro hlt
      have h0 : uint.Z (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)).term' = 0 := by
        have := uint_Z_nonneg (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)).term'
        omega
      exact h1 (uint_Z_inj.mp (by rw [h0]; rfl))
  icases Hrdrs with ⟨%sts, #Hrdsts, %Hsts⟩
  ihave %Hstl := readStatesPts_len _ _ $$ Hrdsts
  icases Hrdhard with ⟨%hrd, #Hrdhard, #Hrdw, %Hhseq⟩
  ihave #Hrdhard := hsOptC_hsOpt _ _ $$ Hrdhard
  -- (D22l) the caller's hard state is the `Ready`'s
  ihave %Hhh := hsOpt_agree rd.HardState' hrd h $$ [Hrdhard Hh]
  · isplitl [] <;> iassumption
  subst Hhh
  -- (D22 S-d3a) the `Ready`'s snapshot: the loan's facts, the node's half of the snapshot
  icases rdSnapRel_facts γ rs rd ce L s $$ Hrdz with ⟨%Hrdp, Hrdz⟩
  have Hce0' : ∀ l, L = some l → ce = [] := fun l hl => (Hrdp.2 l hl).2.2.2.2.2.2.1
  -- the snapshot pointer as `needStorageAppendRespMsg` reads it: `nil`, or half of it
  ihave Hsno : iprop(snapOpt rd.Snapshot' (DFrac.own (1 : Qp).half) (L.map SnapLoan.snap) ∗
      loanCom γ L) $$ [Hrdz]
  · cases L with
    | none =>
      simp only [rdSnapRel, snapOpt, Option.map_none, loanCom]
      icases Hrdz with %Hz
      isplitr
      · ipureintro; exact Hz.1
      ipureintro; trivial
    | some l =>
      simp only [rdSnapRel, snapOpt, Option.map_some, loanCom]
      icases Hrdz with ⟨Hs, #Hc, #Hd, %Hz⟩
      rw [← Hz.1]
      iframe Hs Hc Hd
      ipureintro; exact ⟨Hz.2.2.2.2.2.2.2.2.2.2.2, HlastL l rfl⟩
  icases Hsno with ⟨Hsno, #Hloanc⟩
  have Hsnne : ∀ sv, L.map SnapLoan.snap = some sv → sv.Metadata'.Index' ≠ W64 0 := by
    intro sv hsv
    cases hl : L with
    | none => rw [hl] at hsv; cases hsv
    | some l =>
      rw [hl] at hsv; cases hsv
      have := (Hrdp.2 l hl).2.2.2.2.1
      intro h0; rw [h0] at this; simp at this
  wp_auto
  -- `if rd.SoftState != nil { rn.prevSoftSt = rd.SoftState }`: either way `prevSoftSt`
  -- points to a read-only `SoftState`
  -- (durability stage II, G2) and the `Ready`'s soft state as `softStateIs`, at the role `prevSoftSt`
  -- then has
  wp_join iprop(rn_ptr ↦ rn ∗ rd_ptr ↦ rd ∗
      ∃ (psp : Loc) (v : SoftState), rawNodeOwn rn { rnv with prevSoftSt' := psp } ∗ psp ↦□ v ∗
        ∃ ss : Option (w64 × StateType), softStateIs rd.SoftState' ss ∗
          ⌜roleAfter rs.role ss = v.RaftState' ∧ (rd.SoftState' = null → ss = none)⌝)
    with [Hrn rn rd] as ⟨rn, rd, %psp, %v, Hrn, #Hpsp, Hss0⟩
  · iframe rn rd
    iexists rnv.prevSoftSt', sv
    iframe Hsoft
    iframe Hrn
    iexists none
    unfold softStateIs
    ipureintro
    exact ⟨Hif, Hrole, fun _ => rfl⟩
  · icases Hrdsoft with (%Hn | ⟨%v, #Hv⟩)
    · exact absurd Hn Hif
    iframe rn rd
    iexists rd.SoftState', v
    iframe Hv
    iframe Hrn
    iexists some (v.Lead', v.RaftState')
    unfold softStateIs
    icases typedPointsto_split _ _ _ $$ Hv with Hv'
    simp only [TypedPointsto.typedPointstoDef]
    iNamed Hv'
    iframe Lead RaftState
    ipureintro; exact ⟨Hif, rfl, fun h => absurd h Hif⟩
  -- `if !IsEmptyHardState(rd.HardState) { rn.prevHardSt = rd.HardState }`: either way
  -- `prevHardSt` points to a read-only hard state
  wp_apply wp_IsEmptyHardState $$ [$Hrdhard]
  -- (D22l) its record moves to `phsNext rs.phs hrd`, its witness kept
  wp_join iprop(rn_ptr ↦ rn ∗ rd_ptr ↦ rd ∗
      ∃ (ph : Loc) (hph : HardStateM),
        rawNodeOwn rn { rnv with prevSoftSt' := psp, prevHardSt' := ph } ∗
          prevHS γ ph hph (phsNext rs.phs hrd))
    with [Hrn rn rd] as ⟨rn, rd, %ph, %hph, Hrn, #Hph⟩
  · iframe rn rd
    iexists rnv.prevHardSt', hprev
    rw [phsNext_empty _ _ (by first | exact Hif | exact Classical.not_not.1 Hif | simpa using Hif)]
    iframe Hhard
    iexact Hrn
  · iframe rn rd
    iexists rd.HardState', hrd
    iframe Hrn
    rw [phsNext_ne _ _ Hif]
    ihave #Hro := hsRO_of_hsOpt _ _ Hif $$ Hrdhard
    iapply prevHS_intro $$ Hro Hrdw
  -- `if len(rd.ReadStates) != 0 { rn.raft.readStates = nil }`: either way the node has no
  -- `ReadState` left
  wp_join iprop(rn_ptr ↦ rn ∗ rd_ptr ↦ rd ∗
      rawNodeOwn rn { rnv with prevSoftSt' := psp, prevHardSt' := ph } ∗
      ∃ rs', rnv.raft'.[raft, go!"readStates"] ↦ rs' ∗ readStatesPts rs' [] ∗
        ownSliceCap ReadState rs' (DFrac.own 1))
    with [rn rd Hrn Hf_readStates HreadStates_cap]
    as ⟨rn, rd, Hrn, %rs', Hf_readStates, #HreadStates', HreadStates_cap'⟩
  · first
      | (iframe rn rd Hrn
         iexists slice.nil
         iframe Hf_readStates
         isplitr
         · iapply readStatesPts_nil
         · iapply ownSliceCap_nil
         done)
      | (have He : s.rd.states = [] := by
           apply Hsts
           apply List.eq_nil_of_length_eq_zero
           rw [Hstl.1]
           have Hz : rd.ReadStates'.len = W64 0 := by
             first | exact Hif | (apply Classical.byContradiction; intro h; exact Hif h)
           rw [Hz]; rfl
         iframe rn rd Hrn
         iexists rss
         iframe Hf_readStates HreadStates_cap
         rw [← He]
         iexact HreadStates
         done)
  · first
      | (iframe rn rd Hrn
         iexists slice.nil
         iframe Hf_readStates
         isplitr
         · iapply readStatesPts_nil
         · iapply ownSliceCap_nil
         done)
      | (have He : s.rd.states = [] := by
           apply Hsts
           apply List.eq_nil_of_length_eq_zero
           rw [Hstl.1]
           have Hz : rd.ReadStates'.len = W64 0 := by
             first | exact Hif | (apply Classical.byContradiction; intro h; exact Hif h)
           rw [Hz]; rfl
         iframe rn rd Hrn
         iexists rss
         iframe Hf_readStates HreadStates_cap
         rw [← He]
         iexact HreadStates
         done)
  rw [Hasync]
  ihave %Hs0 := ownSlice_len _ _ _ $$ Hsteps
  have Hs0' : rnv.stepsOnAdvance'.len = W64 0 := by
    simp only [List.length_nil] at Hs0
    word
  wp_auto
  rw [Hs0']
  wp_auto
  -- `for _, m := range r.msgsAfterAppend { if m.GetTo() == r.id {
  -- rn.stepsOnAdvance = append(rn.stepsOnAdvance, m) } }`: each `GetTo` reads the message
  -- through what the node keeps of it (`Hself`: whole; `Hother`: a half)
  ihave IH : iprop(∃ (n : w64) (stl : GoSlice) (mv : Loc),
      "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mv ∗
      "Hrn" ∷ rawNodeOwn rn { rnv with prevSoftSt' := psp, prevHardSt' := ph, stepsOnAdvance' := stl } ∗
      "Hsteps" ∷ stl ↦* (selfmsgs id (ms2.take (sint.nat n))).map QMsg.loc ∗
      "Hsteps_cap" ∷ ownSliceCap Loc stl (DFrac.own 1) ∗
      "HmsgsAA" ∷ sl2 ↦* ms2.map QMsg.loc ∗
      "Hself" ∷ ([∗list] q ∈ ms2, selfOwn s.gh.sn.sz id q) ∗
      "Hother" ∷ ([∗list] q ∈ ms2, otherHalf id q) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (ms2.length : Int)⌝)
    $$ [i m Hrn Hsteps Hsteps_cap HmsgsAA Hself Hother]
  · iexists W64 0, rnv.stepsOnAdvance', null
    have H0 : sint.nat (W64 0) = 0 := rfl
    rw [H0, List.take_zero]
    simp only [selfmsgs, List.filter_nil, List.map_nil, named]
    iframe i m Hsteps Hsteps_cap HmsgsAA Hself Hother
    isplitl [Hrn]
    · rw [Hasync]
      iexact Hrn
    · ipureintro; word
  wp_for IH
  ihave %Hl3 := ownSlice_len _ _ _ $$ HmsgsAA
  simp only [List.length_map] at Hl3
  wp_if_destruct
  · have Hlt : sint.Z n < sint.Z sl2.len := by simpa using Hif
    list_elem ms2 (sint.nat n) as mm
    have Hmml : (ms2.map QMsg.loc)[sint.nat n]? = some mm.loc := by
      rw [List.getElem?_map, Hmm_lookup]; rfl
    rw [ite_pos' (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl2.len from ⟨Hn.1, Hlt⟩)]
    wp_apply wp_load_slice_index sl2 (sint.Z n) (ms2.map QMsg.loc) (DFrac.own 1) mm.loc Hn.1
      $$ [HmsgsAA] with HmsgsAA
    · iframe
      ipureintro
      exact Hmml
    have HnB := sint_loop_succ n sl2.len ms2.length Hn Hl3 Hlt
    have HnS : sint.nat (n + W64 1) = sint.nat n + 1 := HnB.1
    by_cases hs : mm.st.msg.To' = id
    · have hsq : isSelfQ id mm = true := decide_eq_true hs
      icases bigSepL_acc_same (fun q => selfOwn (GF := GF) s.gh.sn.sz id q) ms2 _ mm Hmm_lookup $$ Hself
        with ⟨Hmm, Hself⟩
      ihave Hmm : qOwn s.gh.sn.sz mm $$ [Hmm]
      · unfold selfOwn; simp only [hsq, ↓reduceIte]; iexact Hmm
      icases msgOwnZ_read s.gh.sn.sz mm.loc mm.st $$ Hmm with ⟨Hmm, Hmmb⟩
      wp_apply (wp_Message_GetTo.1 mm.loc dqh DFrac.discard false mm.st) $$ [$Hmm]
        as Hmm
      ihave Hmm := Hmmb $$ Hmm
      ihave Hself := Hself $$ [Hmm]
      · unfold selfOwn; simp only [hsq, ↓reduceIte]; iexact Hmm
      rw [hs]
      wp_auto
      -- to oneself: queued to step on `Advance`
      wp_apply wp_slice_literal
      try (isplitr; (ipureintro; rfl))
      iintro %stl1 ⟨Hsl1, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hsteps $Hsteps_cap $Hsl1] as %stl' ⟨Hsteps, Hsteps_cap, -⟩
      wp_for_post
      iframe
      iexists n + W64 1, stl', mm.loc
      rw [HnS, selfmsgs_take_succ _ _ _ _ Hmm_lookup, ite_pos' hs, List.map_append,
        List.map_cons, List.map_nil]
      iframe
      ipureintro; exact HnB.2
    · have hsq : isSelfQ id mm = false := decide_eq_false hs
      icases bigSepL_acc_same (fun q => otherHalf (GF := GF) id q) ms2 _ mm Hmm_lookup $$ Hother
        with ⟨Hmm, Hother⟩
      ihave Hmm : msgOwn mm.loc (DFrac.own (1 : Qp).half) mm.st $$ [Hmm]
      · unfold otherHalf; simp only [hsq, Bool.false_eq_true, ↓reduceIte]; iexact Hmm
      wp_apply (wp_Message_GetTo.1 mm.loc (DFrac.own (1 : Qp).half) DFrac.discard false mm.st)
        $$ [$Hmm] as Hmm
      ihave Hother := Hother $$ [Hmm]
      · unfold otherHalf; simp only [hsq, Bool.false_eq_true, ↓reduceIte]; iexact Hmm
      wp_if_destruct
      · exact absurd rfl hs
      wp_for_post
      iframe
      iexists n + W64 1, stl, mm.loc
      rw [HnS, selfmsgs_take_succ _ _ _ _ Hmm_lookup, ite_neg' hs, List.append_nil]
      iframe
      ipureintro; exact HnB.2
  have Hn2 : sint.nat n = ms2.length := by
    have : ¬ sint.Z n < sint.Z sl2.len := by simpa using Hif
    exact sint_loop_done n sl2.len ms2.length Hn Hl3 this
  rw [show ms2.take (sint.nat n) = ms2 from List.take_of_length_le (by omega)]
  -- `needStorageAppendRespMsg(r, rd)`: unstable entries, or (D22 S-d3a) a snapshot handed out
  wp_apply (wp_needStorageAppendRespMsg rnv.raft' s.log (logHanded ls0) rd _ (L.map SnapLoan.snap)
      Hsnne)
    $$ [$Hf_raftLog $Hlog $Hsno] as ⟨Hf_raftLog, Hlog, Hsno⟩
  have Hhu : (logHanded ls0).uents = s.logst.uents := Hf_uents
  have Hcbv : Bool.or (Bool.not (decide (ls0.uents = []))) (Option.map SnapLoan.snap L).isSome =
      decide (¬ (s.logst.uents = [] ∧ L = none)) := by
    rw [Hf_uents]; cases L <;> by_cases hu : s.logst.uents = [] <;> simp [hu]
  rw [Hcbv]
  have Hhp : (logHanded ls0).prev = s.logst.prev := Hf_prev
  have Hhs : (logHanded ls0).sents = s.logst.sents := Hf_sents
  wp_join iprop(rn_ptr ↦ rn ∗ rd_ptr ↦ rd ∗
      ownRaftLog s.log (logHanded ls0) ∗ rnv.raft'.[raft, go!"raftLog"] ↦ s.log ∗
      rnv.raft'.[raft, go!"Term"] ↦ s.term ∗
      snapOpt rd.Snapshot' (DFrac.own (1 : Qp).half) (L.map SnapLoan.snap) ∗
      ∃ (stl' : GoSlice) (acks : List Loc),
        rawNodeOwn rn { rnv with prevSoftSt' := psp, prevHardSt' := ph, stepsOnAdvance' := stl' } ∗
        stl' ↦* ((selfmsgs id ms2).map QMsg.loc ++ acks) ∗
        ownSliceCap Loc stl' (DFrac.own 1) ∗
        (snapOpt rd.Snapshot' (DFrac.own 1) (L.map SnapLoan.snap) -∗
          pendList γ id rs.bw acks (if s.logst.uents = [] ∧ L = none then []
            else [Pending.appendAck s.term s.logst.prev
              (if s.logst.uents ≠ [] then some (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents))
               else none) (L.map SnapLoan.snap)])))
    with [rn rd Hlog Hf_raftLog Hf_Term Hrn Hsteps Hsteps_cap Hsno]
    as ⟨rn, rd, Hlog, Hf_raftLog, Hf_Term, Hsno, %stl3, %acks1, Hrn, Hsteps, Hsteps_cap, Hpa⟩
  · -- `newStorageAppendRespMsg(r, rd)`
    have Hc : ¬ (s.logst.uents = [] ∧ L = none) := by
      first | exact Hif | simpa using Hif
    wp_apply (wp_newStorageAppendRespMsg rnv.raft' id s.term s.log (logHanded ls0) rd _
        (L.map SnapLoan.snap) Hsnne)
      $$ [$Hf_id $Hf_Term $Hf_raftLog $Hlog $Hsno] as %ml ⟨Hml, Hsno, Hf_Term, Hf_raftLog, Hlog⟩
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    iintro %stl1 ⟨Hsl1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hsteps $Hsteps_cap $Hsl1] as %stl' ⟨Hsteps, Hsteps_cap, -⟩
    isplitr
    · ipureintro; rfl
    iframe rn rd Hlog Hf_raftLog Hf_Term Hsno
    iexists stl', [ml]
    rw [ite_neg' Hc]
    iframe Hrn Hsteps Hsteps_cap
    iintro Hs1
    ihave Hml := Hml $$ Hs1
    iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗
        pendingRel γ id rs.bw st p))).2
    iexists _
    iframe Hml
    unfold pendingRel
    isplitr
    · ipureintro
      show _ = _
      rw [Hf_uents, Hf_prev, Hf_sents]
      by_cases hu : s.logst.uents = [] <;> simp [hu]
    · itrivial
  · -- nothing to acknowledge: no unstable entries, no snapshot
    have Hc : s.logst.uents = [] ∧ L = none := by
      first | exact Hif | exact Classical.not_not.1 Hif | simpa using Hif
    iframe rn rd Hlog Hf_raftLog Hf_Term Hsno
    iexists stl, []
    rw [ite_pos' Hc, List.append_nil]
    iframe Hrn Hsteps Hsteps_cap
    iintro -
    iapply pendList_nil
  -- `if needStorageApplyRespMsg(rd) { ... newStorageApplyRespMsg(r, rd.CommittedEntries) ... }`
  ihave %Hcel := entsPts_len _ _ _ $$ Hce
  wp_apply wp_needStorageApplyRespMsg
  wp_join iprop(rn_ptr ↦ rn ∗ rd_ptr ↦ rd ∗
      ∃ (stl' : GoSlice) (acks : List Loc),
        rawNodeOwn rn { rnv with prevSoftSt' := psp, prevHardSt' := ph, stepsOnAdvance' := stl' } ∗
        stl' ↦* ((selfmsgs id ms2).map QMsg.loc ++ acks1 ++ acks) ∗
        ownSliceCap Loc stl' (DFrac.own 1) ∗
        pendList γ id rs.bw acks (if ce = [] then [] else [Pending.applyAck ce]))
    with [rn rd Hrn Hsteps Hsteps_cap]
    as ⟨rn, rd, %stl4, %acks2, Hrn, Hsteps, Hsteps_cap, Hpc⟩
  · -- committed entries: `newStorageApplyRespMsg(r, rd.CommittedEntries)`
    have Hce0 : ce ≠ [] := by
      intro Hc; subst Hc; simp at Hcel; word
    wp_apply (wp_newStorageApplyRespMsg rnv.raft' id rd.CommittedEntries' ce) $$ [$Hf_id $Hce]
      as %ml Hml
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    iintro %stl1 ⟨Hsl1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hsteps $Hsteps_cap $Hsl1] as %stl' ⟨Hsteps, Hsteps_cap, -⟩
    isplitr
    · ipureintro; rfl
    iframe rn rd
    iexists stl', [ml]
    rw [ite_neg' Hce0]
    iframe Hrn Hsteps Hsteps_cap
    iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗
        pendingRel γ id rs.bw st p))).2
    iexists _
    iframe Hml
    unfold pendingRel
    isplitr
    · ipureintro; rfl
    · itrivial
  · have Hce0 : ce = [] := by
      apply List.eq_nil_of_length_eq_zero; word
    iframe rn rd
    iexists stl3, []
    rw [ite_pos' Hce0, List.append_nil]
    iframe Hrn Hsteps Hsteps_cap
    iapply pendList_nil
  wp_apply wp_raftLog_acceptUnstable _ ls0 (Hf_unp.trans Hunp) $$ [Hlog] as Hlog
  · iframe Hlog
  -- `if len(rd.CommittedEntries) > 0 { ... acceptApplying(ents[len(ents)-1].GetIndex(),
  -- entsSize(ents), applyUnstableEntries()) }`
  wp_join iprop(rn_ptr ↦ rn ∗ rd_ptr ↦ rd ∗
      rawNodeOwn rn { rnv with prevSoftSt' := psp, prevHardSt' := ph, stepsOnAdvance' := stl4 } ∗
      rnv.raft'.[raft, go!"raftLog"] ↦ s.log ∗
      ∃ sz, ownRaftLog s.log (logAcceptApplying (logAcceptUnstable ls0) ce sz))
    with [rn rd Hrn Hf_raftLog Hlog] as ⟨rn, rd, Hrn, Hf_raftLog, %sz, Hlog⟩
  · -- the last committed entry handed out (no snapshot: `ls0` is the log)
    have Hce0 : ce ≠ [] := by
      intro Hc; subst Hc; simp at Hcel; word
    have HL : L = none := by
      cases hl : L with
      | none => rfl
      | some l => exact absurd (Hce0' l hl) Hce0
    obtain ⟨e, He⟩ : ∃ e, ce.getLast? = some e := by
      cases h : ce.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 h) Hce0
      | some e => exact ⟨e, rfl⟩
    obtain ⟨ce0, Hce0'⟩ := List.getLast?_eq_some_iff.1 He
    have Hlen0' : ce.length = ce0.length + 1 := by rw [Hce0']; simp
    have Hlk : ce[(sint.Z (rd.CommittedEntries'.len - W64 1)).toNat]? = some e := by
      have Hi : (sint.Z (rd.CommittedEntries'.len - W64 1)).toNat = ce0.length := by word
      rw [Hi, Hce0']; simp
    icases entsRO_lookup rd.CommittedEntries' ce _ e Hlk $$ Hce with ⟨%els, %le, #Hels, #Hle, %Hl⟩
    rw [ite_pos' (show 0 ≤ sint.Z (rd.CommittedEntries'.len - W64 1) ∧
      sint.Z (rd.CommittedEntries'.len - W64 1) < sint.Z rd.CommittedEntries'.len by word)]
    wp_apply wp_load_slice_index rd.CommittedEntries' (sint.Z (rd.CommittedEntries'.len - W64 1))
      els DFrac.discard le (by word) $$ [Hels] with -
    · iframe Hels; ipureintro; exact Hl.1
    wp_apply (wp_Entry_GetIndex.1 le DFrac.discard e) $$ [$Hle] as -
    icases entsPts_entsPtsC _ _ _ $$ Hce with ⟨%cce, #Hcec, -⟩
    wp_apply wp_entsSize _ rd.CommittedEntries' cce DFrac.discard $$ [$Hcec] as %sz' -
    wp_method_call
    wp_call
    wp_auto
    rw [Hasync]
    have Hlast0 := Hceok e He
    have Hlast := Hlast0
    rw [← Hf_apg, ← Hf_cm] at Hlast
    icases ownRaftLog_committed _ _ $$ Hlog with ⟨%Hcb2, Hlog⟩
    icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hnw2, Hlog⟩
    have Hend : uint.Z e.Index' < uint.Z (logEnd ls0) := by
      have := (show LogNoWrap ls0 from Hnw2).logLast_Z
      unfold logEnd
      have := Hcb2.1.2.2
      simp only [logAcceptUnstable] at this Hnw2
      word
    wp_apply wp_raftLog_acceptApplying s.log (logAcceptUnstable ls0) e.Index' sz' true
      ⟨by show uint.Z ls0.applied ≤ _; omega, by show _ ≤ uint.Z ls0.committed; omega,
        by show uint.Z ls0.applying ≤ _; omega, Hend⟩
      (fun h => absurd (show ls0.snap = none by rw [Hf_snap]; exact (Hrdp.1 HL).2) h)
      $$ [Hlog] as Hlog
    · iframe Hlog
    isplitr
    · ipureintro; rfl
    iframe rn rd Hrn Hf_raftLog
    iexists sz'
    iExactEq Hlog
    unfold logAcceptApplying
    rw [He]
    rfl
  · have Hce0 : ce = [] := by
      apply List.eq_nil_of_length_eq_zero; word
    subst Hce0
    iframe rn rd Hrn Hf_raftLog
    iexists W64 0
    have Hla : logAcceptApplying (logAcceptUnstable ls0) [] (W64 0) =
        logAcceptUnstable ls0 := rfl
    rw [Hla]
    iexact Hlog
  -- the ghost state: `Step.drain` was taken by `ownRawNodeReady_handout` (2026-10-13); now
  -- `Step.takeReads` (2026-10-13): the `ReadState`s were handed out, with their facts, by
  -- `readyWithoutAccept`
  imod rdCred_zero_upd (GF := GF) γ with Hcr0
  imod ownRaftGhost_step_takeReads (E := ⊤) γ id _ $$ [] [Hcr0] Hghost with Hghost
  · iapply (BigSepL.bigSepL_nil (Φ := fun _ m => isMessage (GF := GF) γ m)).2
    iempintro
  · rw [show rdCount ([] : List Msg) = 0 from rfl]; iexact Hcr0
  -- (2026-11-11, slice 28n) `traceReady(rn.raft)` is stepped below, once the struct is closed (its
  -- gate lends it whole when traced); the self-addressed responses are queued after it, with their
  -- tokens (`Hself` is about `ms2`, which the closing leaves alone)
  have Hsub2 : ∀ q ∈ ms2, q ∈ ms1 ++ ms2 := fun q h => List.mem_append_right _ h
  -- (D22 S-d3a) the log after the `Ready`: what it keeps of `ls0` and `s.logst`
  have Haf := accept_fields ls0 ce sz
  have Hsip00 : s.logst.sip = false := by
    cases h : s.logst.sip
    · rfl
    · exact absurd (Hloan.1.none_noack Hloan.2).1 (Hgh_unst.1.2.1.2.2.1 (.inl h))
  have HlL : logLast ls0 = logLast s.logst := by
    rw [← Hls0]; unfold rdyLs; split <;> rfl
  have Hnu0 : nextUnstable ls0 = nextUnstable s.logst := by
    unfold nextUnstable logOffset; rw [Hf_uents, Hf_ip, Hf_prev, Hf_sents]
  -- (D22 S-d3a) the snapshot handed out recorded (`NGhost.slent`, `snp`): `SnpOk` of the log after
  have HsnpN : SnpOk { s.gh with outlb := 0, unst := false, slent := L.isSome, snp := loanTrip L }
      (logAcceptApplying (logAcceptUnstable ls0) ce sz) := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := Haf
    refine ⟨by rw [a5, Hf_lent], fun k hk => ?_, fun h => ?_, fun h => ?_, fun k hk hlt => ?_,
      fun _ k hk => ?sg⟩
    case sg =>
      -- (raft-final phase 2) the snapshot handed out is the lent one (`lendLog`'s `sg`): `SnpSg`
      cases hL : L with
      | none => rw [hL] at hk; cases hk
      | some l =>
        rw [hL] at hk; simp only [loanTrip, Option.map_some, Option.some.injEq] at hk; subst hk
        obtain ⟨-, Hs1, -⟩ := Hrdp.2 l hL
        have hp : ls0.prev = snapId l.snap :=
          (Hsfa.2.2.2 _ (show ls0.snap = _ by rw [Hf_snap]; exact Hs1)).1
        have hsg0 : ls0.sg = uint.nat ls0.prev.index' := by rw [← Hls0, hL]; rfl
        have hsgA : (logAcceptApplying (logAcceptUnstable ls0) ce sz).sg = ls0.sg := by
          unfold logAcceptApplying; split <;> rfl
        rw [hsgA, hsg0, hp]; exact Nat.le_refl _
    rotate_right
    · -- (D22 S-d4 item 3) a snapshot handed out lends the storage
      exfalso
      cases hl : L with
      | none => rw [hl] at hk; cases hk
      | some l =>
        have : (logAcceptApplying (logAcceptUnstable ls0) ce sz).lent = true := by
          rw [a5, Hf_lent, hl]; rfl
        rw [this] at hlt; cases hlt
    · cases hl : L with
      | none => rw [hl] at hk; cases hk
      | some l =>
        rw [hl] at hk; simp only [loanTrip, Option.map_some, Option.some.injEq] at hk; subst hk
        obtain ⟨-, Hs1, -, Hk1, -⟩ := Hrdp.2 l hl
        refine ⟨fun _ => ⟨?_, .inl ?_⟩, ?_, ?_⟩
        · rw [a8, Hf_sip, Hf_snap, Hs1]; simp
        · rw [a5, Hf_lent, hl]; rfl
        · rw [a6, Hf_ksn]; exact Hk1
        · rw [a4, Hf_cm]
          have hp : ls0.prev = snapId l.snap :=
            (Hsfa.2.2.2 _ (show ls0.snap = _ by rw [Hf_snap]; exact Hs1)).1
          rw [Hf_prev] at hp
          have := Hwf2.1.1
          rw [hp] at this
          exact this
    · rcases h with h | h
      · rw [a8, Hf_sip, Hsip00, Bool.false_or, Hf_snap] at h
        cases hl : L with
        | none =>
          have := (Hrdp.1 hl).2
          rw [this] at h; simp at h
        | some l => simp [loanTrip]
      · rw [a7] at h; cases h
    · -- (D22 S-d3b) in progress only the snapshot handed out; nothing absorbed
      rcases h with h | h
      · rw [a8, Hf_sip, Hsip00, Bool.false_or, Hf_snap] at h
        cases hl : L with
        | none =>
          have := (Hrdp.1 hl).2
          rw [this] at h; simp at h
        | some l =>
          refine ⟨snapTrip l.snap l.snap.Metadata'.ConfState'.lists, by simp [loanTrip], ?_⟩
          rw [a2, Hf_snap]
          exact (Hrdp.2 l hl).2.1
      · rw [a7] at h; cases h
  -- the raft struct, closed with empty queues
  ihave Hphys := Hclose $$ %slice.nil %slice.nil %([] : List QMsg)
    %([] : List QMsg) %([] : List Msg)
    %(logAcceptApplying (logAcceptUnstable ls0) ce sz)
    %({ s.gh with outlb := 0, unst := false, slent := L.isSome, snp := loanTrip L } : NGhost)
    %rs' %({ s.rd with states := [] } : RdState)
    Hf_Term Hf_Vote Hf_readStates HreadStates' HreadStates_cap' %(⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _)
    Hf_raftLog Hf_state Hf_lead Hf_msgs [] [] Hf_msgsAA [] []
    [] [] [] [] [] [] [] [] [] [] %rfl %(by show LqOk s.gh.lq _ _; rw [Hglq]; exact LqOk.nil _ _) Hlog
  · rw [List.map_nil]; iapply ownSlice_nil
  · iapply ownSliceCap_nil
  · rw [List.map_nil]; iapply ownSlice_nil
  · iapply ownSliceCap_nil
  · iapply outboxRel_nil
  · ipureintro; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · ipureintro; intro _ h; cases h
  · ipureintro; exact Nat.zero_le _
  · ipureintro
    have hsn1 : (logAcceptApplying (logAcceptUnstable ls0) ce sz).sn = ls0.sn := by
      unfold logAcceptApplying logAcceptUnstable; split <;> rfl
    have hsn2 : ls0.sn = s.logst.sn := by
      rw [← Hls0]; unfold rdyLs lendLog; split <;> rfl
    exact ⟨(fun h => by cases h), HsnpN, hsn1.trans (hsn2.trans Hgh_unst.1.2.2)⟩
  · ipureintro
    obtain ⟨a1, a2, a3, a4, -⟩ := Haf
    exact ⟨rfl, fun _ => ⟨by rw [a1, Hf_prev], by rw [a2, Hf_snap], by rw [a3, Hf_st],
      by rw [a4, Hf_cm]; exact Int.le_refl _⟩, fun _ h => by cases h⟩
  · ipureintro; intro _; rw [logLast_acceptApplying, logLast_acceptUnstable, HlL]; exact Int.le_refl _
  · -- (2026-11-30, T2 stage 2: F2) the log's terms and the commit index unchanged, `NGhost.ak` too
    ipureintro; intro _ _
    refine ⟨TermsKept.of_eq (by rw [Haf.1, Hf_prev]) ?_ (.inl (by rw [Haf.2.1, Hf_snap])) (by rw [Haf.2.2.1, Hf_st]), rfl, rfl⟩
    rw [Haf.2.2.2.2.2.2.2.2.2.2.2.2.2, Haf.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact congr (congrArg (· ++ ·) Hf_sents) Hf_uents
  · ipureintro
    exact Hxf.drain
  · rw [List.append_nil]; iapply qSrcs_nil
  -- the node after `Ready`
  have Hlogst : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst = logAcceptApplying (logAcceptUnstable ls0) ce sz := by
    rw [← Hls0]; rfl
  obtain ⟨Haf1, Haf2, Haf3, Haf4, Haf5, Haf6, Haf7, Haf8, Haf9, Haf10, Haf11, Haf12, Haf13, Haf14⟩ :=
    Haf
  -- (D22 S-d3b) all of the log in progress after the `Ready`
  have Hip_last : plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents) <
      uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress := by
    rw [Hlogst]
    have Hip : (logAcceptApplying (logAcceptUnstable ls0) ce sz).inprogress = logEnd ls0 := by
      unfold logAcceptApplying logAcceptUnstable; split <;> rfl
    rw [Hip]
    have Hw := Hwf3
    unfold logEnd logLast plogLastIndexZ
    rw [Hf_prev, Hf_sents, Hf_uents] at *
    simp only [List.length_append]
    word
  have Hce_ok : ∀ e, ce.getLast? = some e →
      uint.Z e.Index' ≤ uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.committed ∧
      uint.Z e.Index' ≤ uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.applying ∧
      (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.applying = e.Index' ∧
      uint.Z e.Index' = uint.Z s.logst.applying + (ce.length : Int) := by
    intro e He
    have Hlast := Hceok e He
    have Ha := logAcceptApplying_applying (logAcceptUnstable ls0) ce sz e He
    rw [Hlogst, Haf4, Ha, Hf_cm]
    exact ⟨Hlast.2.1, Int.le_refl _, rfl, Hlast.2.2⟩
  have Hap0 : ce = [] → (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.applying = s.logst.applying := by
    intro h; subst h; rw [Hlogst]; show ls0.applying = _; exact Hf_apg
  have Hdlen' : (rs.delivered ++ ce).length =
      (uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.applying).toNat := by
    cases He : ce.getLast? with
    | none =>
      have He' := List.getLast?_eq_none_iff.1 He
      rw [Hap0 He', He', List.append_nil, Hdlen]
    | some e =>
      obtain ⟨-, -, Ha, Hi⟩ := Hce_ok e He
      rw [Ha, List.length_append, Hdlen]
      word
  have Hstok' : StepsOk (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
      (readySteps s L ((selfmsgs id ms2).map (fun q => selfPending q.st.msg)) ce) := by
    unfold readySteps
    rw [List.append_assoc]
    refine stepsOk_selfs _ _ _ (fun p Hp => ?_) ?_
    · -- each self-addressed response's term, as `ownRaftPhys` bounds it (`AAMsgOk`)
      obtain ⟨m, Hm, rfl⟩ := List.mem_map.1 Hp
      have Hm' := List.mem_filter.1 Hm
      obtain ⟨-, -, Hself⟩ := HmsgsAA_ok.1 m Hm'.1
      have Hb := (Hself (of_decide_eq_true Hm'.2)).2.2.2.2
      refine ⟨⟨_, _, rfl⟩, ?_⟩
      simp only [PendingOk, selfPending, decide_eq_true_eq]
      refine ⟨Hb, fun _ => ?_⟩
      -- (2026-10-17) a pre-vote response within the ceiling (`OutTermOk`, `RNPv`)
      show _ ≤ uint.Z s.gh.tc
      have := Hpvoff.2.2.1
      rcases Hout_term m (List.mem_append_right _ Hm'.1) with h | ⟨h, -⟩ <;> omega
    apply ready_stepsOk _ _ _ _ _ ce _ (Int.le_refl _)
    · -- the acknowledgement is of the last entry of the log, which the storage holds
      -- once the entries handed out are appended (`logAcceptUnstable`); (D22 S-d3b) after the
      -- `Ready`'s boundary, at a term past `0` (`Hterm1`)
      intro _ x hx
      rw [Hlogst, Haf11, Hf_sents, Hf_uents]
      by_cases hu : s.logst.uents = []
      · simp [hu] at hx
      · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hx
        exact ⟨hx, Hterm1 hu⟩
    · intro e He
      obtain ⟨H1, H2, -, -⟩ := Hce_ok e He
      exact ⟨H1, H2⟩
  ihave Hphys : ownRaftPhysCV cf cf.voters rnv.raft' id (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) $$ [Hphys]
  · unfold readyNstate
    rw [Hls0]
    iexact Hphys
  -- (2026-11-11, slice 28n) `traceReady(rn.raft)`: the node's `Ready` line, in either mode
  -- (`rnTrace_fireReady`): the capability from the cut state `s` to the accepted one, and a token per
  -- queued message; the struct lent to the gate when traced (`trOwn_split`)
  have HpN : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.prev =
      s.logst.prev := by rw [Hlogst, Haf1, Hf_prev]
  have HstN : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.storage =
      s.logst.storage := by rw [Hlogst, Haf3, Hf_st]
  have HcmN : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.committed =
      s.logst.committed := by rw [Hlogst, Haf4, Hf_cm]
  have HpsN := toPState_ready s L ce sz (dk := max s.logst.dtk (dlvAfter rs.delivered ce L).length)
  have HnbN : s.gh.tr ≠ none →
      uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).term < traceNumBound ∧
      uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.committed < traceNumBound ∧
      uint.nat (plastIndex (toPState (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)))) < traceNumBound := by
    intro htr
    have hγ : γ.reTrace ≠ none := Hgtr ▸ htr
    obtain ⟨hl, hc⟩ := Hnb hγ
    have hl' : plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents) < traceNumBound := hl
    have hc' : uint.Z s.logst.committed < traceNumBound := hc
    have htc := (Hbnd hγ).1
    have h1 : rs.tc = s.gh.tc := Hpvoff.2.1
    have h2 : uint.Z s.term ≤ uint.Z s.gh.tc := Hpvoff.2.2.1
    have h0 : (0 : Int) ≤ plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents) := by
      unfold plogLastIndexZ; have := uint_Z_nonneg s.logst.prev.index'; omega
    have hB : traceNumBound = 2 ^ 61 := rfl
    rw [h1] at htc
    refine ⟨?_, ?_, ?_⟩
    · show uint.nat s.term < traceNumBound
      rw [hB] at htc ⊢; word
    · rw [HcmN, hB]; rw [hB] at hc'; word
    · rw [HpsN]
      show uint.nat (W64 (plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents))) < traceNumBound
      rw [hB] at hl' ⊢; word
  icases Hf_traceLogger with ⟨%tl, #Htl, %Htlok⟩
  have Hrapp0 : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.applied = s.logst.applied := by
    rw [Hlogst, Haf10, Hf_ap]
  ihave Hfire := rnTrace_fireReady γ rnv.raft' id cf (dl' := rs.delivered ++ ce) s
    (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
    { (toPState s).rd with states := [] } ms1 ms2 tl Hgtr rfl rfl HpN HstN HpsN rfl HcmN Houtbox HnbN
    (by first | rfl | simp [readyNstate]) (by first | rfl | simp [readyNstate])
    (by first | rfl | simp [readyNstate]) (by first | rfl | simp [readyNstate]) Hrapp0 Hxf.typed
    (fun q hq hty => by
      rcases List.mem_append.1 hq with h | h
      · exact absurd hty (HmsgsAA_ok.2 q h).2
      · exact (HmsgsAA_ok.1 q h).2.1)
    $$ Htl %Htlok Hrntr
  icases trOwn_split s.gh.tr
    (ownRaftPhysCV cf cf.voters rnv.raft' id (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)))
    $$ Hphys with ⟨Hown, Hback⟩
  wp_apply wp_traceReady cf rnv.raft' id (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) tl
    iprop(rnTrace γ rnv.raft' id cf (rs.delivered ++ ce) (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) ∗
      [∗list] q ∈ ms1 ++ ms2, readyTok γ q.st)
    $$ [Hown Hfire] as ⟨Hown, Hrntr, Htoks⟩
  · iframe Htl Hfire
    iExactEq Hown; rfl
  ihave Hphys := Hback $$ [Hown]
  · iexact Hown
  -- the tokens: the self-addressed responses' (`selfTok`, at no entries and no context), and the
  -- handed-out messages'
  icases readyToks_selfSplit γ id ms ms1 ms2 Hmslen
    (fun q hq hto => ⟨((HmsgsAA_ok.1 q hq).2.2 hto).2.1, ((HmsgsAA_ok.1 q hq).2.2 hto).2.2.1⟩)
    $$ Htoks with ⟨Hstk, Htoks⟩
  -- the self-addressed responses, as the queue's first pending steps
  ihave Hps := self_pending γ id s.term { s with outbox := [] } s.outbox ms1 ms2 Houtbox ms2 Hsub2
    HmsgsAA_ok.1 Hnsout (Hxf.of_fields rfl rfl rfl) Houttr rs.bw
    $$ Hout Hqc Hxw Hself Hstk
  have Hrapp : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.applied = s.logst.applied := by
    rw [Hlogst, Haf10, Hf_ap]
  ihave Hrest := ghostRest_keep γ _ cf id (s := { s with outbox := [] })
    (s' := readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) (by rw [toPState_ready]; rfl) (by rw [toPState_ready]; rfl)
    (by rw [toPState_ready]; rfl) (by rw [toPState_ready]; rfl) (by rw [toPState_ready]; rfl)
    Hrapp (by rw [Hlogst, Haf2, Hf_snap]) rfl $$ Hrest
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id
      (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) $$ [Hghost Hrest]
  · iunfold ownStepGhost
    iframe Hrest
    rw [show toPState (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) = { toPState { s with outbox := [] } with
        rd := { (toPState { s with outbox := [] }).rd with states := [] } } by
      rw [toPState_ready]; rfl]
    iexact Hghost
  ihave #Hstrecs0 := storedRecs_eq γ _ s.logst.prev _
    (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.stored (by rfl)
    (by rw [Hlogst, Haf11, Hf_sents, Hf_uents]; rfl) $$ Hlr
  -- the queue: the self-addressed responses, then the acknowledgements; (D22 S-d3a) with a
  -- snapshot, its acknowledgement whole once the application gives its half back (`lentPend`)
  -- (#33 S4) at the queued messages' states (`pendAt`): with no loan, the self-addressed responses
  -- at their own (`self_pending`), the acknowledgements carrying no protocol message
  ihave Hpend : pendAt γ id rs.bw L ((selfmsgs id ms2).map QMsg.loc ++ acks1 ++ acks2)
      (readySteps s L ((selfmsgs id ms2).map (fun q => selfPending q.st.msg)) ce)
      ((selfmsgs id ms2).filterMap (fun q => absMsgOf q.st))
    $$ [Hps Hpa Hpc Hsno]
  · unfold readySteps
    cases hl : L with
    | none =>
      simp only [snapOpt, Option.map_none, _root_.and_true]
      icases Hsno with %Hn
      ihave Hpa := Hpa $$ %Hn
      ihave Hacks := (BigSepL2.bigSepL2_app_wand (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l
          DFrac.discard st ∗ pendingRel γ id rs.bw st p))) $$ Hpa Hpc
      rw [List.append_assoc, List.append_assoc]
      iapply pendAt_ready γ id rs.bw (selfmsgs id ms2) (acks1 ++ acks2) _ ?_ $$ Hps Hacks
      intro p hp pv t he
      subst he
      simp only [List.mem_append] at hp
      rcases hp with hp | hp <;> (split at hp <;> simp at hp)
    | some l =>
      simp only [pendAt, lentPend, snapOpt, Option.map_some]
      ihave Hps := pendList_of_named γ id rs.bw _ _ _ (by simp) $$ Hps
      have Hpt := (Hrdp.2 l hl).1
      rw [← Hpt]
      iframe Hsno
      iintro Hs1
      ihave Hpa := Hpa $$ Hs1
      iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗
          pendingRel γ id rs.bw st p))) $$ [Hps Hpa] [Hpc]
      · iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ l p => iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗
          pendingRel γ id rs.bw st p))) $$ Hps Hpa
      · iexact Hpc
  -- (D19i part 1) the floor and `applied` unmoved; `applying` moved to the last committed entry
  -- handed out, whose acknowledgement is queued
  -- (2026-11-01, durability stage I fix G2) the `Ready`'s soft state, which the node records
  icases Hss0 with ⟨%ss, #Hss, %HroleN'⟩
  obtain ⟨HroleN, Hssn⟩ := HroleN'
  let rsN : RNState :=
    { rs with delivered := rs.delivered ++ ce, unpersisted := nextUnstable s.logst,
              steps := readySteps s L ((selfmsgs id ms2).map (fun q => selfPending q.st.msg)) ce,
              outlb := 0, unst := false, phs := phsNext rs.phs hrd, psnap := false, slent := L,
              dur := readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst),
              role := roleAfter rs.role ss }
  have HrnflN : RNFl rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) := by
    have Hfl0 : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.fl = s.logst.fl := by
      rw [Hlogst, Haf9, Hf_fl]
    refine ⟨fun hw => by rw [Hfl0, Hrapp]; exact Hrnfl.1 hw, fun hlt => ?_⟩
    cases hce : ce.getLast? with
    | none =>
      exfalso
      have hap := Hap0 (List.getLast?_eq_none_iff.1 hce)
      rw [hap, Hrapp] at hlt
      exact absurd Hrnfl.2 (Int.not_le.2 hlt)
    | some e =>
      obtain ⟨-, -, hap, -⟩ := Hce_ok e hce
      have Hne : ce ≠ [] := by intro h; subst h; simp at hce
      refine ⟨ce, e, ?_, hce, by rw [hap]; exact Int.le_refl _⟩
      show Pending.applyAck ce ∈ readySteps s L _ ce
      simp only [readySteps, if_neg Hne, List.mem_append, List.mem_singleton, _root_.or_true]
  -- (D22 S-d3a) the loan, as the node keeps it (`LoanOk`)
  have HloanN : LoanOk rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) := by
    refine ⟨rfl, fun hl => ⟨?_, ?_⟩, fun l hl => ?_, ?_⟩
    rotate_right
    · -- (2026-11-02, stage II (u)) the configuration index below the lent snapshot (`CapOk`)
      have H4 := Hloan.1.2.2.2
      refine ⟨?_, fun l hl => ?_, fun hl p hp => ?_⟩
      · show (rs.capplied : Int) ≤ uint.Z
          (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.committed
        rw [Hlogst, Haf4, Hf_cm]; exact H4.1
      · have hl' : L = some l := hl
        subst hl'
        obtain ⟨Hs1, -, -, -, -, -, -, Hdl1, -⟩ := (Hrdp.2 l rfl).2
        have h3 := (H4.2.2 Hloan.2 _ Hs1).1
        simp only [snapId] at h3
        show rs.capplied ≤ l.dlv.length
        rw [Hdl1]; omega
      · have hl' : L = none := hl
        change (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.snap
          = some p at hp
        rw [Hlogst, Haf2, Hf_snap, (Hrdp.1 hl').2] at hp
        cases hp
    · have hl' : L = none := hl
      show loanTrip L = none
      rw [hl']; rfl
    · intro t b e sv hm
      have hl' : L = none := hl
      subst hl'
      simp only [rsN, readySteps, Option.map_none, List.mem_append, List.mem_map] at hm
      rcases hm with (⟨q, -, hq⟩ | hm) | hm
      · simp [selfPending] at hq
      · split at hm <;> simp at hm
      · split at hm <;> simp at hm
    · have hl' : L = some l := hl
      subst hl'
      obtain ⟨Hs1, -, -, -, Hfl1, Hce1, Hdp1, Hdl1, Hap1, Hnx1, -⟩ := (Hrdp.2 l rfl).2
      subst Hce1
      have Hpl : s.logst.prev = snapId l.snap := by
        have hp : ls0.prev = snapId l.snap :=
          (Hsfa.2.2.2 _ (show ls0.snap = _ by rw [Hf_snap]; exact Hs1)).1
        rw [Hf_prev] at hp; exact hp
      refine ⟨rfl, .inl ?_, ?_, ?_, ?_, ?_, ?_, Hdl1, ?_⟩
      · rw [Hlogst, Haf2, Hf_snap, Hs1]
      · -- the snapshot, the log's boundary, at most the commit index
        rw [Hlogst, Haf4, Hf_cm]
        have := Hwf2.1.1
        rw [Hpl] at this
        exact this
      · rw [Hlogst, Haf9, Hf_fl, Hfl1]
      · rw [Hlogst, Haf11, Haf12, Hnu0, Hnx1, Hf_sents, Hf_uents]
      · rw [Hap0 rfl]; exact Hap1
      · show rs.delivered ++ [] <+: l.dlv; rw [List.append_nil]; exact Hdp1
      · refine ⟨(selfmsgs id ms2).map (fun q => selfPending q.st.msg), s.term,
          if s.logst.uents ≠ [] then some (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents))
          else none, ?_, ?_⟩
        · show readySteps s (some l) _ [] = _
          simp [readySteps, Hpl]
        · intro p hp
          obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
          exact ⟨_, _, rfl⟩
  -- (D22 S-d3b) the acknowledgement's facts (`ackInv`): the records of what the storage will hold,
  -- after the log's boundary; no restore since, nothing cut (all of it in progress)
  ihave #Hstrecs' : ackInv γ rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) $$ []
  · unfold ackInv
    iintro %t %b %e %sn %hm
    have Hm2 : t = s.term ∧ b = s.logst.prev ∧ sn = L.map SnapLoan.snap := by
      simp only [rsN, readySteps, List.mem_append, List.mem_map] at hm
      rcases hm with (⟨q, -, hq⟩ | hm) | hm
      · simp [selfPending] at hq
      · split at hm
        · simp at hm
        · simp only [List.mem_singleton, Pending.appendAck.injEq] at hm
          exact ⟨hm.1, hm.2.1, hm.2.2.2⟩
      · split at hm <;> simp at hm
    obtain ⟨rfl, rfl, rfl⟩ := Hm2
    iframe Hstrecs0
    unfold ackArm
    ileft
    isplitr
    · ipureintro
      refine ⟨by rw [Hlogst, Haf1, Hf_prev], ?_⟩
      rw [Hlogst, Haf2, Hf_snap]
      cases hl : L with
      | none => exact (Hrdp.1 hl).2
      | some l => exact (Hrdp.2 l hl).2.1
    iintro %_
    unfold ackLostW
    ileft
    ipureintro
    rw [show (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.stored = s.logst.sents ++ s.logst.uents by
      rw [Hlogst, Haf11, Hf_sents, Hf_uents]]
    exact Hip_last
  -- (durability stage II, G2; (i)) the durable state's tie after the `Ready`
  ihave #HdurS : durTieS γ rs s $$ []
  · iapply durTie_tie γ rs s $$ Hdur
  ihave #HdurNS : durTieS γ rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
    $$ []
  · -- (durability stage II, G2; (i)) the `Ready` keeps the durable state's tie: the batch handed out
    -- (`readyDurable`) is what the storage holds once it is appended, the whole log (`durFull_cut`)
    have Hp' : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.prev = s.logst.prev := by
      rw [Hlogst, Haf1, Hf_prev]
    have Hst' : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.stored =
        s.logst.sents ++ s.logst.uents := by
      rw [Hlogst, Haf11, Hf_sents, Hf_uents]
    unfold durTieS
    rw [Hp', Hst']
    iintro !> %_ %fp %Hfp #Hrec
    rw [← List.append_assoc]
    cases hl : L with
    | none =>
      have Hsn : s.logst.snap = none := (Hrdp.1 hl).2
      ihave %H := HdurS $$ %(.inl Hsn) %fp %Hfp Hrec
      ipureintro
      obtain ⟨H1, H2⟩ := H
      show DurFull (readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst)) _ ∧
        uint.Z (readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst)).base.index' ≤ _
      rw [hl]
      unfold readyDurable
      simp only [Option.map_none]
      exact ⟨durFull_cut _ _ _ _ _ _ Hpst Hsn Hfp H1 H2, H2⟩
    | some l =>
      obtain ⟨-, Hrd⟩ := Hrdp.2 l hl
      obtain ⟨Hsn, -, -, -, -, -, -, -, -, Hnul, -⟩ := Hrd
      have Hh := Hsfa.2.2.2 (snapId l.snap) (by
        show ls0.snap = _; rw [Hf_snap]; exact Hsn)
      rw [Hhp, Hhs] at Hh
      obtain ⟨Hprev, Hsents, -⟩ := Hh
      ipureintro
      show DurFull (readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst)) _ ∧
        uint.Z (readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst)).base.index' ≤ _
      rw [hl]
      unfold readyDurable
      simp only [Option.map_some]
      refine ⟨?_, by rw [Hprev]; exact Int.le_refl _⟩
      rw [Hnul, Hsents, List.nil_append, List.append_nil]
      rw [Hprev] at Hfp
      have Hidx' := Hidx
      rw [Hprev, Hsents, List.nil_append] at Hidx'
      exact DurFull_next_snap _ _ _ _ _ _ _ Hfp Hidx'
  -- (2026-12-01, #66 T3b) and the drop witness, vacuous: the batch is all of the log, its snapshot lent
  ihave #HdurN : durTie γ id rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
    $$ []
  · have Hp' : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.prev = s.logst.prev := by
      rw [Hlogst, Haf1, Hf_prev]
    have Hst' : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.stored =
        s.logst.sents ++ s.logst.uents := by
      rw [Hlogst, Haf11, Hf_sents, Hf_uents]
    have Hsn' : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.snap =
        L.map (fun l => snapId l.snap) := by
      rw [Hlogst, Haf2, Hf_snap]
      cases hl : L with
      | none => exact (Hrdp.1 hl).2
      | some l => exact (Hrdp.2 l hl).2.1
    iapply durTie_intro γ rsN _ fpR (by rw [Hp']; exact HfpR)
      (fun x hx => by
        rw [Hsn'] at hx
        cases hl : L with
        | none => rw [hl] at hx; cases hx
        | some l => rw [hl] at hx; exact ⟨l, hl, (Option.some.inj hx).symm⟩)
      (fun _ => by
        rw [Hp', Hst']
        have := Hip_last
        unfold plogLastIndexZ at this
        simp only [List.length_append] at this ⊢
        push_cast at this ⊢
        omega) $$ HdurNS
    iexact HfrR
  -- (#33 S4) the scope after: no snapshot handed out in it (none pending), what it reads kept
  have HLn : s.logst.snap = none → L = none := fun H => by
    cases hl : L with
    | none => rfl
    | some l =>
      exfalso
      have h1 := (Hrdp.2 l hl).2.1
      rw [H] at h1; cases h1
  -- (antithesis parity B1, step C4) at each mode the scope names: the snapshot conjunct as above, the
  -- rest read off fields the hand-out keeps
  have HscN : ∀ md, sc = some md → RnScope md id rs s → RnScope md id rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) :=
    fun md h H => ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, fun hs =>
      ⟨HLn (H.2.2.2.2.1 hs).2.2.1, by rw [HpN]; exact (H.2.2.2.2.1 hs).2.1,
        by rw [Hlogst, Haf2, Hf_snap]; exact (H.2.2.2.2.1 hs).2.2.1, fun m hm => by simp [readyNstate] at hm⟩,
      H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2⟩
  ihave Hsc := rnScopeAt_keepOpt sc rs rsN s
    (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) HscN HstN
    (hx := fun _ _ _ H => H) $$ Hsc
  ihave %Hdurf := durTie_scopeOpt γ sc rsN
    (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
    (fun md h => ⟨((HscN md h (Hscope md h).1).2.2.2.2.1 (hsc0 md h).1).2.1,
      ((HscN md h (Hscope md h).1).2.2.2.2.1 (hsc0 md h).1).2.2.1⟩) $$ HdurN
  -- the in-progress boundary after: the log's end
  have HipEq : uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress =
      uint.Z s.logst.prev.index' + (s.logst.sents.length : Int) + (s.logst.uents.length : Int) + 1 := by
    rw [Hlogst]
    have Hip : (logAcceptApplying (logAcceptUnstable ls0) ce sz).inprogress = logEnd ls0 := by
      unfold logAcceptApplying logAcceptUnstable; split <;> rfl
    rw [Hip]
    have Hw := Hwf3
    unfold logEnd logLast
    rw [Hf_prev, Hf_sents, Hf_uents] at *
    word
  have Hip1 : 1 ≤ uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress := by
    have hn : (uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress : Int) =
        uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress := rfl
    have := uint_Z_nonneg s.logst.prev.index'
    omega
  have Hfacts : ∀ md, sc = some md →
      (selfmsgs id ms2).filterMap (fun q => absMsgOf q.st) ≡ₚ
        s.outbox.filter (fun m => decide (m.dst = id)) ∧
      phsNext rs.phs hrd = HardStateM.mk s.term s.vote s.logst.committed ∧
      (readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst)).ents = (toPState s).log ∧
      (∀ e0 ∈ (nextUnstable s.logst).head?,
        (toPState s).log.drop (uint.nat e0.Index' - 1) = nextUnstable s.logst ∧
        uint.nat e0.Index' = uint.nat s.logst.inprogress) ∧
      uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress - 1 =
        (toPState s).log.length ∧
      L = none := by
    intro md hsc
    have Hsc0 := (Hscope md hsc).1.2.2.2.2.1 (hsc0 md hsc).1
    have Hp0 : uint.Z s.logst.prev.index' = 0 := by rw [Hsc0.2.1]; rfl
    refine ⟨(readyMsgs_perm id s.outbox ms1 ms2 Houtbox (fun q h => (HmsgsAA_ok.2 q h).1)).2, Hhseq,
      ?_, ?_, ?_, HLn Hsc0.2.2.1⟩
    · obtain ⟨⟨Hd1, -⟩, Hb⟩ := Hdurf md hsc
      have Hb' : uint.Z s.logst.prev.index' =
          uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.prev.index' := by
        rw [HpN]
      have Hb0 : uint.nat rsN.dur.base.index' = 0 := by
        have := uint_Z_nonneg rsN.dur.base.index'
        have hn : (uint.nat rsN.dur.base.index' : Int) = uint.Z rsN.dur.base.index' := rfl
        omega
      have Hst' : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.stored =
          s.logst.sents ++ s.logst.uents := by
        rw [Hlogst, Haf11, Hf_sents, Hf_uents]
      have Hd1' : (readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst)).ents =
          (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.stored.drop
            (uint.nat rsN.dur.base.index') := Hd1
      rw [Hd1', Hb0, List.drop_zero, Hst']; rfl
    · have Hbw : logOffset s.logst ≤ uint.Z s.logst.inprogress := by
        have := Hwf1.1.1
        unfold logOffset
        rw [Hf_prev, Hf_sents, Hf_ip] at this; exact this
      exact nextUnstable_head s.logst Hidx Hbw Hp0
    · have hn : (uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress : Int) =
          uint.Z (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress := rfl
      show _ = (s.logst.sents ++ s.logst.uents).length
      simp only [List.length_append]
      omega
  iapply HΦ $$ %(readySteps s L ((selfmsgs id ms2).map (fun q => selfPending q.st.msg)) ce) %ss
    %((selfmsgs id ms2).filterMap (fun q => absMsgOf q.st))
    %(uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress - 1)
  simp only [named]
  iframe Hss
  isplitr
  · ipureintro; exact Hssn
  ihave #Hhist' : restoredSnapHistory γ id (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.ksn $$ []
  · rw [Hlogst, Haf6, Hf_ksn]; iexact Hhist
  ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s)
    (s' := readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
    (Int.le_refl _) (by rw [Hlogst, Haf6, Hf_ksn]) (by rw [HcmN]; exact Int.le_refl _) (fun _ h _ => False.elim (List.not_mem_nil h)) $$ Hledger
  ihave #Hsloc' := snapLocOk_keep γ id (o' := (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.snap)
    (.inl (by rw [Hlogst, Haf2, Hf_snap])) $$ Hsloc
  -- (U8 v2) the certified height after the `Ready`: the committed log handed out
  have HsdtN : SdtTie rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) := by
    have hdk : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.dtk =
        max s.logst.dtk (dlvAfter rs.delivered ce L).length := by
      rw [Hlogst, ← Hls0]; unfold logAcceptApplying logAcceptUnstable rdyLs lendLog
      repeat' split
      all_goals rfl
    have hsl : sdtLen rsN = (dlvAfter rs.delivered ce L).length := by
      unfold sdtLen
      show (match L with | some l => l.dlv.length | none => (rs.delivered ++ ce).length) = _
      cases L <;> rfl
    -- (2026-11-02, stage II (p)) the certified height raised to the committed log handed out, if
    -- below; above it, the attach record's terms that were above before
    have hold : sdtLen rs = rs.delivered.length := by unfold sdtLen; rw [Hloan.2]
    have hle : rs.delivered.length ≤ (dlvAfter rs.delivered ce L).length := by
      cases hL : L with
      | none => simp only [dlvAfter, List.length_append]; omega
      | some l =>
        have := (Hrdp.2 l hL).2.2.2.2.2.2.2.1.length_le
        simp only [dlvAfter]; omega
    obtain ⟨H1, H2⟩ := Hsdt
    rw [hold] at H1 H2
    refine ⟨by rw [hdk, hsl]; omega, fun i hi1 hi2 => ?_⟩
    rw [hsl] at hi1
    rw [hdk] at hi2
    exact H2 i (by omega) (by omega)
  -- (2026-11-01, durability stage II (m)) `prevHardSt`'s record the node's hard state, below the
  -- unstable entries (all in progress) and a pending snapshot not lent out (none, or this one)
  have HphsN : PhsOk rsN (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) := by
    have Hcm' : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.committed =
        s.logst.committed := by rw [Hlogst, Haf4, Hf_cm]
    have Hhs' : hsOf (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) = hsOf s := by
      unfold hsOf; rw [Hcm']; rfl
    have Hpn : rsN.phs = hsOf s := Hhseq
    refine ⟨by rw [Hhs', Hpn]; exact HsLe.refl _, by rw [Hhs']; exact Hphs.2.1, fun _ => ?_,
      fun sid hs hn => ?_, ?_⟩
    · rw [Hpn]
      show uint.Z s.logst.committed < _
      have h1 := Hwf2.1.2.2
      have h2 := Hip_last
      simp only [plogLastIndexZ, List.length_append] at h2
      push_cast at h2
      omega
    · exfalso
      have hs' : s.logst.snap = some sid := by
        have : (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.snap = s.logst.snap := by
          rw [Hlogst, Haf2, Hf_snap]
        rw [← this]; exact hs
      cases hl : L with
      | none => rw [(Hrdp.1 hl).2] at hs'; cases hs'
      | some l =>
        rw [(Hrdp.2 l hl).2.1] at hs'
        obtain rfl := Option.some.inj hs'
        exact hn l hl rfl
    · -- (2026-11-30, S0) the durable state the next batch is cut from: this one's hard state
      show DurTVLe (readyDurable rs.dur (phsNext rs.phs hrd) L (nextUnstable s.logst))
        (hsOf (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))).Term'
        (hsOf (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))).Vote'
      rw [Hhs', ← Hpn]; exact DurTVLe.readyDurable _ _ _ _
  iframe Htoks
  isplitl
  rotate_left
  · ipureintro; exact Hfacts
  -- (session bp6) a boot-pending node stays one (the hand-out keeps the role and the commit index)
  icases ownRawNode_bootPendR γ rsN gc fp _ cf _ id
      (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
      (fun hd hb => BootPendR.local_step ((Hcftie hd).2.2 hb) rfl rfl
        (by rw [Hlogst, Haf4, Hf_cm]; all_goals exact Int.le_refl _)) $$ Hphys Hghost
    with ⟨%Hbpd, Hphys, Hghost⟩
  iexists fp, gc
  isplitl
  rotate_left
  · ipureintro
    exact fun md h => RNTie.gc_eq Hcftie (Hscope md h).2.1.2.2.2.2 (Hscope md h).2.1.2.2.2.1
  iapply ownRawNodeAt_intro γ rn id rsN
    { toRState rs fp s gc with
        p := { toPState s with outbox := [], rd := { (toPState s).rd with states := [] } } }
    ((selfmsgs id ms2).filterMap (fun q => absMsgOf q.st))
    (uint.nat (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)).logst.inprogress - 1)
    sc
    (readyNstate s L ce sz (max s.logst.dtk (dlvAfter rs.delivered ce L).length)) cf fp
    { rnv with prevSoftSt' := psp, prevHardSt' := ph, stepsOnAdvance' := stl4 }
    v hph _
    Hwf Hin (Hasync.trans Hsa0.symm) Hdlen'
    (by show nextUnstable s.logst = _; rw [Hlogst, Haf12, Hnu0])
    (fun h => by
      rw [Hlogst, Haf2, Hf_snap]
      exact (Hrdp.1 h.2).2)
    Hstok' Htrm
    (by
      have hsn1 : (logAcceptApplying (logAcceptUnstable ls0) ce sz).sn = ls0.sn := by
        unfold logAcceptApplying logAcceptUnstable; split <;> rfl
      have hsn2 : ls0.sn = s.logst.sn := by
        rw [← Hls0]; unfold rdyLs lendLog; split <;> rfl
      rw [Hlogst, Haf3, Hf_st, hsn1, hsn2]; exact Hstor)
    ⟨fun h => readyNstate_guard (Hpvoff.1 h), Hpvoff.2.1, Hpvoff.2.2.1, Hpvoff.2.2.2.1,
      readyNstate_snapFol Hpvoff.2.2.2.2⟩ rfl rfl
    (by rw [Hlogst, Haf4, Hf_cm]; exact Hrs_clb) HrnflN HloanN
    HsdtN HroleN HphsN (toRState_ready rs rsN fp s L ce sz ⟨rfl, rfl⟩) (by omega)
    (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbpd hd hb) $$ Hrn Hphys Hghost Hsdrf Hpsp Hph Hsteps Hsteps_cap Hpend Hcommitted Hstrecs' Hloanc Hsloc' Hhist' Hledger' HdurN Hrntr Hsc [Hdd]
  -- (2026-11-30, T2 step 2b) the view of the last cut state: the cut set it to the batch's state
  · iExactEq Hdd
    simp only [rsN, Hhseq, ↓reduceIte]

end proof

end EtcdGrove
end Perennial

-- Projection lemmas, `@[simp, word_unfold]` (ProjSimps.lean).
proj_simps Perennial.EtcdGrove.readyNstate
