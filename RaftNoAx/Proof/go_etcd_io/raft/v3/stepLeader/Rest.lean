-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/stepLeader/Rest.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/proof_stepLeader.v`.

Lean notes: the Rocq `wp_wand`/`wp_if_join` joins are `wp_join … at next` (or
`at (If _ (Val #true) _)` for the `||` of `MaybeUpdate`); Rocq's `set … ; clearbody` of the
`Progress` maps is `generalize`. The type switches are decided by rewriting `m.Type'` to
its literal (`simp only [Hty, MsgX]`) rather than by `bool_decide_eq_false_2`. The Rocq
helper lemmas `commit_same`, `commit_same_nil`, `send_msgs_app2`, `become_probe_match`,
`maybe_update_match` and `repl_sends_eq` are not needed separately (the equalities are
closed inline by `simp [sendMsgs]`, `rfl`, `replSends_prvals`/`replSends_send_prvals`);
`list_set_self` (an element written back at itself) is new.

Read-index (2026-10-13, Lean-first): `MsgReadIndex` (`stepLeader.wp_proofReadindex`), the read
path of `MsgHeartbeatResp` (`recvAck`, `maybeAdvance` on the tracker's voter map, through
`ownRaftPhysC_readOnly_trk`, and the range over the confirmed requests, each answered by
`responseToReadIndexReq` and a `send`), and the release of the pending requests after a
commit (`MsgAppResp`). A queued request's fields are loaded from its persistent points-to
through the generated field accessors (`wp_auto` does not split `p ↦□ rv`).

raft v3.7 (2026-10-15, stage R4): the non-`MsgProp` branches, split out of `stepLeader.lean`
(whose main theorem imports this file and `stepLeader/MsgProp.lean`). Each
lemma takes the message as `msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩` (`"Hm"`) and reads its
fields through the getters it takes as hypotheses; joins over a getter carry `"Hm"`.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.stepLeader
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__bcastHeartbeat
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__sendAppend
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__maybeSendAppend
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__bcastAppend
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__appendEntry
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__maybeCommit
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntraced
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedSend
public import RaftNoAx.Spec.go_etcd_io.raft.v3.releasePendingReadIndexMessages
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.Progress__MaybeUpdate
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.Progress__MaybeDecrTo
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.Progress__BecomeProbe
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.Progress__BecomeReplicate
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.Progress__CanBumpCommit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.Inflights__FreeLE
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__findConflictByTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__lastIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__firstIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__committedEntryInCurrentTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.sendMsgReadIndexResponse
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__responseToReadIndexReq
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__send
public import RaftNoAx.Spec.go_etcd_io.raft.v3.readOnly__recvAck
public import RaftNoAx.Spec.go_etcd_io.raft.v3.readOnly__maybeAdvance
-- (2026-10-13) leader transfer
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__sendTimeoutNow
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__abortLeaderTransfer
-- (2026-10-13) the `MsgProp` branch, with the conf-change loop
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasStepR
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetType
-- (2026-10-15, raft v3.7) the message's getters
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetFrom
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetReject
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetRejectHint
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetLogTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetContext
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetTo

@[expose] public section

-- Build speed: the unused-variables linter cost 0.9s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

-- (2026-10-22) the eight `stepLeader` theorems one after another: in parallel they took 384s CPU,
-- in sequence 156s (presumably the WP tactics' caches, which are per thread, rebuilt by each);
-- wall alone 104s -> 190s, and the module is off the build's critical path
set_option Elab.async false

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-- (2026-10-20) A state's code is `1` only for `replicate` and `2` only for `snapshot` (proved
here once, out of the proofs' large contexts, where `simp_all` took a second each time). -/
private theorem prstateW64_ne_replicate {st : PRState} (h : st ≠ .replicate) :
    prstateW64 st ≠ W64 1 := by
  cases st <;> simp_all [prstateW64]

private theorem prstateW64_ne_snapshot {st : PRState} (h : st ≠ .snapshot) :
    prstateW64 st ≠ W64 2 := by
  cases st <;> simp_all [prstateW64]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

variable (c : CfgM)


/-- One peer's `Progress`, borrowed out of a struct whose `Progress` values are `pvs`
and given back at new values, keeping the state of the shape `{ s with prvals := _ }`
(so that a run of writes does not pile up record updates). -/
private theorem ownRaftPhys_pr_at (r : Loc) (id : w64) (s : NState) (pvs : GMap w64 Progress)
    (to : w64) (pr : Loc) (p : Progress) :
    ⊢ ownRaftPhysCV (GF := GF) c c.voters r id { s with prvals := pvs } -∗
      ⌜s.progress !! to = some pr⌝ -∗
      ⌜pvs !! to = some p⌝ -∗
      -- (stage R8a) the leader's progress bound of the value, taken back of the new one
      ⌜s.role = .leader → PrOkN s.gh.ns s.logst p⌝ ∗ ⌜LogNoWrap s.logst⌝ ∗
      -- (2026-11-30, T2 stage 2: F2) `PrAk` of the value, taken back of the new one; (2026-12-01,
      -- T2 (A)) at the peer's storage-backed floor `cf` (`prAkV`)
      ∃ cf : Int, ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → to ≠ id → PrAk cf s to p⌝ ∗
      ownProgress pr p ∗
      (∀ p', ownProgress pr p' -∗ ⌜p'.learner = p.learner⌝ -∗
         ⌜s.role = .leader → PrOkN s.gh.ns s.logst p'⌝ -∗
         ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → to ≠ id → PrAk cf s to p'⌝ -∗
         -- (2026-12-13, W02 `hBF` stage 3) the `active` flag (`PrActUpd`)
         ⌜PrActUpd id s to p p'⌝ -∗
         ownRaftPhysCV c c.voters r id { s with prvals := <[to := p']> pvs }) := by
  iintro Hphys %Hlk %Hv
  icases ownRaftPhysC_pr_upd c r id { s with prvals := pvs } to pr p $$ Hphys %Hlk %Hv
    with ⟨%Hok, %cf, %Hak, %Hnw, Hp, Hback⟩
  isplitr
  · ipureintro; exact Hok
  isplitr
  · ipureintro; exact Hnw
  iexists cf
  isplitr
  · ipureintro; exact Hak
  iframe Hp
  iintro %p' Hp %Hl %Hok' %Hak' %Hact
  iapply Hback $$ %p' Hp %Hl %Hok' %Hak' %Hact

set_option hygiene false in
/-- The leader's progress bound of the value a `Progress` write leaves (2026-10-16, stage R8a,
D11): from `Hok` (the old value's) and `Hnw` (`ownRaftPhys_pr_at`), by the lemma of the method
applied; `MaybeUpdate` from the acknowledged index's bound `Hidx` (`stepLeader.spec`'s premise). -/
local macro "prok" : tactic => `(tactic| (
  intro Hl
  first
  | exact Hok Hl
  | exact (Hok Hl).setPaused _
  | exact (Hok Hl).setInfl _
  | exact (Hok Hl).maybeUpdate Hnw (Hidx Hrej)))

set_option hygiene false in
/-- (2026-11-30, T2 stage 2: F2) `PrAk` of the value a `Progress` write leaves, from `Hak` (the old
value's): kept by a write of the flags or the window, or (an append response stepped after `raft.Step`
recorded it, `Hrec`) recorded. -/
local macro "prak" : tactic => `(tactic| (
  intro Hl Hf Hne
  first
  | exact Hak Hl Hf Hne
  | exact (Hak Hl Hf Hne).fields rfl rfl rfl
  | exact .inl (Hrec Hne)))

set_option hygiene false in
/-- (2026-12-13, W02 `hBF` stage 3) The `active` flag of the value a write leaves (`PrActUpd`): kept by
every method but the replies' `RecentActive = true`, whose sender is recorded (`Hpe`, `stepLeader.spec`'s
premise from `raft.Step`'s `PeRec`) or the node itself. -/
local macro "pract" : tactic => `(tactic| (
  first
  | (apply PrActUpd.of_eq; simp; done)
  | exact PrActUpd.of_eq rfl
  | exact fun _ _ _ => .inr (.inr Hpe)
  | (intro _ _ _
     by_cases hfi : m.From' = id
     · exact .inr (.inl hfi)
     · exact .inr (.inr (Hpe hfi)))))

private theorem ownRaftPhys_ins_id (r : Loc) (id : w64) (s : NState) (pvs : GMap w64 Progress)
    (k : w64) (a : Progress) (Hk : pvs !! k = some a) :
    ⊢ ownRaftPhysCV (GF := GF) c c.voters r id { s with prvals := <[k := a]> pvs } -∗
      ownRaftPhysCV c c.voters r id { s with prvals := pvs } := by
  rw [GMap.insert_id pvs k a Hk]
  iintro H; iexact H

private theorem ownRaftPhys_prvals_self (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c c.voters r id s -∗ ownRaftPhysCV c c.voters r id { s with prvals := s.prvals } := by
  iintro H; iexact H

/-- `Match` under `MaybeDecrTo`. -/
private theorem decrTo_match (p : Progress) (a b : w64) :
    (progressMaybeDecrTo p a b).2.matched = p.matched := by
  unfold progressMaybeDecrTo
  repeat' split
  all_goals rfl

private theorem sendMsgs_nil_prvals (s : NState) (pvs : GMap w64 Progress) :
    { sendMsgs s [] with prvals := pvs } = { s with prvals := pvs } := by
  simp [sendMsgs]

/-! The read path's pure facts. -/

private theorem recvAck_pending (r : ReadOnly) (src : w64) (ctx : List w8) :
    (readonlyRecvAck r src ctx).pending = r.pending ∧
    (readonlyRecvAck r src ctx).confirmed = r.confirmed := by
  unfold readonlyRecvAck; split <;> exact ⟨rfl, rfl⟩

private theorem advance_mem (r : ReadOnly) (N : w64) (q : ReadReq)
    (H : q ∈ (readonlyAdvance r N).2) : q ∈ r.pending := by
  unfold readonlyAdvance at H
  split at H
  · simp at H
  · exact List.mem_of_mem_take H

/-- After the sender's acknowledgement, every voter's is still a position sent. -/
private theorem recvAck_bound (cfg : GSet w64) (r : ReadOnly) (src : w64) (ctx : List w8)
    (Hb : ∀ v ∈ cfg, uint.Z ((r.acks !! v).getD (W64 0))
            ≤ uint.Z r.confirmed + (r.pending.length : Int))
    (Hc : ctx ≠ [] → uint.Z (leToU64 (ctx.take 8))
            ≤ uint.Z r.confirmed + (r.pending.length : Int)) :
    ∀ v ∈ cfg, uint.Z (((readonlyRecvAck r src ctx).acks !! v).getD (W64 0))
      ≤ uint.Z (readonlyRecvAck r src ctx).confirmed +
        ((readonlyRecvAck r src ctx).pending.length : Int) := by
  intro v Hv
  unfold readonlyRecvAck
  split
  · exact Hb v Hv
  · rename_i hne
    simp only
    by_cases hv : src = v
    · subst hv
      rw [GMap.lookup_insert_eq]
      simp only [Option.getD_some]
      rw [w64Max_spec]
      have := Hb src Hv
      have := Hc hne
      omega
    · rw [GMap.lookup_insert_ne _ _ hv]
      exact Hb v Hv

private theorem readRespondAll_snoc (id : w64) (s : NState) (qs : List ReadReq) (n : Nat)
    (q : ReadReq) (H : qs[n]? = some q) :
    readRespondAll id s (qs.take (n + 1)) = readRespond id (readRespondAll id s (qs.take n)) q := by
  unfold readRespondAll
  rw [List.take_add_one, H]
  simp [List.foldl_append]

set_option maxHeartbeats 1600000 in
/-- **`MsgVoteResp`, `MsgApp`, `MsgHeartbeat`, `MsgPreVoteResp`**: both switches fall
through, whether or not the sender has a `Progress`. -/
theorem stepLeader.wp_proofNoop
    (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool)
    (Hty : m.Type' = MsgVoteResp ∨ m.Type' = MsgApp ∨
      m.Type' = MsgHeartbeat ∨ m.Type' = MsgPreVoteResp ∨ m.Type' = MsgReadIndexResp)
    (G : List Msg → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, slice 14) the caller's resource, untouched, at the outbox
        "HG" ∷ G s.outbox }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ G s'.outbox ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, HG⟩
  wp_auto
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  have Hres : LeaderNonpropResultC c id s m ents ctx s := Or.inl ⟨Hty, rfl⟩
  -- (2026-10-20) neither switch has an arm for the five types: each is joined, the type split
  -- inside it, so that the rest of the function is verified once
  wp_join at next with [Hm]
  · rcases Hty with Hl | Hl | Hl | Hl | Hl <;>
      simp only [Hl, MsgVoteResp, MsgApp, MsgHeartbeat, MsgPreVoteResp, MsgReadIndexResp] <;>
      wp_auto <;> wp_join_done
  wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_progress_map c tv _ $$ Htrk with ⟨#Hprs, -, Htrk⟩
  try wp_auto
  ihave Hphys := Hback $$ Htrkf Htrk
  wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ s.progress
    m.From' _ $$ Hprs with -
  wp_if_destruct
  · -- no `Progress` for the sender: `Debugf`, return
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    iapply HΦ
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, Hres⟩
  · wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_join at next with [Hm]
    · rcases Hty with Hl | Hl | Hl | Hl | Hl <;>
        simp only [Hl, MsgVoteResp, MsgApp, MsgHeartbeat, MsgPreVoteResp, MsgReadIndexResp] <;>
        wp_auto <;> wp_join_done
    iapply HΦ
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, Hres⟩

/-- (2026-10-13) The result of the five types `stepLeader` was extended to last, for a
state reached without touching anything but `lt`, the outbox and `Progress` values. -/
private theorem rest_res (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (lt' : w64) (ms : List Msg) (pvs : GMap w64 Progress)
    (Hty : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader)
    (Hms : ReplSends id s ms) (Hmm : prvalsMatch pvs = prvalsMatch s.prvals)
    (Hu : m.Type' = MsgUnreachable → lt' = s.lt ∧ ms = [])
    (Hx : m.Type' = MsgTransferLeader → ms ≠ [] → m.From' ∈ c.voters ∧ m.From' ≠ id) :
    LeaderNonpropResultC c id s m ents ctx
      { sendMsgs { s with lt := lt' } ms with prvals := pvs } :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, lt', ms, pvs, rfl, ⟨Hms, Hx⟩, Hmm, Hu⟩)))))

private theorem rest_nil (s : NState) :
    s = { sendMsgs { s with lt := s.lt } [] with prvals := s.prvals } := by
  cases s; simp [sendMsgs]

private theorem rest_res_self (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (ctx : List w8)
    (Hty : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader) :
    LeaderNonpropResultC c id s m ents ctx s := by
  have H : LeaderNonpropResultC c id s m ents ctx
      { sendMsgs { s with lt := s.lt } [] with prvals := s.prvals } :=
    rest_res c id s m ents ctx s.lt [] s.prvals Hty
    (fun _ h => absurd h List.not_mem_nil) rfl (fun _ => ⟨rfl, rfl⟩) (fun _ h => absurd rfl h)
  rwa [← rest_nil s] at H

private theorem rest_prvals (s : NState) (pvs : GMap w64 Progress) :
    ({ s with prvals := pvs } : NState) = { sendMsgs { s with lt := s.lt } [] with prvals := pvs } := by
  cases s; simp [sendMsgs]

set_option maxHeartbeats 1600000 in
/-- **`MsgForgetLeader`** (the first switch's `return nil`) and **`MsgTimeoutNow`** (no arm,
whether or not the sender has a `Progress`), 2026-10-13. -/
theorem stepLeader.wp_proofRest0
    (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool)
    (Hty : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow) (G : List Msg → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, slice 14) the caller's resource, untouched, at the outbox
        "HG" ∷ G s.outbox }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ G s'.outbox ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, HG⟩
  wp_auto
  have Hres : LeaderNonpropResultC c id s m ents ctx s :=
    rest_res_self c id s m ents ctx (by rcases Hty with h | h <;> simp [h])
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  rcases Hty with Hl | Hl
  · simp only [Hl, MsgForgetLeader]
    wp_auto
    iapply HΦ
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, Hres⟩
  · simp only [Hl, MsgTimeoutNow]
    wp_auto
    icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
    icases ownTrackerC_progress_map c tv _ $$ Htrk with ⟨#Hprs, -, Htrk⟩
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    try wp_auto
    ihave Hphys := Hback $$ Htrkf Htrk
    wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ s.progress
      m.From' _ $$ Hprs with -
    wp_if_destruct
    · wp_apply raft.wp_load_idC $$ Hphys as Hphys
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_raft_logC
      iapply HΦ
      iframe Hphys
      isplitl [HG]
      · iidx HG
      ipureintro
      exact ⟨rfl, Hres⟩
    · wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
      simp only [Hl, MsgTimeoutNow]
      wp_auto
      iapply HΦ
      iframe Hphys
      isplitl [HG]
      · iidx HG
      ipureintro
      exact ⟨rfl, Hres⟩

set_option maxHeartbeats 1600000 in
/-- **`MsgUnreachable`** (a replicating peer back to probing) and **`MsgSnapStatus`** (a
snapshotting peer back to probing, paused; on a failure its pending snapshot forgotten
first), 2026-10-13: `Progress` states, never `Match`. -/
theorem stepLeader.wp_proofReport
    (wp_Progress_BecomeProbe : tracker.Progress.BecomeProbe.spec (GF := GF) (hG := hG))
        (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (wp_GetReject : raftpb.Message.GetReject.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool) (Hty : m.Type' = MsgUnreachable ∨ m.Type' = MsgSnapStatus)
    (G : List Msg → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, slice 14) the caller's resource, untouched, at the outbox
        "HG" ∷ G s.outbox }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ G s'.outbox ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, HG⟩
  have Hty' : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader := by
    rcases Hty with h | h <;> simp [h]
  have Hres0 : LeaderNonpropResultC c id s m ents ctx s := rest_res_self c id s m ents ctx Hty'
  wp_auto
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  -- (2026-10-20) the first switch has an arm for neither type: joined, the type split inside
  -- it, so that what follows up to the second switch is verified once
  wp_join at next with [Hm]
  · rcases Hty with Hl | Hl <;> simp only [Hl, MsgUnreachable, MsgSnapStatus] <;> wp_auto <;>
      wp_join_done
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_progress_map c tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
  icases ownTrackerC_prvals_dom c tv _ $$ Htrk with ⟨%Hpdom, Htrk⟩
  dsimp only at Hdom Hpdom
  wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
  try wp_auto
  ihave Hphys := Hback $$ Htrkf Htrk
  wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ s.progress
    m.From' _ $$ Hprs with -
  rcases Hlk : s.progress !! m.From' with _ | pr
  · simp only [Option.getD_none]
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    iapply HΦ $$ %interface.nil %s
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, Hres0⟩
  simp only [Option.getD_some]
  obtain ⟨p, Hpvs⟩ : ∃ p, s.prvals !! m.From' = some p := by
    rw [← GMap.elem_of_dom, Hpdom, GMap.elem_of_dom]; exact ⟨pr, Hlk⟩
  ihave Hphys := ownRaftPhys_prvals_self c r id s $$ Hphys
  icases ownRaftPhys_pr_at c r id s s.prvals m.From' pr p $$ Hphys %Hlk %Hpvs with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
  iNamed Hpa
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hpv
  wp_if_destruct
  · exact absurd rfl Hnn
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  have Habs' := (progressAbs_Some _ _ _).1 Habs
  have Hst := Habs'.2.1
  rcases Hty with Hl | Hl <;> simp only [Hl, MsgUnreachable, MsgSnapStatus] <;> wp_auto <;>
    rw [Hst]
  · -- `MsgUnreachable`: `if pr.State == StateReplicate { pr.BecomeProbe() }`
    ihave Hpa := ownProgress_intro pr _ p $$ Hpv Hinfl %Habs
    wp_join iprop(∃ (p' : Progress), "Hphys" ∷ ownRaftPhysCV c c.voters r id
          { s with prvals := <[m.From' := p']> s.prvals } ∗
        "%Hpm" ∷ ⌜p'.matched = p.matched⌝ ∗ "pr" ∷ pr_ptr ↦ pr) at next
      with [Hpa Hpback pr] as HR
    · by_cases Hrep : p.state = .replicate
      · rw [Hrep]
        wp_auto
        wp_apply wp_Progress_BecomeProbe $$ [$Hpa] as Hpa
        ihave Hphys := Hpback $$ %(progressBecomeProbe p) Hpa %(by first | rfl | simp)
          %(fun Hl => (Hok Hl).becomeProbe Hnw (fun _ => Hrep))
          %(fun Hl Hf Hne => (Hak Hl Hf Hne).becomeProbe (Hok Hl).1 Hnw (by rw [Hrep]; decide)) %(by pract)
        wp_join_done
        iexists progressBecomeProbe p
        iframe
        ipureintro; rfl
      · have Hne : prstateW64 p.state ≠ W64 1 := prstateW64_ne_replicate Hrep
        simp only [show (prstateW64 p.state = W64 1) = False from eq_false Hne, decide_false]
        wp_auto
        ihave Hphys := Hpback $$ %p Hpa %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
        wp_join_done
        iexists p
        iframe
        ipureintro; rfl
    iNamed HR
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    iapply HΦ $$ %interface.nil %_
    rw [rest_prvals s]
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, rest_res c id s m ents ctx s.lt [] _ Hty' (fun _ h => absurd h List.not_mem_nil)
      (prvalsMatch_insert_same _ _ p _ Hpvs Hpm) (fun _ => ⟨rfl, rfl⟩) (fun _ h => absurd rfl h)⟩
  · -- `MsgSnapStatus`: only a peer receiving a snapshot
    by_cases Hsn : p.state = .snapshot
    rotate_left
    · have Hne : prstateW64 p.state ≠ W64 2 := prstateW64_ne_snapshot Hsn
      simp only [show (prstateW64 p.state = W64 2) = False from eq_false Hne, decide_false]
      wp_auto
      ihave Hphys := Hpback $$ %p [Hpv Hinfl] %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
      · iapply ownProgress_intro $$ Hpv Hinfl %Habs
      ihave Hphys := ownRaftPhys_ins_id c r id s s.prvals m.From' p Hpvs $$ Hphys
      iapply HΦ $$ %interface.nil %s
      iframe Hphys
      isplitl [HG]
      · iidx HG
      ipureintro
      exact ⟨rfl, Hres0⟩
    rw [Hsn]
    wp_auto
    -- a failure first forgets the pending snapshot (`pr.PendingSnapshot = 0`); then
    -- `BecomeProbe` and a log line, joined
    wp_join iprop(∃ (p' : Progress), "Hphys" ∷ ownRaftPhysCV c c.voters r id
          { s with prvals := <[m.From' := p']> s.prvals } ∗
        "%Hpm" ∷ ⌜p'.matched = p.matched⌝ ∗ "pr" ∷ pr_ptr ↦ pr ∗ "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        "r" ∷ r_ptr ↦ r) at next
      with [Hpv Hinfl Hpback pr m Hm r] as HR
    · wp_apply wp_GetReject.1 ml _ _ _ _ $$ [$Hm] as Hm
      cases Hrj : m.Reject'
      · wp_auto
        ihave Hpa := ownProgress_intro pr _ p $$ Hpv Hinfl %Habs
        wp_apply wp_Progress_BecomeProbe $$ [$Hpa] as Hpa
        ihave Hphys := Hpback $$ %(progressBecomeProbe p) Hpa %(by first | rfl | simp)
          %(fun Hl => (Hok Hl).becomeProbe Hnw (fun hns => absurd Hsn ((Hok Hl).2 hns).2.2))
          %(fun Hl Hf Hne => (Hak Hl Hf Hne).becomeProbe (Hok Hl).1 Hnw (by rw [Hsn]; decide)) %(by pract)
        wp_apply raft.wp_load_idC $$ Hphys as Hphys
        wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
        wp_raft_logC
        wp_join_done
        iexists progressBecomeProbe p
        iframe
        ipureintro; rfl
      · wp_auto
        ihave Hpa := ownProgress_intro pr _ { p with pendingSnapshot := W64 0 } $$ Hpv Hinfl
          %(by
            obtain ⟨H1, H2, H3, H4, H5, -, H7, H8, H9⟩ := Habs'
            exact (progressAbs_Some _ _ _).2 ⟨H1, H2, H3, H4, H5, rfl, H7, H8, H9⟩)
        wp_apply wp_Progress_BecomeProbe $$ [$Hpa] as Hpa
        ihave Hphys := Hpback $$ %(progressBecomeProbe { p with pendingSnapshot := W64 0 }) Hpa %(by first | rfl | simp)
          %(fun Hl => (Hok Hl).clearSnap.becomeProbe Hnw (fun hns => absurd Hsn ((Hok Hl).2 hns).2.2))
          %(fun Hl Hf Hne => (PrAk.fields (p' := { p with pendingSnapshot := W64 0 }) (Hak Hl Hf Hne)
            rfl rfl rfl).becomeProbe (Hok Hl).clearSnap.1 Hnw (by simp only [Hsn]; decide)) %(by pract)
        wp_apply raft.wp_load_idC $$ Hphys as Hphys
        wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
        wp_raft_logC
        wp_join_done
        iexists progressBecomeProbe { p with pendingSnapshot := W64 0 }
        iframe
        ipureintro; rfl
    iNamed HR
    -- `pr.MsgAppFlowPaused = true`
    icases ownRaftPhys_pr_at c r id s (<[m.From' := p']> s.prvals) m.From' pr p' $$ Hphys
      %Hlk %(GMap.lookup_insert_eq _ _ _) with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
    iNamed Hpa
    wp_auto
    have Habs2 := (progressAbs_Some _ _ _).1 Habs
    ihave Hphys := Hpback $$ %{ p' with paused := true } [Hpv Hinfl] %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
    · iapply ownProgress_intro pr _ { p' with paused := true } $$ Hpv Hinfl
      ipureintro
      obtain ⟨H1, H2, H3, H4, H5, H6, -, H8, H9⟩ := Habs2
      exact (progressAbs_Some _ _ _).2 ⟨H1, H2, H3, H4, H5, H6, rfl, H8, H9⟩
    iapply HΦ $$ %interface.nil %_
    rw [rest_prvals s]
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    refine ⟨rfl, rest_res c id s m ents ctx s.lt [] _ Hty' (fun _ h => absurd h List.not_mem_nil) ?_
      (fun _ => ⟨rfl, rfl⟩) (fun _ h => absurd rfl h)⟩
    rw [prvalsMatch_insert_same (<[m.From' := p']> s.prvals) m.From' p' { p' with paused := true }
      (GMap.lookup_insert_eq _ _ _) rfl]
    exact prvalsMatch_insert_same _ _ p _ Hpvs Hpm

/-- (antithesis parity B1, option (b)) An accepted append response that reaches `maybeCommit`
(`AppRespRan`) sets its sender's `Match` to its index. -/
private theorem appRespMatch_ran_self (s : NState) (src index : w64) (H : AppRespRan s src index) :
    appRespMatch s src index !! src = some index := by
  obtain ⟨p, hp, h⟩ := H
  have hm : prvalsMatch s.prvals !! src = some p.matched := by
    simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap, hp]; rfl
  rw [appRespMatch_of_some s src index p.matched hm, GMap.lookup_insert_eq]
  rcases h with h | ⟨h, -⟩
  · simp [h]
  · subst h; simp

set_option maxHeartbeats 1600000 in
/-- **`MsgTransferLeader`** (2026-10-13): from a peer with a `Progress`; a learner's is
ignored (since 2026-10-13, stage L); a transfer to the same node in progress is kept, one to another is aborted first;
to the leader itself, ignored; otherwise the transferee is recorded, and gets a
`MsgTimeoutNow` (outside the model) if caught up, an append otherwise. -/
theorem stepLeader.wp_proofTransfer
    (wp_raft_sendAppend : raft.sendAppend.spec (GF := GF) (hG := hG))
    (wp_raft_sendTimeoutNow : raft.sendTimeoutNow.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_raft_abortLeaderTransfer : raft.abortLeaderTransfer.spec (GF := GF) (hG := hG))
        (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool)
    (Hty : m.Type' = MsgTransferLeader) (Hlead : s.role = .leader) (Hsf : s.stepfn = stepFuncOf .leader) (Htz : s.term ≠ W64 0)
    -- (2026-11-12, trace-check implementation step 3, the design's §3.6 physical half) not at a
    -- traced node (`raft.Step.spec`'s premise): `sendTimeoutNow`'s
    (Htr : s.gh.tr = none)
    -- (2026-11-24, #33 S4) the request recorded as stepped (`NGhost.xs`): the transferee's store and
    -- `sendTimeoutNow`'s
    (Hxs : s.gh.xs = true)
    -- (antithesis parity B1, option (b)) a caught-up transferee recorded (`NGhost.xt`): `sendTimeoutNow`'s
    (Hxt : m.From' ≠ id → (prvalsMatch s.prvals !! m.From').getD (W64 0) = logLast s.logst →
      (s.gh.xt !! (m.From', s.term)).isSome)
    (G : List Msg → IProp GF) {nc : Bool} (Hidx : IdxFreeN nc s.gh.tr G) :
    -- (raft-final, 2026-10-29, U9: until then leader transfer on, `Hxo : s.gh.xf = false`)
    -- (Q8 stage 1, slice 8; until then the premise `s.gh.tr = none`) the two sends' gates, at the
    -- state with the transferee recorded: `sendTimeoutNow`'s (no event) and `sendAppend`'s
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        "HG" ∷ G s.outbox ∗
        "Hgtnow" ∷ (∀ o : List Msg, G o -∗ HookGateOpt s.gh.tr r none (G o)) ∗
        "Hgxapp" ∷ (∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState s) mm ∧
            mm.commit = (toPState s).commit ∧ mm.dst = m.From' ∧
            uint.Z ((prvalsMatch s.prvals !! m.From').getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
          HookGateOpt s.gh.tr r (sendOutGate id { s with lt := m.From' } c MsgApp [mm]) (G (o ++ [mm]))) ∗
        "#Hnosnap" ∷ NoSnapG nc s.gh.tr s.logst }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ G s'.outbox ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, HG, Hgtnow, Hgxapp, #Hnosnap⟩
  have Hty' : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader := by simp [Hty]
  have Hres0 : ∀ lt', LeaderNonpropResultC c id s m ents ctx
      { sendMsgs { s with lt := lt' } [] with prvals := s.prvals } := fun lt' =>
    rest_res c id s m ents ctx _ [] _ Hty' (fun _ h => absurd h List.not_mem_nil) rfl
      (fun h => absurd (Hty.symm.trans h)
        (by simp only [MsgTransferLeader, MsgUnreachable, ne_eq]; first | exact of_decide_eq_true rfl | word))
      (fun _ h => absurd rfl h)
  wp_auto
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgTransferLeader]
  wp_auto
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_progress_map c tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
  icases ownTrackerC_prvals_dom c tv _ $$ Htrk with ⟨%Hpdom, Htrk⟩
  -- (#33 parity B1) the tracked ids, and their learner flags: a tracked non-learner is a voter
  icases ownTrackerC_pure c tv _ $$ Htrk with ⟨%Htpure, Htrk⟩
  dsimp only at Hdom Hpdom Htpure
  wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
  try wp_auto
  ihave Hphys := Hback $$ Htrkf Htrk
  wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ s.progress
    m.From' _ $$ Hprs with -
  cases Hlk : s.progress !! m.From' with
  | none =>
    simp only [Option.getD_none]
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    iapply HΦ $$ %interface.nil %s
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, rest_res_self c id s m ents ctx Hty'⟩
  | some pr =>
  simp only [Option.getD_some]
  have Hfcfg : m.From' ∈ domSet s.progress := (GMap.elem_of_dom _ _).2 ⟨pr, Hlk⟩
  obtain ⟨p, Hpvs⟩ : ∃ p, s.prvals !! m.From' = some p := by
    rw [← GMap.elem_of_dom, Hpdom, GMap.elem_of_dom]; exact ⟨pr, Hlk⟩
  icases ownRaftPhysC_pr c r id s m.From' pr p $$ Hphys %Hlk %Hpvs with ⟨Hpa, Hpback⟩
  iNamed Hpa
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hpv
  wp_if_destruct
  · exact absurd rfl Hnn
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgTransferLeader]
  wp_auto
  have Habs' := (progressAbs_Some _ _ _).1 Habs
  rw [Habs'.1]
  cases Hpl : p.learner
  rotate_left
  · -- a learner (2026-10-13): ignored
    wp_auto
    ihave Hphys := Hpback $$ [Hpv Hinfl]
    · iapply ownProgress_intro $$ Hpv Hinfl %Habs
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_raft_logC
    iapply HΦ $$ %interface.nil %s
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, rest_res_self c id s m ents ctx Hty'⟩
  wp_auto
  ihave Hphys := Hpback $$ [Hpv Hinfl]
  · iapply ownProgress_intro $$ Hpv Hinfl %Habs
  wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
  wp_apply raft.wp_load_leadTransfereeC $$ Hphys as Hphys
  -- `if lastLeadTransferee != None`: the same transferee is kept (return), another one is
  -- aborted; either way the state is `s` with no transfer. (2026-10-20) Joined: every case
  -- falls through at `{ s with lt := W64 0 }` or returns `nil` at `s`, so that the rest is
  -- verified once
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ r_ptr ↦ r ∗ pr_ptr ↦ pr ∗
        msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ leadTransferee_ptr ↦ m.From' ∗
        lastLeadTransferee_ptr ↦ s.lt ∗ «$res0_ptr» ↦ interface.nil ∗
        ownRaftPhysCV c c.voters r id { s with lt := W64 0 }) ∨
      (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ interface.nil ∗ ownRaftPhysCV c c.voters r id s)))
      at next with [-HΦ HG Hgtnow Hgxapp]
  · by_cases Hlt0 : s.lt = W64 0
    · -- none in progress
      rw [decide_eq_true Hlt0]
      wp_auto
      ihave Hphys := ownRaftPhysC_eq c r id s { s with lt := W64 0 }
        (by cases s; simp_all) $$ Hphys
      ileft
      iframe
      ipureintro; rfl
    rw [decide_eq_false Hlt0]
    wp_auto
    by_cases Hsame : s.lt = m.From'
    · rw [decide_eq_true Hsame]
      wp_auto
      wp_apply raft.wp_load_idC $$ Hphys as Hphys
      wp_apply raft.wp_load_TermC $$ Hphys as Hphys
      wp_raft_logC
      iright
      iframe
      ipureintro; rfl
    rw [decide_eq_false Hsame]
    wp_auto
    wp_apply wp_raft_abortLeaderTransfer $$ [$Hphys] as Hphys
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply raft.wp_load_TermC $$ Hphys as Hphys
    wp_raft_logC
    ileft
    iframe
    ipureintro; rfl
  iintro (⟨%Hv, r, pr, Hm, leadTransferee, lastLeadTransferee, «$res0», Hphys⟩ |
    ⟨%Hv, «$res0», Hphys⟩)
  rotate_left
  · -- the same transferee: `nil`, the state unchanged
    subst Hv
    wp_auto
    iapply HΦ $$ %interface.nil %s
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, rest_res_self c id s m ents ctx Hty'⟩
  subst Hv
  wp_auto
  -- `if leadTransferee == r.id`: ignored
  wp_apply raft.wp_load_idC $$ Hphys as Hphys
  by_cases Hself : m.From' = id
  · rw [decide_eq_true Hself]
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_raft_logC
    iapply HΦ $$ %interface.nil %_
    ihave Hphys := ownRaftPhysC_eq c r id _
      { sendMsgs { s with lt := W64 0 } [] with prvals := s.prvals } (by cases s; simp [sendMsgs])
      $$ Hphys
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, Hres0 _⟩
  rw [decide_eq_false Hself]
  wp_auto
  wp_apply raft.wp_load_idC $$ Hphys as Hphys
  wp_apply raft.wp_load_TermC $$ Hphys as Hphys
  wp_raft_logC
  wp_apply raft.wp_store_electionElapsedC $$ Hphys as Hphys
  wp_apply raft.wp_store_leadTransferee_toC c r id _ m.From' Hself
    (by first | exact Hxs | simpa using Hxs | simp_all) $$ Hphys as Hphys
  -- `if pr.Match == r.raftLog.lastIndex()`
  icases ownRaftPhysC_pr c r id _ m.From' pr p $$ Hphys %Hlk %Hpvs with ⟨Hpa, Hpback⟩
  iNamed Hpa
  wp_auto
  ihave Hphys := Hpback $$ [Hpv Hinfl]
  · iapply ownProgress_intro $$ Hpv Hinfl %Habs
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  icases ownRaftPhysC_log_same c r id _ $$ Hphys with ⟨Hlog, Hlogback⟩
  wp_apply wp_raftLog_lastIndex $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
  ihave Hphys := Hlogback $$ Hlog
  wp_if_destruct
  · -- caught up: `MsgTimeoutNow` now
    -- (antithesis parity B1, option (b)) the transferee recorded (`Hxt`): its `Match` is the last index
    have Hmt : (prvalsMatch s.prvals !! m.From').getD (W64 0) = logLast s.logst := by
      have hl := logLast_eq_of_Z _ _ Hli
      have hpm := ((progressAbs_Some _ _ _).1 Habs).2.2.1
      simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap, Hpvs]
      first
        | (rw [← hpm]; exact hl)
        | (simp only [Option.map_some', Option.getD_some]; rw [← hpm]; exact hl)
        | (simp; rw [← hpm]; exact hl)
    ihave Hphys := ownRaftPhysC_eq c r id _ { s with lt := m.From' } (by cases s; simp_all) $$ Hphys
    ispecialize Hgtnow $$ %s.outbox HG
    wp_apply wp_raft_sendTimeoutNow c r id { s with lt := m.From' } m.From' (G s.outbox) Hself
      (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all) Htr Hxs
      (Hxt Hself Hmt) $$ [$Hphys $Hgtnow]
      as ⟨Hphys, HG⟩
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_raft_logC
    iapply HΦ $$ %interface.nil %_
    ihave Hphys := ownRaftPhysC_eq c r id _
      { sendMsgs { s with lt := m.From' } [] with prvals := s.prvals } (by cases s; simp [sendMsgs])
      $$ Hphys
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, Hres0 _⟩
  · -- behind: an append
    ihave Hphys := ownRaftPhysC_eq c r id _ { s with lt := m.From' } (by cases s; simp_all) $$ Hphys
    ihave Hga : ∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState ({ s with lt := m.From' } : NState)) mm ∧
          mm.commit = (toPState ({ s with lt := m.From' } : NState)).commit ∧ mm.dst = m.From' ∧
          uint.Z ((prvalsMatch ({ s with lt := m.From' } : NState).prvals !! m.From').getD (W64 0)) ≤
            uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
        HookGateOpt ({ s with lt := m.From' } : NState).gh.tr r
          (sendOutGate id { s with lt := m.From' } c MsgApp [mm]) (G (o ++ [mm])) $$ [Hgxapp]
    · iintro %mm %o %Hmm HG
      ispecialize Hgxapp $$ %mm %o %Hmm HG
      iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$ Hgxapp
    ihave #Hns : NoSnapG (GF := GF) nc ({ s with lt := m.From' } : NState).gh.tr
        ({ s with lt := m.From' } : NState).logst $$ []
    · iexact Hnosnap
    wp_apply wp_raft_sendAppend c r id { s with lt := m.From' } m.From' G Hself (by exact Hfcfg)
      (by exact Hlead) (by first | exact Hsf | simp_all) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
      Hidx $$ [$Hphys $Hga $HG $Hns] as %ms %pvs ⟨Hphys, %Hms, %Hmm, HG⟩
    iapply HΦ $$ %interface.nil %_
    ihave Hphys := ownRaftPhysC_eq c r id _
      { sendMsgs { s with lt := m.From' } ms with prvals := pvs } (by cases s; simp [sendMsgs])
      $$ Hphys
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    -- the transferee a voter: tracked (`pr != nil`), not a learner
    have Hvot : m.From' ∈ c.voters := by
      have Hids : m.From' ∈ c.voters ∪ c.learners := by
        have h := Htpure.2.1; rw [h] at Hfcfg; exact Hfcfg
      have Hnl : m.From' ∉ c.learners := by
        have h := Htpure.2.2.1 _ _ Hpvs
        rw [Hpl] at h
        exact of_decide_eq_false h.symm
      rcases (GMap.elem_of_union _ _ _).1 Hids with h | h
      · exact h
      · exact absurd h Hnl
    exact ⟨rfl, rest_res c id s m ents ctx _ ms pvs Hty' Hms Hmm
      (fun h => absurd (Hty.symm.trans h)
        (by simp only [MsgTransferLeader, MsgUnreachable, ne_eq]; first | exact of_decide_eq_true rfl | word))
      (fun _ _ => ⟨Hvot, Hself⟩)⟩

set_option maxHeartbeats 1600000 in
/-- **`MsgBeat`**: `bcastHeartbeat`, return. -/
theorem stepLeader.wp_proofBeat
    (wp_raft_bcastHeartbeat : raft.bcastHeartbeat.spec (GF := GF) (hG := hG))
        (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool) (Hty : m.Type' = MsgBeat) (Hlead : s.role = .leader) (Htz : s.term ≠ W64 0)
    (G : List Msg → IProp GF) :
    -- (Q8 stage 1, slice 8; until then the premise `s.gh.tr = none`) `bcastHeartbeat`'s gate
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        "#Hgate" ∷ □ (∀ (to cm : w64) (o : List Msg), ⌜to ≠ id ∧ to ∈ domSet s.progress⌝ -∗
          ⌜uint.Z cm = min (uint.Z s.logst.committed)
            (uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0)))⌝ -∗ G o -∗
          HookGateOpt s.gh.tr r (sendOutGate id s c MsgHeartbeat
            [Msg.mkV .heartbeat id to s.term false (W64 0) (W64 0) cm (W64 0) [] [] (hbCtx s.rd.ro)])
            (G (o ++ [Msg.mkV .heartbeat id to s.term false (W64 0) (W64 0) cm (W64 0) [] [] (hbCtx s.rd.ro)]))) ∗
        "HG" ∷ G s.outbox }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ G s'.outbox ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, #Hgate, HG⟩
  wp_auto
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgBeat]
  wp_auto
  wp_apply wp_raft_bcastHeartbeat c r id s G Hlead Htz $$ [$Hphys $Hgate $HG]
    as %ms %pvs ⟨Hphys, %Hms, %Hmm, HG⟩
  iapply HΦ
  iframe Hphys HG
  ipureintro
  exact ⟨rfl, Or.inr (Or.inl ⟨Hty, ms, pvs, rfl,
    Hms, Hmm⟩)⟩

set_option maxHeartbeats 1600000 in
/-- **`MsgHeartbeatResp`** (2026-11-10, Q8 stage 1 slice 9; until then the premise `s.gh.tr = none`):
the flow-control `sendAppend`'s gate, at `s` (the `Progress` values, which the gate does not read,
moved), and each read-index response's, at no event, `G` to `G`. -/
theorem stepLeader.wp_proofHbresp
    (wp_raft_sendAppend : raft.sendAppend.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_readOnly_recvAck : readOnly.recvAck.spec (GF := GF) (hG := hG))
    (wp_readOnly_maybeAdvance : readOnly.maybeAdvance.spec (GF := GF) (hG := hG))
    (wp_raft_responseToReadIndexReq : raft.responseToReadIndexReq.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
        (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (wp_GetContext : raftpb.Message.GetContext.spec (GF := GF) (hG := hG))
    (wp_GetTo : raftpb.Message.GetTo.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool)
    (Hty : m.Type' = MsgHeartbeatResp) (Hlead : s.role = .leader) (Hsf : s.stepfn = stepFuncOf .leader) (Htz : s.term ≠ W64 0) (Hself : m.From' ≠ id)
    -- (2026-12-13, W02 `hBF` stage 3) the sender recorded (`stepLeader.spec`'s premise, `PeRec`)
    (Hpe : (s.gh.pe !! m.From').isSome = true)
    (Hvne : c.voters ≠ ∅) (Hrd : RdOk c.voters s.rd)
    (Hclen : ctx = [] ∨ 8 ≤ ctx.length)
    (Hcb : ctx ≠ [] → uint.Z (leToU64 (ctx.take 8))
            ≤ uint.Z s.rd.ro.confirmed + (s.rd.ro.pending.length : Int))
    (G : List Msg → IProp GF) {nc : Bool} (Hidx : IdxFreeN nc s.gh.tr G) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        "HG" ∷ G s.outbox ∗
        "Hgapp" ∷ (∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState s) mm ∧
            mm.commit = s.logst.committed ∧ mm.dst = m.From' ∧
            uint.Z ((prvalsMatch s.prvals !! m.From').getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
          HookGateOpt s.gh.tr r (sendOutGate id s c MsgApp [mm]) (G (o ++ [mm]))) ∗
        "#Hgresp" ∷ □ (∀ (mm : Msg) (o : List Msg), ⌜mm.ty = .readIndexResp⌝ -∗ G o -∗
          HookGateOpt s.gh.tr r none (G (o ++ [mm]))) ∗
        "#Hnosnap" ∷ NoSnapG nc s.gh.tr s.logst }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ G s'.outbox ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, HG, Hgapp, #Hgresp, #Hnosnap⟩
  wp_auto
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgHeartbeatResp]
  wp_auto
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_progress_map c tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
  icases ownTrackerC_prvals_dom c tv _ $$ Htrk with ⟨%Hpdom, Htrk⟩
  dsimp only at Hdom Hpdom
  wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
  try wp_auto
  ihave Hphys := Hback $$ Htrkf Htrk
  wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ s.progress
    m.From' _ $$ Hprs with -
  cases Hlk : s.progress !! m.From' with
  | none =>
    -- no `Progress` for the sender
    simp only [Option.getD_none]
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    iapply HΦ $$ %interface.nil %s
    iframe Hphys HG
    ipureintro
    have Hnd : m.From' ∉ domSet s.progress := by
      rw [GMap.elem_of_dom]; rintro ⟨v, hv⟩; rw [Hlk] at hv; cases hv
    refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨Hty, [], s.prvals,
      fun _ h => absurd h List.not_mem_nil, rfl, Or.inl ⟨Or.inr Hnd, ?_⟩⟩))⟩
    simp [sendMsgs]
  | some pr =>
  simp only [Option.getD_some]
  have Hfcfg : m.From' ∈ domSet s.progress := (GMap.elem_of_dom _ _).2 ⟨pr, Hlk⟩
  obtain ⟨p, Hpvs⟩ : ∃ p, s.prvals !! m.From' = some p := by
    rw [← GMap.elem_of_dom, Hpdom, GMap.elem_of_dom]; exact ⟨pr, Hlk⟩
  ihave Hphys := ownRaftPhys_prvals_self c r id s $$ Hphys
  icases ownRaftPhys_pr_at c r id s s.prvals m.From' pr p $$ Hphys %Hlk %Hpvs with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
  iNamed Hpa
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hpv
  wp_if_destruct
  · exact absurd rfl Hnn
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgHeartbeatResp]
  wp_auto
  -- `pr.RecentActive = true; pr.MsgAppFlowPaused = false` (I-R: `active`, 2026-12-13)
  have Habs' := (progressAbs_Some _ _ _).1 Habs
  ihave Hphys := Hpback $$ %{ p with paused := false, active := true } [Hpv Hinfl] %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
  · iapply ownProgress_intro pr _ { p with paused := false, active := true } $$ Hpv Hinfl
    ipureintro
    obtain ⟨H1, H2, H3, H4, H5, H6, -, -, -⟩ := Habs'
    exact (progressAbs_Some _ _ _).2 ⟨H1, H2, H3, H4, H5, H6, rfl, rfl, rfl⟩
  have Hmm1 : prvalsMatch (<[m.From' := { p with paused := false, active := true }]> s.prvals)
      = prvalsMatch s.prvals := prvalsMatch_insert_same _ _ p _ Hpvs rfl
  generalize Hp1 : ({ p with paused := false, active := true } : Progress) = p1 at *
  generalize Hpvs1 : (<[m.From' := p1]> s.prvals : GMap w64 Progress) = pvs1 at *
  have Hpvs1' : pvs1 !! m.From' = some p1 := by rw [← Hpvs1]; exact GMap.lookup_insert_eq _ _ _
  -- `if pr.Match < r.raftLog.lastIndex() || pr.State == StateProbe { r.sendAppend(m.From) }`,
  -- joined
  wp_join iprop(∃ (ms : List Msg) (pvs : GMap w64 Progress),
      "HG" ∷ G ({ sendMsgs s ms with prvals := pvs } : NState).outbox ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvs } ∗
      "%Hms" ∷ ⌜ReplSends id s ms⌝ ∗
      "%Hmm" ∷ ⌜prvalsMatch pvs = prvalsMatch s.prvals⌝ ∗
      "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ "r" ∷ r_ptr ↦ r ∗ "pr" ∷ pr_ptr ↦ pr) at next
    with [Hphys m Hm r pr HG Hgapp] as HR
  · -- (slice 9) the append's gate at the state the call sees (`Progress` values apart: `rfl`)
    ihave Hga : ∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState ({ s with prvals := pvs1 } : NState)) mm ∧
          mm.commit = (toPState ({ s with prvals := pvs1 } : NState)).commit ∧ mm.dst = m.From' ∧
          uint.Z ((prvalsMatch ({ s with prvals := pvs1 } : NState).prvals !! m.From').getD (W64 0)) ≤
            uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗
        G o -∗ HookGateOpt ({ s with prvals := pvs1 } : NState).gh.tr r
          (sendOutGate id { s with prvals := pvs1 } c MsgApp [mm]) (G (o ++ [mm])) $$ [Hgapp]
    · iintro %mm %o %Hmm HG
      iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
        (Hgapp $$ %mm %o %(and4_last (fun h => by simpa only [Hmm1] using h) Hmm) HG)
    ihave HG : G ({ s with prvals := pvs1 } : NState).outbox $$ [HG]
    · iidx HG
    ihave #Hns : NoSnapG (GF := GF) nc ({ s with prvals := pvs1 } : NState).gh.tr
        ({ s with prvals := pvs1 } : NState).logst $$ []
    · iexact Hnosnap
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same c r id _ $$ Hphys with ⟨Hlog, Hlogback⟩
    wp_apply wp_raftLog_lastIndex $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
    ihave Hphys := Hlogback $$ Hlog
    wp_if_destruct
    · -- behind
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_raft_sendAppend c r id _ m.From' G Hself (by exact Hfcfg) (by exact Hlead) (by first | exact Hsf | simp_all) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
        (by exact Hidx) $$ [$Hphys $Hga $HG $Hns] as %ms %pvs ⟨Hphys, %Hms, %Hmm, HG⟩
      wp_join_done
      iexists ms, pvs
      isplitl [HG]
      · iidx HG
      iframe
      ipureintro
      exact ⟨(replSends_prvals id s pvs1 ms).1 Hms, Hmm.trans Hmm1⟩
    icases ownRaftPhysC_pr c r id _ m.From' pr p1 $$ Hphys %Hlk %Hpvs1' with ⟨Hpa, Hpback⟩
    iNamed Hpa
    wp_auto
    ihave Hphys := Hpback $$ [Hpv Hinfl]
    · iapply ownProgress_intro $$ Hpv Hinfl %Habs
    wp_if_destruct
    · -- probing
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_raft_sendAppend c r id _ m.From' G Hself (by exact Hfcfg) (by exact Hlead) (by first | exact Hsf | simp_all) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
        (by exact Hidx) $$ [$Hphys $Hga $HG $Hns] as %ms %pvs ⟨Hphys, %Hms, %Hmm, HG⟩
      wp_join_done
      iexists ms, pvs
      isplitl [HG]
      · iidx HG
      iframe
      ipureintro
      exact ⟨(replSends_prvals id s pvs1 ms).1 Hms, Hmm.trans Hmm1⟩
    ·
      wp_join_done
      iexists [], pvs1
      rw [sendMsgs_nil_prvals]
      isplitl [HG]
      · iidx HG
      iframe
      ipureintro
      exact ⟨fun _ h => absurd h List.not_mem_nil, Hmm1⟩
  iNamed HR
  clear Hidx
  generalize Hs1 : ({ sendMsgs s ms with prvals := pvs } : NState) = s1 at *
  have Hs1rd : s1.rd = s.rd := by rw [← Hs1]; simp [sendMsgs]
  -- `if r.readOnly.option != ReadOnlySafe || len(m.Context) == 0 { return nil }`
  icases ownRaftPhysC_readOnly c r id _ $$ Hphys with ⟨%ro, Hrof, Hro, Hback⟩
  icases ownReadOnly_option _ ro _ $$ Hro with ⟨%o, %Hosafe, Hopt, Hroback⟩
  wp_auto
  ihave Hro := Hroback $$ Hopt
  ihave Hphys := Hback $$ %ro %_ Hrof Hro
  ihave Hphys := ownRaftPhysC_eq c r id _ s1 rfl $$ Hphys
  subst Hosafe
  simp only [_root_.decide_true, Bool.not_true]
  try wp_auto
  wp_apply wp_GetContext.1 ml _ _ _ _ $$ [$Hm] as %cs0 ⟨#Hctx, Hm⟩
  ihave %Hcl := ownSlice_len _ _ _ $$ Hctx
  wp_if_destruct
  · -- no context
    have Hc0 : ctx = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Hcl.1, Hif]; rfl
    iapply HΦ $$ %interface.nil %s1
    iframe Hphys HG
    ipureintro
    exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨Hty, ms, pvs, Hms, Hmm, Or.inl ⟨Or.inl Hc0, Hs1.symm⟩⟩))⟩
  have Hc0 : ctx ≠ [] := by
    rintro rfl; apply Hif; simp only [List.length_nil] at Hcl; ((try clear HcurT); (try clear Htz); word)
  -- `r.readOnly.recvAck(m.From, m.Context)`
  icases ownRaftPhysC_readOnly c r id s1 $$ Hphys with ⟨%ro, Hrof, Hro, Hback⟩
  try wp_auto
  wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
  wp_apply wp_GetContext.1 ml _ _ _ _ $$ [$Hm] as %cs1 ⟨#Hctx1, Hm⟩
  wp_apply wp_readOnly_recvAck _ ro s1.rd.ro m.From' cs1 ctx DFrac.discard $$ [$Hro $Hctx1]
    as ⟨Hro, -⟩
  · ipureintro; exact Hclen
  generalize Hra : readonlyRecvAck s1.rd.ro m.From' ctx = ra at *
  ihave Hphys := Hback $$ %ro %ra Hrof Hro
  -- `rss := r.readOnly.maybeAdvance(r.trk.Voters)`
  icases ownRaftPhysC_readOnly_trk c r id _ $$ Hphys with
    ⟨%tv, %ro2, Htrkf, Htrk, Hrof, Hro, Hback⟩
  icases ownTrackerC_halves c tv _ $$ Htrk with ⟨%vin, %vout, %Harr, %Hcsz, Hv0, Hv1, Htrkback⟩
  have Hbound := recvAck_bound c.voters s1.rd.ro m.From' ctx (by rw [Hs1rd]; exact Hrd.1)
    (by rw [Hs1rd]; exact Hcb)
  rw [Hra] at Hbound
  wp_auto
  wp_apply wp_readOnly_maybeAdvance _ ro2 ra tv.Config'.Voters' vin vout c.incoming c.outgoing
      $$ [$Hro $Hv0 $Hv1]
    as %sl %N ⟨%HN, Hro, Hv0, Hv1, ⟨%ptrs, #Hsl, #Hreqs⟩⟩
  · isplitr
    · ipureintro; exact Harr
    isplitr
    · ipureintro; exact Hcsz
    isplitr
    · ipureintro; intro h; change c.voters = ∅ at h; exact Hvne h
    · ipureintro; exact Hbound
  ihave Htrk := Htrkback $$ Hv0 Hv1
  ihave Hphys := Hback $$ %tv %ro2 %(readonlyAdvance ra N).1 Htrkf Htrk Hrof Hro
  generalize Hqs : (readonlyAdvance ra N).2 = qs at *
  generalize Hs3 : ({ s1 with rd := { s1.rd with ro := (readonlyAdvance ra N).1 } } : NState)
    = s3 at *
  ihave Hphys := ownRaftPhysC_eq c r id _ s3 (by rw [← Hs3]) $$ Hphys
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hreqs
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  -- every confirmed request has entries
  have Hqents : ∀ q ∈ qs, q.ents ≠ [] := by
    intro q Hq
    rw [← Hqs] at Hq
    have Hq' := advance_mem _ _ _ Hq
    rw [← Hra, (recvAck_pending _ _ _).1, Hs1rd] at Hq'
    exact Hrd.2.1 q Hq'
  -- `for _, rs := range rss { ... }`: each confirmed request answered, in order
  ihave IH : iprop(∃ (n : w64) (rv : Loc),
      "HG" ∷ G (readRespondAll id s3 (qs.take (sint.Z n).toNat)).outbox ∗
      "i" ∷ i_ptr ↦ n ∗ "rs" ∷ rs_ptr ↦ rv ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (qs.length : Int)⌝ ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id (readRespondAll id s3 (qs.take (sint.Z n).toNat)))
    $$ [i rs Hphys HG]
  · iexists W64 0, zero_val Loc
    rw [show (sint.Z (W64 0)).toNat = 0 from rfl, List.take_zero]
    isplitl [HG]
    · iapply idx_eq _ ?_ $$ HG
      rw [← Hs3]; rfl
    iframe
    ipureintro
    ((try clear HcurT); (try clear Htz); word)
  wp_for IH
  wp_if_destruct
  · -- one more confirmed request
    have Hlt : (sint.Z n).toNat < qs.length := by ((try clear HcurT); (try clear Htz); word)
    obtain ⟨q, Hq⟩ : ∃ q, qs[(sint.Z n).toNat]? = some q :=
      ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨p, Hp⟩ : ∃ p, ptrs[(sint.Z n).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by rw [Hlen]; exact Hlt)⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len by ((try clear HcurT); (try clear Htz); word)))]
    wp_apply wp_load_slice_index sl (sint.Z n) ptrs DFrac.discard p Hn.1 $$ [Hsl] as -
    · iframe Hsl; ipureintro; exact Hp
    ihave #Hrq := BigSepL2.bigSepL2_lookup (Φ := fun _ p q => ownReadreq (GF := GF) s1.gh.sn.sz p q) Hp Hq
      $$ Hreqs
    iunfold ownReadreq at Hrq
    icases Hrq with ⟨%rv, %mm, %qsn, %qctx, %qrs, #Hrq⟩
    iNamed Hrq
    have Hrvi := Hrv_idx
    obtain ⟨e, es, Hqe⟩ : ∃ e es, q.ents = e :: es := by
      have := Hqents q (List.mem_of_getElem? Hq)
      cases h : q.ents with
      | nil => exact absurd h this
      | cons e es => exact ⟨e, es, rfl⟩
    have Hgh_cur : (readRespondAll id s3 (qs.take (sint.Z n).toNat)).gh.sn.sz = s1.gh.sn.sz := by
      rw [readRespondAll_gh, ← Hs3]
    ihave #Hreqm : msgOwnZ (GF := GF) (readRespondAll id s3 (qs.take (sint.Z n).toNat)).gh.sn.sz
        rv.req' DFrac.discard ⟨mm, e :: es, qsn, qctx, qrs⟩ $$ [Hrv_msg]
    · rw [Hgh_cur, ← Hqe]; iexact Hrv_msg
    have Hgrow := readRespondAll_snoc id s3 qs _ q Hq
    -- (2026-10-29, stage U7) the leader's term, past `0`, for the response's stamp
    have HcurT : (readRespondAll id s3 (qs.take (sint.Z n).toNat)).term ≠ W64 0 := by
      rw [(readRespondAll_fields id s3 _).2.2, ← Hs3, ← Hs1]; simpa [sendMsgs] using Htz
    have HcurTr : (readRespondAll id s3 (qs.take (sint.Z n).toNat)).gh.tr = s.gh.tr := by
      rw [readRespondAll_gh, ← Hs3, ← Hs1]; rfl
    generalize Hcur : readRespondAll id s3 (qs.take (sint.Z n).toNat) = cur at *
    icases (go_etcd_io.raft.v3.readIndexRequest.readIndexRequest_access_load_req p rv
      DFrac.discard).access_strict $$ Hrv with ⟨#Hreq, -⟩
    icases (go_etcd_io.raft.v3.readIndexRequest.readIndexRequest_access_load_index p rv
      DFrac.discard).access_strict $$ Hrv with ⟨#Hidx, -⟩
    wp_apply wp_load_pers _ rv.req' $$ Hreq
    wp_apply wp_raft_responseToReadIndexReq c r id cur rv.req' mm rv.index' e es qsn qctx qrs
        Hrvi.2.2 $$ [$Hphys $Hreqm] as %resp Hpost
    by_cases Hloc : mm.From' = W64 0 ∨ mm.From' = id
    · -- a local request: a `ReadState`
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hloc)]
      icases Hpost with ⟨Hphys, Hresp⟩
      wp_apply wp_GetTo.1 resp _ _ _ _ $$ [$Hresp] as Hresp
      try wp_auto
      have Hstep : readRespond id cur q = addReadState cur rv.index' e.Data' := by
        have Hl : q.src = W64 0 ∨ q.src = id := by rw [← Hrvi.2.1]; exact Hloc
        rw [readRespond, ite_eq_left_of_eq_true _ _ (eq_true Hl)]
        simp only [Hqe, Hrvi.1]
      ihave Hphys : ownRaftPhysCV c c.voters r id
          (readRespondAll id s3 (qs.take (sint.Z (n + W64 1)).toNat)) $$ [Hphys]
      · rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by (try clear HcurT); (try clear Htz); word, Hgrow, Hstep]
        iexact Hphys
      ihave HG : G (readRespondAll id s3 (qs.take (sint.Z (n + W64 1)).toNat)).outbox $$ [HG]
      · rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by (try clear HcurT); (try clear Htz); word, Hgrow, Hstep]
        iidx HG
      wp_for_post
      iframe
      iexists n + W64 1, p
      iframe
      ipureintro
      ((try clear HcurT); (try clear Htz); word)
    · -- a forwarded one: the response
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hloc)]
      icases Hpost with ⟨Hphys, Hresp⟩
      icases msgOwnZ_read _ _ _ $$ Hresp with ⟨Hresp, Hrback⟩
      wp_apply wp_GetTo.1 resp _ _ _ _ $$ [$Hresp] as Hresp
      ihave Hresp := Hrback $$ Hresp
      try rw [show (readIndexRespMsg mm rv.index').To' = mm.From' from rfl]
      try rw [decide_eq_false (fun h => Hloc (Or.inl h))]
      try wp_auto
      wp_apply wp_raft_send c r id cur resp (readIndexRespMsg mm rv.index') (e :: es) none [] []
          [absMsgFrom .readIndexResp (readIndexRespMsg mm rv.index') id cur.term (e :: es) []]
          (G (cur.outbox ++ [absMsgFrom .readIndexResp (readIndexRespMsg mm rv.index') id cur.term (e :: es) []]))
          (Or.inl rfl)
          (Or.inr (Or.inl ⟨.readIndexResp, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl,
            fun h => Hloc (Or.inr h), HcurT, fun h => by simp [readIndexRespMsg, MsgApp] at h, rfl⟩))
          (fun h => by simp [readIndexRespMsg, MsgSnap] at h)
          (fun h => by simp [readIndexRespMsg, MsgApp] at h)
        rfl (fun _ => mtypeOf_send_eq (u := W32 16) rfl) $$ [$Hphys $Hresp HG]
        as ⟨Hphys, HG⟩
      · isplitr
        · iapply tsSrc_ne; exact (fun h => by simp [readIndexRespMsg, MsgSnap] at h)
        -- (slice 9) the response's gate, at no event
        iapply hookGateOpt_congr s.gh.tr _ r none _ _ ?hr1 ?hr2
        case hr1 => exact HcurTr.symm
        case hr2 => rfl
        iapply Hgresp $$ %(absMsgFrom .readIndexResp (readIndexRespMsg mm rv.index') id cur.term (e :: es) [])
          %cur.outbox %rfl HG
      have Hstep : readRespond id cur q =
          sendMsgs cur [absMsgFrom .readIndexResp (readIndexRespMsg mm rv.index') id cur.term
            (e :: es) []] := by
        have Hl : ¬ (q.src = W64 0 ∨ q.src = id) := by rw [← Hrvi.2.1]; exact Hloc
        rw [readRespond, ite_eq_right_of_eq_false _ _ (eq_false Hl), Hqe, ← Hrvi.1, ← Hrvi.2.1]
        rfl
      ihave Hphys : ownRaftPhysCV c c.voters r id
          (readRespondAll id s3 (qs.take (sint.Z (n + W64 1)).toNat)) $$ [Hphys]
      · rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by (try clear HcurT); (try clear Htz); word, Hgrow, Hstep]
        iexact Hphys
      ihave HG : G (readRespondAll id s3 (qs.take (sint.Z (n + W64 1)).toNat)).outbox $$ [HG]
      · rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by (try clear HcurT); (try clear Htz); word, Hgrow, Hstep]
        iidx HG
      wp_for_post
      iframe
      iexists n + W64 1, p
      iframe
      ipureintro
      ((try clear HcurT); (try clear Htz); word)
  · -- all answered
    have Hfull : (sint.Z n).toNat = qs.length := by ((try clear HcurT); (try clear Htz); word)
    rw [Hfull, List.take_length]
    subst Hra Hqs Hs3 Hs1
    iapply HΦ
    iframe Hphys HG
    ipureintro
    exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨Hty, ms, pvs, Hms, Hmm, Or.inr ⟨Hc0, N, HN, rfl⟩⟩))⟩

set_option maxHeartbeats 1600000 in
/-- **`MsgReadIndex`**: pending until an entry of the term is committed, then
`sendMsgReadIndexResponse` (since 2026-10-14, the pinned raft having the single-voter fix,
also at a single voter: the shortcut is in `sendMsgReadIndexResponse`). -/
theorem stepLeader.wp_proofReadindex
    (wp_raft_committedEntryInCurrentTerm :
      raft.committedEntryInCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_sendMsgReadIndexResponse : sendMsgReadIndexResponse.spec (GF := GF) (hG := hG))
        (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc)
    (Hty : m.Type' = MsgReadIndex) (Hlead : s.role = .leader) (Hnz : s.term ≠ W64 0)
    (Hne : ents ≠ [])
    (G : List Msg → IProp GF) :
    -- (Q8 stage 1, slice 8; until then the premise `s.gh.tr = none`) `sendMsgReadIndexResponse`'s
    -- gates
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        -- (out_size C3) at its content: stored (`ownPendRI`, `ownReadreq`) with its size
        "Hm" ∷ msgInC s.gh.sn.sz ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ ∗
        "HG" ∷ G s.outbox ∗
        "Hgresp" ∷ (⌜CfgSingle c id⌝ -∗ ∀ (mm : Msg) (o : List Msg), ⌜mm.ty = .readIndexResp⌝ -∗ G o -∗
          HookGateOpt s.gh.tr r none (G (o ++ [mm]))) ∗
        "#Hgate" ∷ □ (⌜¬ CfgSingle c id⌝ -∗ ∀ (to cm : w64) (o : List Msg), ⌜to ≠ id ∧ to ∈ domSet s.progress⌝ -∗
          ⌜uint.Z cm = min (uint.Z s.logst.committed)
            (uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0)))⌝ -∗ G o -∗
          HookGateOpt s.gh.tr r (sendOutGate id (arriveState id s m ents) c MsgHeartbeat
            [Msg.mkV .heartbeat id to s.term false (W64 0) (W64 0) cm (W64 0) [] []
              (hbCtx (readonlyAdd s.rd.ro (arriveReq s m ents)))])
            (G (o ++ [Msg.mkV .heartbeat id to s.term false (W64 0) (W64 0) cm (W64 0) [] []
              (hbCtx (readonlyAdd s.rd.ro (arriveReq s m ents)))]))) }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ G s'.outbox ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, HG, Hgresp, #Hgate⟩
  wp_auto
  icases msgInC_halfD _ _ _ $$ Hm with ⟨Hm, Hmb⟩
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  ihave Hm := Hmb $$ Hm
  have Hmty : m.Type' ≠ MsgSnap := by simp [Hty, MsgReadIndex, MsgSnap]
  simp only [Hty, MsgReadIndex]
  wp_auto
  -- `r.committedEntryInCurrentTerm()`
  wp_apply wp_raft_committedEntryInCurrentTerm c r id s Hnz $$ [$Hphys] as %b ⟨Hphys, %Hb⟩
  -- (raft v3.7) the request, frozen: kept by pointer in the pending slice, or answered
  imod msgInC_freeze _ _ _ _ Hmty $$ Hm with #Hm
  cases b
  · -- postponed: `r.pendingReadIndexMessages = append(r.pendingReadIndexMessages, m)`
    have Hb' : plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) s.logst.committed
        ≠ some s.term := fun h => absurd (Hb.2 h) (by simp)
    wp_auto
    icases ownRaftPhysC_misc c r id s $$ Hphys with
      ⟨%rsl, %ro, %pr, Hfrs, Hfro, Hfpr, Hmisc, Hmback⟩
    iunfold ownRaftMisc at Hmisc
    iNamed Hmisc
    icases Hpri with ⟨%pls, Hpri, #Hpri_ents⟩
    wp_auto
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    iintro %sl1 ⟨Hsl1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hpri $Hpri_cap $Hsl1] as %pr' ⟨Hpri, Hpri_cap, -⟩
    ihave Hphys := Hmback $$ %rsl %ro %pr' %{ s.rd with pend := s.rd.pend ++ [(m, ents)] }
      Hfrs Hfro Hfpr [HreadStates HreadStates_cap Hro_obj Hpri Hpri_cap]
    · unfold ownRaftMisc
      simp only [named]
      iframe HreadStates HreadStates_cap Hro_obj Hpri_cap
      iexists pls ++ [ml]
      iframe Hpri
      iapply (BigSepL2.bigSepL2_snoc (PROP := IProp GF)).2
      iframe Hpri_ents
      iunfold ownPendRI
      iexists sn, ctx, rs
      iframe Hm
      ipureintro; exact Hmty
    iapply HΦ
    iframe Hphys
    isplitl [HG]
    · iidx HG
    ipureintro
    exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inl ⟨Hb', rfl⟩⟩)))⟩
  · -- `sendMsgReadIndexResponse(r, m)`
    have Hb' := Hb.1 rfl
    wp_auto
    wp_apply wp_sendMsgReadIndexResponse c r id s ml m ents sn ctx rs G Hlead Hnz Hne Hmty
      $$ [$Hphys $Hm $HG $Hgresp $Hgate] as %s' ⟨Hphys, %Hres, HG⟩
    iapply HΦ
    iframe Hphys HG
    ipureintro
    exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inr ⟨Hb', Hres⟩⟩)))⟩

/-- (slice 28c) The run condition at the sender's `Progress` `p` (`AppRespRan`'s). -/
def RanCond (p : Progress) (idx : w64) : Prop :=
  uint.Z p.matched < uint.Z idx ∨ (p.matched = idx ∧ p.state = .probe ∧ p.next = p.matched + W64 1)

theorem progressMaybeUpdate_of_le (p : Progress) (idx : w64) (h : ¬ uint.Z p.matched < uint.Z idx) :
    progressMaybeUpdate p idx = p := by
  unfold progressMaybeUpdate; rw [if_neg h]

theorem prstateW64_eq_probe {st : PRState} (h : prstateW64 st = W64 0) : st = .probe := by
  cases st <;> first | rfl | (exfalso; revert h; decide)

theorem ranCond_iff_probe (p : Progress) (idx : w64) (hlt : ¬ uint.Z p.matched < uint.Z idx)
    (hm : p.matched = idx) (hs : p.state = .probe) {b : Bool}
    (hb : (decide (p.next = p.matched + W64 1) = true) ↔ b = true) : b = true ↔ RanCond p idx := by
  unfold RanCond
  rw [← hb]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => .inr ⟨hm, hs, h⟩, fun h => h.elim (fun h => absurd h hlt) (fun h => h.2.2)⟩

theorem ranCond_false (p : Progress) (idx : w64) (hlt : ¬ uint.Z p.matched < uint.Z idx)
    (h : p.matched = idx → p.state = .probe → p.next = p.matched + W64 1 → False) :
    (false = true ↔ RanCond p idx) := by
  unfold RanCond
  simp only [Bool.false_eq_true, false_iff, not_or]
  exact ⟨hlt, fun ⟨a, b, c⟩ => h a b c⟩

theorem maybeCommitOut_prvals {c : CfgM} {s : NState} {pvs pvs' : GMap w64 Progress} {b : Bool} {N : w64}
    (h : maybeCommitOut c { s with prvals := pvs } b N) (hm : prvalsMatch pvs' = prvalsMatch pvs) :
    maybeCommitOut c { s with prvals := pvs' } b N := by
  have he : pvsMatchAt pvs' = pvsMatchAt pvs := by
    funext v
    have := congrArg (fun g => g !! v) hm
    simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap] at this
    simp only [pvsMatchAt, pvsAcked]
    exact congrArg (fun o => Option.getD o (W64 0)) this
  unfold maybeCommitOut at h ⊢
  simp only at h ⊢
  rw [he]; exact h

theorem appRespRan_of_ranCond (s : NState) (src idx : w64) (p : Progress) (hp : s.prvals !! src = some p) :
    AppRespRan s src idx ↔ RanCond p idx := by
  unfold AppRespRan RanCond
  constructor
  · rintro ⟨p', hp', h⟩; rw [hp] at hp'; cases hp'; exact h
  · intro h; exact ⟨p, hp, h⟩

/-- (2026-11-30, T2 stage 2: F2) `MaybeUpdate(n)` keeps `PrAk`: at `n = 0` it changes nothing, any other
acceptance is recorded. -/
private theorem prAk_maybeUpdate {c : Int} {s : NState} {v : w64} {p : Progress} {n : w64}
    (H : PrAk c s v p) (Hr : n ≠ W64 0 → (s.gh.ak !! (v, s.term)).isSome) :
    PrAk c s v (progressMaybeUpdate p n) := by
  by_cases h0 : n = W64 0
  · subst h0
    have : ¬ uint.Z p.matched < uint.Z (W64 0) := by have := uint_Z_nonneg p.matched; word
    unfold progressMaybeUpdate; rw [if_neg this]; exact H
  · exact .inl (Hr h0)

set_option maxHeartbeats 1600000 in
/-- **`MsgAppResp`** (2026-11-10, Q8 stage 1 slice 9; until then the premise `s.gh.tr = none`):
rejected, `sendAppend`'s gate at `s`, `G` to `G`; accepted, `maybeCommit`'s per-outcome gate (`G` to
`Gc b N`, at the raised `Match` values), then the release's, the `MsgApp`s' and the `MsgTimeoutNow`'s
at `commitAt s b N`, `Gc b N` to `Gc b N`. `Gc b N` back when `maybeCommit` ran, `G` otherwise. -/
theorem stepLeader.wp_proofAppresp
    (wp_raft_sendAppend : raft.sendAppend.spec (GF := GF) (hG := hG))
    (wp_raft_maybeSendAppend : raft.maybeSendAppend.spec (GF := GF) (hG := hG))
    (wp_raft_bcastAppend : raft.bcastAppend.spec (GF := GF) (hG := hG))
    (wp_raft_maybeCommit : raft.maybeCommit.spec (GF := GF) (hG := hG))
    (wp_releasePendingReadIndexMessages :
      releasePendingReadIndexMessages.spec (GF := GF) (hG := hG))
    (wp_Progress_MaybeUpdate : tracker.Progress.MaybeUpdate.spec (GF := GF) (hG := hG))
    (wp_Progress_MaybeDecrTo : tracker.Progress.MaybeDecrTo.spec (GF := GF) (hG := hG))
    (wp_Progress_BecomeProbe : tracker.Progress.BecomeProbe.spec (GF := GF) (hG := hG))
    (wp_Progress_BecomeReplicate :
      tracker.Progress.BecomeReplicate.spec (GF := GF) (hG := hG))
    (wp_Progress_CanBumpCommit : tracker.Progress.CanBumpCommit.spec (GF := GF) (hG := hG))
    (wp_Inflights_FreeLE : tracker.Inflights.FreeLE.spec (GF := GF) (hG := hG))
    (wp_raftLog_findConflictByTerm : raftLog.findConflictByTerm.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_raftLog_firstIndex : raftLog.firstIndex.spec (GF := GF) (hG := hG))
    (wp_raft_sendTimeoutNow : raft.sendTimeoutNow.spec (GF := GF) (hG := hG))
        (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (wp_GetReject : raftpb.Message.GetReject.spec (GF := GF) (hG := hG))
    (wp_GetIndex : raftpb.Message.GetIndex.spec (GF := GF) (hG := hG))
    (wp_GetRejectHint : raftpb.Message.GetRejectHint.spec (GF := GF) (hG := hG))
    (wp_GetLogTerm : raftpb.Message.GetLogTerm.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (Hty : m.Type' = MsgAppResp) (Hlead : s.role = .leader) (Hsf : s.stepfn = stepFuncOf .leader)
    (Hfrom0 : m.From' ≠ W64 0) (Hself : m.Reject' = true → m.From' ≠ id) (Hnz : s.term ≠ W64 0)
    -- (2026-11-12, trace-check implementation step 3, the design's §3.6 physical half, S3) no
    -- transfer in progress at a traced node: the `MsgTimeoutNow` branch (`From == leadTransferee`,
    -- `From ≠ 0`) is not taken there
    (Hltr : s.gh.tr ≠ none → s.lt = W64 0)
    (Hrdp : ∀ p ∈ s.rd.pend, p.2 ≠ [])
    -- (stage R8a) an accepted acknowledgement is within the log (`MaybeUpdate` keeps `PrvalsOk`)
    (Hidx : m.Reject' = false → uint.Z m.Index' ≤ uint.Z (logLast s.logst))
    (Hrj : m.Type' = MsgAppResp → m.Reject' = true → s.gh.ns = true →
      2 ≤ uint.Z m.Index' ∧ 1 ≤ uint.Z m.RejectHint' ∧ uint.Z m.RejectHint' ≤ uint.Z m.Index' ∧
      (∀ t0, plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (W64 1) = some t0 →
        uint.Z t0 ≤ 1))
    -- (antithesis parity B1, option (b)) the transferee recorded (`NGhost.xt`) when it acknowledges the
    -- last index: `sendTimeoutNow`'s
    (Hxta : m.Reject' = false → m.From' = s.lt → m.Index' = logLast s.logst →
      (s.gh.xt !! (m.From', s.term)).isSome)
    -- (2026-11-30, T2 stage 2: F2) `stepLeader.spec`'s premise: a rejection, or an acceptance of a
    -- non-zero index, from another node is recorded in `NGhost.ak`
    (HrecA : m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) →
      (s.gh.ak !! (m.From', s.term)).isSome)
    -- (2026-12-13, W02 `hBF` stage 3) the sender recorded unless the node itself (`PeRec`)
    (Hpe : m.From' ≠ id → (s.gh.pe !! m.From').isSome = true)
    (ents : List EntryM) (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool)
    (G : List Msg → IProp GF) (Gc : Bool → w64 → List Msg → IProp GF)
    {nc : Bool} (HiG : IdxFreeN nc s.gh.tr G) (HiC : ∀ b N, IdxFreeN nc s.gh.tr (Gc b N)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        "HG" ∷ G s.outbox ∗
        "Hgrej" ∷ (⌜m.Reject' = true⌝ -∗ ∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState s) mm ∧
            mm.commit = s.logst.committed ∧ mm.dst = m.From' ∧
            uint.Z ((prvalsMatch s.prvals !! m.From').getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
          HookGateOpt s.gh.tr r (sendOutGate id s c MsgApp [mm]) (G (o ++ [mm]))) ∗
        "Hgcommit" ∷ (⌜m.Type' = MsgAppResp ∧ m.Reject' = false⌝ -∗ ⌜AppRespRan s m.From' m.Index'⌝ -∗
          ∀ (pvs : GMap w64 Progress) (b : Bool) (N : w64),
          ⌜prvalsMatch pvs = appRespMatch s m.From' m.Index'⌝ -∗
          ⌜maybeCommitOut c { s with prvals := pvs } b N⌝ -∗ £ 1 -∗ G s.outbox -∗
          HookGate s.gh.tr r (NodeEvOf rsmCommit id (commitAt s b N) c) (Gc b N s.outbox)) ∗
        "#Hgrlresp" ∷ □ (⌜m.Type' = MsgAppResp ∧ m.Reject' = false⌝ -∗ ∀ (N : w64) (mm : Msg) (o : List Msg),
          ⌜CfgSingle c id⌝ -∗ ⌜mm.ty = .readIndexResp⌝ -∗
          Gc true N o -∗ HookGateOpt s.gh.tr r none (Gc true N (o ++ [mm]))) ∗
        "#Hgrlhb" ∷ □ (⌜m.Type' = MsgAppResp ∧ m.Reject' = false⌝ -∗ ⌜¬ CfgSingle c id⌝ -∗
          ∀ (N : w64) (k : Nat) (to cm : w64) (o : List Msg), ⌜0 < k ∧ k ≤ s.rd.pend.length⌝ -∗
          ⌜to ≠ id ∧ to ∈ domSet s.progress⌝ -∗
          ⌜uint.Z cm = min (uint.Z N)
            (uint.Z ((appRespMatch s m.From' m.Index' !! to).getD (W64 0)))⌝ -∗ Gc true N o -∗
          HookGateOpt s.gh.tr r (sendOutGate id (commitAt s true N) c MsgHeartbeat
            [Msg.mkV .heartbeat id to s.term false (W64 0) (W64 0) cm (W64 0) [] []
              (hbCtx (readonlyRelease s.rd.ro id N (s.rd.pend.take k)))])
            (Gc true N (o ++ [Msg.mkV .heartbeat id to s.term false (W64 0) (W64 0) cm (W64 0) [] []
              (hbCtx (readonlyRelease s.rd.ro id N (s.rd.pend.take k)))]))) ∗
        "#Hgaapp" ∷ □ (⌜m.Type' = MsgAppResp ∧ m.Reject' = false⌝ -∗
          ∀ (b : Bool) (N to : w64) (mm : Msg) (o : List Msg), ⌜to ≠ id ∧ to ∈ domSet s.progress⌝ -∗
          ⌜AppOk id (toPState (commitAt s b N)) mm ∧ mm.commit = (commitAt s b N).logst.committed ∧
            mm.dst = to ∧ uint.Z ((appRespMatch s m.From' m.Index' !! to).getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ Gc b N o -∗
          HookGateOpt s.gh.tr r (sendOutGate id (commitAt s b N) c MsgApp [mm]) (Gc b N (o ++ [mm]))) ∗
        "#Hgatnow" ∷ □ (⌜m.Type' = MsgAppResp ∧ m.Reject' = false⌝ -∗ ∀ (b : Bool) (N : w64) (o : List Msg),
          Gc b N o -∗ HookGateOpt s.gh.tr r none (Gc b N o)) ∗
        "#Hnosnap" ∷ NoSnapG nc s.gh.tr s.logst }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗
        ((∃ (b : Bool) (N : w64), ⌜m.Reject' = false ∧
            ∃ pvs : GMap w64 Progress, prvalsMatch pvs = appRespMatch s m.From' m.Index' ∧
              maybeCommitOut c { s with prvals := pvs } b N⌝ ∗ Gc b N s'.outbox) ∨
          -- (2026-11-11, slice 30c, plan Q30 (a)) `G` only when `maybeCommit` did not run
          (⌜¬ (m.Reject' = false ∧ AppRespRan s m.From' m.Index')⌝ ∗ G s'.outbox)) ∗
        ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ }} := by
  wp_start as ⟨Hphys, Hm, HG, Hgrej, Hgcommit, #Hgrlresp, #Hgrlhb, #Hgaapp, #Hgatnow, #Hnosnap⟩
  wp_auto
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgAppResp]
  wp_auto
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_progress_map c tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
  icases ownTrackerC_prvals_dom c tv _ $$ Htrk with ⟨%Hpdom, Htrk⟩
  dsimp only at Hdom Hpdom
  wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
  try wp_auto
  ihave Hphys := Hback $$ Htrkf Htrk
  wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ s.progress
    m.From' _ $$ Hprs with -
  cases Hlk : s.progress !! m.From' with
  | none =>
    -- no `Progress` for the sender
    simp only [Option.getD_none]
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    iapply HΦ $$ %interface.nil %s
    iframe Hphys
    isplitl [HG]
    · iright; iframe HG; ipureintro
      rintro ⟨-, p, hp, -⟩
      have : m.From' ∈ domSet s.progress := by rw [← Hpdom, GMap.elem_of_dom]; exact ⟨p, hp⟩
      rw [GMap.elem_of_dom] at this; obtain ⟨v, hv⟩ := this; rw [Hlk] at hv; cases hv
    ipureintro
    refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inl ⟨?_, rfl⟩⟩))))⟩
    rw [GMap.elem_of_dom]; rintro ⟨v, hv⟩; rw [Hlk] at hv; cases hv
  | some pr =>
  simp only [Option.getD_some]
  have Hfcfg : m.From' ∈ domSet s.progress := (GMap.elem_of_dom _ _).2 ⟨pr, Hlk⟩
  have Hfdom : m.From' ∈ domSet s.progress := by rw [GMap.elem_of_dom]; exact ⟨pr, Hlk⟩
  obtain ⟨p, Hpvs⟩ : ∃ p, s.prvals !! m.From' = some p := by
    rw [← GMap.elem_of_dom, Hpdom, GMap.elem_of_dom]; exact ⟨pr, Hlk⟩
  ihave Hphys := ownRaftPhys_prvals_self c r id s $$ Hphys
  icases ownRaftPhys_pr_at c r id s s.prvals m.From' pr p $$ Hphys %Hlk %Hpvs with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
  iNamed Hpa
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hpv
  wp_if_destruct
  · exact absurd rfl Hnn
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgAppResp]
  wp_auto
  -- `pr.RecentActive = true` (I-R: `active`, 2026-12-13)
  have Habs' := (progressAbs_Some _ _ _).1 Habs
  ihave Hphys := Hpback $$ %({ p with active := true }) [Hpv Hinfl] %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
  · iapply ownProgress_intro pr _ ({ p with active := true }) $$ Hpv Hinfl
    ipureintro
    obtain ⟨H1, H2, H3, H4, H5, H6, H8, -, -⟩ := Habs'
    exact (progressAbs_Some _ _ _).2 ⟨H1, H2, H3, H4, H5, H6, H8, rfl, rfl⟩
  have Hmm1 : prvalsMatch (<[m.From' := ({ p with active := true })]> s.prvals)
      = prvalsMatch s.prvals := prvalsMatch_insert_same _ _ p ({ p with active := true }) Hpvs rfl
  generalize Hpvs1 : (<[m.From' := ({ p with active := true })]> s.prvals : GMap w64 Progress) = pvs1 at *
  have Hpvs1' : pvs1 !! m.From' = some ({ p with active := true }) := by rw [← Hpvs1]; exact GMap.lookup_insert_eq _ _ _
  wp_apply wp_GetReject.1 ml _ _ _ _ $$ [$Hm] as Hm
  cases Hrej : m.Reject'
  · -- accepted
    wp_auto
    -- `pr.MaybeUpdate(m.Index) || (pr.Match == m.Index && pr.State == StateProbe)`: its
    -- value does not matter to the postcondition, only that `pr` is left at
    -- `MaybeUpdate`'s value
    icases ownRaftPhys_pr_at c r id s pvs1 m.From' pr ({ p with active := true }) $$ Hphys %Hlk %Hpvs1' with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
    -- (raft37-goose-lean-a1, D21 M3) the shortcut only when the probe is at the acked index:
    -- `pr.Match == m.Index && pr.State == StateProbe && pr.Next == pr.Match+1`; its value is
    -- `true` only when `MaybeUpdate` raised `Match` or the probe was at `Match + 1`
    wp_join (Q := fun v => iprop(∃ cb : Bool, ⌜v = #cb⌝ ∗
        ⌜cb = true → uint.Z p.matched < uint.Z m.Index' ∨
          (progressMaybeUpdate ({ p with active := true }) m.Index').next = (progressMaybeUpdate ({ p with active := true }) m.Index').matched + W64 1⌝ ∗
        -- (slice 28c) exactly the run condition
        ⌜cb = true ↔ RanCond ({ p with active := true }) m.Index'⌝ ∗
        ownProgress pr (progressMaybeUpdate ({ p with active := true }) m.Index') ∗
        "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ "pr" ∷ pr_ptr ↦ pr)) at (If _ (Val #true) _) with [Hpa m Hm pr]
    · wp_apply wp_GetIndex.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_Progress_MaybeUpdate $$ [$Hpa] as Hpa
      iNamed Hpa
      have HabsU := (progressAbs_Some _ _ _).1 Habs
      wp_if_destruct
      · iexists true
        iframe
        isplitr
        · ipureintro; rfl
        isplitr
        · ipureintro; intro _; left; exact Hif
        isplitr
        · ipureintro; exact ⟨fun _ => .inl Hif, fun _ => rfl⟩
        iapply ownProgress_intro $$ Hpv Hinfl %Habs
      try wp_auto
      wp_apply wp_GetIndex.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_if_destruct
      · try wp_auto
        wp_if_destruct
        · try wp_auto
          iexists _
          iframe
          isplitr
          · ipureintro; rfl
          isplitr
          · ipureintro
            intro h
            right
            rw [← HabsU.2.2.2.1, ← HabsU.2.2.1]
            exact of_decide_eq_true h
          isplitr
          · rename_i Hnlt Hmeq
            ipureintro
            have Hpu := progressMaybeUpdate_of_le ({ p with active := true }) m.Index' Hnlt
            exact ranCond_iff_probe ({ p with active := true }) m.Index' Hnlt (by rw [← Hpu, ← HabsU.2.2.1]; exact Hmeq)
              (by rw [← Hpu]; exact prstateW64_eq_probe (HabsU.2.1.symm.trans Hif))
              (by rw [HabsU.2.2.2.1, HabsU.2.2.1, Hpu])
          iapply ownProgress_intro $$ Hpv Hinfl %Habs
        · iexists false
          iframe
          isplitr
          · ipureintro; rfl
          isplitr
          · ipureintro; intro h; cases h
          isplitr
          · rename_i Hnlt Hmeq
            ipureintro
            exact ranCond_false ({ p with active := true }) m.Index' Hnlt (fun _ hs _ => Hif (by
              rw [HabsU.2.1, progressMaybeUpdate_of_le ({ p with active := true }) m.Index' Hnlt, hs]; rfl))
          iapply ownProgress_intro $$ Hpv Hinfl %Habs
      · iexists false
        iframe
        isplitr
        · ipureintro; rfl
        isplitr
        · ipureintro; intro h; cases h
        isplitr
        · rename_i Hnlt
          ipureintro
          exact ranCond_false ({ p with active := true }) m.Index' Hnlt (fun hm _ _ => Hif (by
            rw [HabsU.2.2.1, progressMaybeUpdate_of_le ({ p with active := true }) m.Index' Hnlt, hm]))
        iapply ownProgress_intro $$ Hpv Hinfl %Habs
    iintro ⟨%cb, %Hv, %Hcb, %Hcb2, Hpa, m, Hm, pr⟩
    subst Hv
    -- (2026-10-20) `prok`'s last alternative, directly: its first ones fail slowly here (9s)
    ihave Hphys := Hpback $$ %(progressMaybeUpdate ({ p with active := true }) m.Index') Hpa %(by first | rfl | simp)
      %(by intro Hl; exact (Hok Hl).maybeUpdate Hnw (Hidx Hrej))
      %(fun Hl Hf Hne => prAk_maybeUpdate (Hak Hl Hf Hne) (fun h => HrecA Hne (.inr h))) %(by pract)
    have Hx : prvalsMatch s.prvals !! m.From' = some p.matched := by
      simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap, Hpvs]; rfl
    have Hmm2 : prvalsMatch (<[m.From' := progressMaybeUpdate ({ p with active := true }) m.Index']> pvs1) =
        <[m.From' := if uint.Z p.matched < uint.Z m.Index' then m.Index' else p.matched]>
          (prvalsMatch s.prvals) := by
      have Hpm : (progressMaybeUpdate ({ p with active := true }) m.Index').matched =
          if uint.Z p.matched < uint.Z m.Index' then m.Index' else p.matched := by
        unfold progressMaybeUpdate
        split <;> rfl
      rw [← Hmm1, ← Hpm]
      simp only [prvalsMatch, GMap.fmap_eq]
      exact GMap.fmap_insert _ _ _ _
    generalize Hp2 : progressMaybeUpdate ({ p with active := true }) m.Index' = p2 at *
    generalize Hpvs2 : (<[m.From' := p2]> pvs1 : GMap w64 Progress) = pvs2 at *
    have Hpvs2' : pvs2 !! m.From' = some p2 := by rw [← Hpvs2]; exact GMap.lookup_insert_eq _ _ _
    cases cb
    · -- nothing to do
      wp_auto
      iapply HΦ $$ %interface.nil %{ s with prvals := pvs2 }
      iframe Hphys
      isplitl [HG]
      · iright; isplitr
        · ipureintro
          exact fun hr => absurd (Hcb2.2 ((appRespRan_of_ranCond s _ _ p Hpvs).1 hr.2)) (by decide)
        iidx HG
      ipureintro
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inr (Or.inr ⟨Hfdom, Hrej,
        p.matched, pvs2, s.logst.committed, [], [], Hx, Hmm2, Or.inl rfl,
        fun hr => absurd (Hcb2.2 ((appRespRan_of_ranCond s _ _ p Hpvs).1 hr)) (by decide), fun _ => rfl,
        fun _ h => absurd h List.not_mem_nil, ?_⟩)⟩))))⟩
      simp only [↓reduceIte, _root_.true_and]
      cases s; simp [sendMsgs]
    -- (slice 28c) `maybeCommit` runs: the run condition, and a later credit for `"Hgcommit"`
    have Hran : AppRespRan s m.From' m.Index' := (appRespRan_of_ranCond s _ _ p Hpvs).2 (Hcb2.1 rfl)
    wp_pure_lc Hlc
    wp_auto
    -- the `switch` on `pr.State`, joined: `Match` does not move
    iNamed m
    iNamed pr
    wp_join iprop(∃ (p3 : Progress),
        "Hphys" ∷ ownRaftPhysCV c c.voters r id { s with prvals := <[m.From' := p3]> pvs2 } ∗
        "%Hm3" ∷ ⌜p3.matched = p2.matched⌝ ∗
        "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ "r" ∷ r_ptr ↦ r ∗ "pr" ∷ pr_ptr ↦ pr) at next
      with [Hphys m Hm r pr] as HJ
    · icases ownRaftPhys_pr_at c r id s pvs2 m.From' pr p2 $$ Hphys %Hlk %Hpvs2'
        with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
      iNamed Hpa
      have Habs2 := (progressAbs_Some _ _ _).1 Habs
      have Hst := Habs2.2.1
      have Hm := Habs2.2.2.1
      wp_auto
      rw [Hst]
      cases Hst2 : p2.state <;> simp only [prstateW64]
      · -- `StateProbe`: `BecomeReplicate`, of a peer whose `Match` is at least `1` in the
        -- no-snapshot mode: raised past `0`, or the probe at `Match + 1 ≥ 2`
        wp_auto
        ihave Hpa := ownProgress_intro pr _ p2 $$ Hpv Hinfl %Habs
        wp_apply wp_Progress_BecomeReplicate $$ [$Hpa] as Hpa
        ihave Hphys := Hpback $$ %(progressBecomeReplicate p2) Hpa %(by first | rfl | simp)
          %(fun Hl => (Hok Hl).becomeReplicate Hnw (fun hns => by
            have Hlo := ((Hok Hl).2 hns).1
            have Hmle := (Hok Hl).1.2.2.1
            have Hnw' := Hnw.logLast
            rcases Hcb rfl with Hlt | Hnx
            · rw [← Hp2]; unfold progressMaybeUpdate; rw [if_pos Hlt]; simp only; word
            · rw [Hnx] at Hlo; word))
          %(fun Hl Hf Hne => by
            rcases Hcb rfl with Hlt | Hnx
            · exact .inl (HrecA Hne (.inr (fun h0 => by rw [h0] at Hlt; have := uint_Z_nonneg p.matched; word)))
            · exact (Hak Hl Hf Hne).becomeReplicate_eq Hnx) %(by pract)
        wp_join_done
        iexists progressBecomeReplicate p2
        iframe
        ipureintro; rfl
      · -- `StateReplicate`: `pr.Inflights.FreeLE(m.Index)`
        wp_auto
        simp only [Hst, Hst2, prstateW64]
        wp_auto
        simp only [Hst, Hst2, prstateW64]
        try wp_auto
        wp_apply wp_GetIndex.1 ml _ _ _ _ $$ [$Hm] as Hm
        wp_apply wp_Inflights_FreeLE $$ [$Hinfl] as %i' ⟨Hinfl, -⟩
        have Habs3 : progressAbs pv i' = some { p2 with infl := i' } := by
          obtain ⟨A1, A2, A3, A4, A5, A6, A8, -, A9⟩ := Habs2
          exact (progressAbs_Some _ _ _).2 ⟨A1, A2, A3, A4, A5, A6, A8, rfl, A9⟩
        ihave Hpa := ownProgress_intro pr pv { p2 with infl := i' } $$ Hpv Hinfl %Habs3
        ihave Hphys := Hpback $$ %{ p2 with infl := i' } Hpa %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
        wp_join_done
        iexists { p2 with infl := i' }
        iframe
        ipureintro; rfl
      · -- `StateSnapshot`: `pr.Match + 1 >= r.raftLog.firstIndex()`
        wp_auto
        simp only [Hst, Hst2, prstateW64]
        wp_auto
        rw [Hm]
        ihave Hpa := ownProgress_intro pr _ p2 $$ Hpv Hinfl %Habs
        ihave Hphys := Hpback $$ %p2 Hpa %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
        ihave Hphys := ownRaftPhys_ins_id c r id s pvs2 m.From' p2 Hpvs2' $$ Hphys
        wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
        icases ownRaftPhysC_log_same c r id _ $$ Hphys with ⟨Hlog, Hlogback⟩
        wp_apply wp_raftLog_firstIndex _ _ 0 $$ [$Hlog] as %fi ⟨Hlog, -⟩
        · iapply storPast_zero
        ihave Hphys := Hlogback $$ Hlog
        wp_if_destruct
        · -- back from needing a snapshot: `BecomeProbe`, `BecomeReplicate`
          wp_apply raft.wp_load_idC $$ Hphys as Hphys
          wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
          wp_raft_logC
          icases ownRaftPhys_pr_at c r id s pvs2 m.From' pr p2 $$ Hphys %Hlk %Hpvs2'
            with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
          wp_apply wp_Progress_BecomeProbe $$ [$Hpa] as Hpa
          wp_apply wp_Progress_BecomeReplicate $$ [$Hpa] as Hpa
          ihave Hphys := Hpback $$ %(progressBecomeReplicate (progressBecomeProbe p2)) Hpa %(by first | rfl | simp)
            %(fun Hl => ((Hok Hl).becomeProbe Hnw (fun hns => absurd Hst2 ((Hok Hl).2 hns).2.2)).becomeReplicate
              Hnw (fun hns => absurd Hst2 ((Hok Hl).2 hns).2.2))
            %(fun Hl Hf Hne => (Hak Hl Hf Hne).of_snapshot Hst2 _) %(by pract)
          wp_join_done
          iexists progressBecomeReplicate (progressBecomeProbe p2)
          iframe
          ipureintro; rfl
        · -- `pr.State == StateReplicate`: no, `StateSnapshot`
          icases ownRaftPhys_pr_at c r id s pvs2 m.From' pr p2 $$ Hphys %Hlk %Hpvs2'
            with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
          iNamed Hpa
          have Hst' := ((progressAbs_Some _ _ _).1 Habs).2.1
          wp_auto
          simp only [Hst', Hst2, prstateW64]
          wp_auto
          ihave Hpa := ownProgress_intro pr _ p2 $$ Hpv Hinfl %Habs
          ihave Hphys := Hpback $$ %p2 Hpa %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
          wp_join_done
          iexists p2
          iframe
          ipureintro; rfl
    iNamed HJ
    have Hmm3 : prvalsMatch (<[m.From' := p3]> pvs2) = prvalsMatch pvs2 :=
      prvalsMatch_insert_same _ _ p2 _ Hpvs2' Hm3
    generalize Hpvs3 : (<[m.From' := p3]> pvs2 : GMap w64 Progress) = pvs3 at *
    have Hpvs3' : pvs3 !! m.From' = some p3 := by rw [← Hpvs3]; exact GMap.lookup_insert_eq _ _ _
    -- (slice 9) the raised `Match` values, as the gates name them
    have HmA : prvalsMatch pvs3 = appRespMatch s m.From' m.Index' :=
      Hmm3.trans (Hmm2.trans (appRespMatch_of_some s _ _ _ Hx).symm)
    wp_auto
    -- `if r.maybeCommit() { releasePendingReadIndexMessages(r); r.bcastAppend() } else if
    --   r.id != m.From && pr.CanBumpCommit(r.raftLog.committed) { r.sendAppend(m.From) }`,
    -- joined: `s2` is the state the release leaves (the committed one, if nothing is
    -- committed), `hb` its heartbeats
    wp_join iprop(∃ (n : w64) (s2 : NState) (hb ms : List Msg) (pvs4 : GMap w64 Progress)
        (bc : Bool) (Nc : w64),
        "HGc" ∷ Gc bc Nc ({ sendMsgs (sendMsgs s2 hb) ms with prvals := pvs4 } : NState).outbox ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id { sendMsgs (sendMsgs s2 hb) ms with prvals := pvs4 } ∗
        "%Hn" ∷ ⌜n = s.logst.committed ∨ CommitOkC c (toPState { s with prvals := pvs3 }) n⌝ ∗
        "%Hs2" ∷ ⌜if n = s.logst.committed then
                    hb = [] ∧ s2 = { s with logst := { s.logst with committed := n } }
                  else
                    (¬ CfgSingle c id ∧
                     ReleaseHbs id { s with logst := { s.logst with committed := n },
                                            prvals := pvs3 } hb ∧
                     s2 = releasedState id { s with logst := { s.logst with committed := n } }) ∨
                    (CfgSingle c id ∧ hb = [] ∧
                     s2 = readRespondAll id
                       { s with logst := { s.logst with committed := n },
                                rd := { s.rd with pend := [] } }
                       (pendReqs { s with logst := { s.logst with committed := n } }))⌝ ∗
        "%Hms" ∷ ⌜ReplSends id { s with logst := { s.logst with committed := n } } ms⌝ ∗
        "%Hmm4" ∷ ⌜prvalsMatch pvs4 = prvalsMatch pvs3⌝ ∗
        "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ "r" ∷ r_ptr ↦ r ∗ "pr" ∷ pr_ptr ↦ pr ∗
        -- (slice 9) the commit's outcome and the gate's resource
        "%HbN" ∷ ⌜n = (commitAt s bc Nc).logst.committed⌝ ∗
        "%Hout" ∷ ⌜maybeCommitOut c { s with prvals := pvs3 } bc Nc⌝) at next
      with [Hphys m Hm r pr HG Hgcommit Hlc] as HJ
    · wp_apply wp_raft_maybeCommit c r id { s with prvals := pvs3 } (fun b N => Gc b N s.outbox) Hlead $$ [$Hphys HG Hgcommit Hlc]
        as %b %N ⟨%Hout, Hphys, %HN, HGc⟩
      · iintro %b %N %Hout
        iapply hookGate_congr _ _ r _ _ (Gc b N s.outbox) (by rfl) (by cases b <;> rfl) $$
          (Hgcommit $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %Hran %pvs3 %b %N %HmA %Hout Hlc HG)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · -- not committed: `r.id != m.From && pr.CanBumpCommit(r.raftLog.committed)`
        wp_auto
        wp_apply raft.wp_load_idC $$ Hphys as Hphys
        wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
        by_cases Hsame : id = m.From'
        · -- the leader's own acknowledgement
          simp only [eq_true Hsame, _root_.decide_true]
          wp_auto
          wp_join_done
          iexists s.logst.committed, { s with logst := { s.logst with committed := s.logst.committed } },
            [], [], pvs3, false, N
          ihave Hphys := ownRaftPhysC_eq c r id _
            { sendMsgs (sendMsgs { s with logst := { s.logst with committed := s.logst.committed } }
                [] ) [] with prvals := pvs3 } (by simp [sendMsgs]) $$ Hphys
          isplitl [HGc]
          · iidx HGc
          iframe
          ipureintro
          exact ⟨Or.inl rfl, by simp, fun _ h => absurd h List.not_mem_nil, rfl, rfl, Hout⟩
        · simp only [Hsame, decide_false, Bool.not_false]
          wp_auto
          wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
          icases ownRaftPhysC_log_same c r id _ $$ Hphys with ⟨Hlog, Hlogback⟩
          icases ownRaftLog_struct _ _ $$ Hlog with ⟨%lv, Hl, -, Hlb⟩
          wp_auto
          ihave Hlog := Hlb $$ Hl
          ihave Hphys := Hlogback $$ Hlog
          icases ownRaftPhys_pr_at c r id s pvs3 m.From' pr p3 $$ Hphys %Hlk %Hpvs3'
            with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
          wp_apply wp_Progress_CanBumpCommit $$ [$Hpa] as Hpa
          ihave Hphys := Hpback $$ %p3 Hpa %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
          ihave Hphys := ownRaftPhys_ins_id c r id s pvs3 m.From' p3 Hpvs3' $$ Hphys
          cases Hcb : progressCanBumpCommit p3 lv.committed'
          · wp_auto
            wp_join_done
            iexists s.logst.committed,
              { s with logst := { s.logst with committed := s.logst.committed } }, [], [], pvs3, false, N
            ihave Hphys := ownRaftPhysC_eq c r id _
              { sendMsgs (sendMsgs { s with logst := { s.logst with committed := s.logst.committed } }
                  []) [] with prvals := pvs3 } (by simp [sendMsgs]) $$ Hphys
            isplitl [HGc]
            · iidx HGc
            iframe
            ipureintro
            exact ⟨Or.inl rfl, by simp, fun _ h => absurd h List.not_mem_nil, rfl, rfl, Hout⟩
          · wp_auto
            wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
            ihave HGc : Gc false N ({ s with prvals := pvs3 } : NState).outbox $$ [HGc]
            · iidx HGc
            wp_apply wp_raft_sendAppend c r id { s with prvals := pvs3 } m.From' (Gc false N) (Ne.symm Hsame) (by exact Hfcfg)
              (by exact Hlead) (by first | exact Hsf | simp_all) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
              (HiC false N) $$ [$Hphys $HGc]
              as %ms %pvs4 ⟨Hphys, %Hms, %Hmm4, HGc⟩
            · isplitr
              · iintro %mm %o %Hmm HG
                iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
                  (Hgaapp $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %false %N %m.From' %mm %o %(And.intro (Ne.symm Hsame) Hfcfg)
                    %(and4_last (fun h => by simpa only [HmA] using h) Hmm) HG)
              iexact Hnosnap
            wp_join_done
            iexists s.logst.committed,
              { s with logst := { s.logst with committed := s.logst.committed } }, [], ms, pvs4, false, N
            ihave Hphys := ownRaftPhysC_eq c r id _
              { sendMsgs (sendMsgs { s with logst := { s.logst with committed := s.logst.committed } }
                  []) ms with prvals := pvs4 } (by simp [sendMsgs]) $$ Hphys
            isplitl [HGc]
            · iidx HGc
            iframe
            ipureintro
            refine ⟨Or.inl rfl, by simp, ?_, Hmm4, rfl, Hout⟩
            have := (replSends_prvals id s pvs3 ms).1 Hms
            simpa using this
      · -- committed (an entry of the leader's term): the pending read-index requests are
        -- released, then `bcastAppend`
        have HcN := HN rfl
        have HNne : N ≠ s.logst.committed := by
          intro h; have := HcN.1; rw [h] at this; simp [toPState] at this
        wp_auto
        ihave HGc : Gc true N ({ s with prvals := pvs3, logst := { s.logst with committed := N } } : NState).outbox $$ [HGc]
        · iidx HGc
        wp_apply wp_releasePendingReadIndexMessages c r id
            { s with prvals := pvs3, logst := { s.logst with committed := N } } (Gc true N) Hlead Hnz
            (fun _ => HcN.2.2.1) Hrdp $$ [$Hphys $HGc]
          as %sR ⟨Hphys, %HR, HGc⟩
        · -- (slice 9) the release's gates, at the committed state
          isplitr
          · imodintro
            iintro %Hsg %mm %o %Hmt HG
            iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
              (Hgrlresp $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %N %mm %o %Hsg %Hmt HG)
          · imodintro
            iintro %Hns %k %to %cm %o %Hk %Hto %Hcm HG
            iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
              (Hgrlhb $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %Hns %N %k %to %cm %o %Hk %Hto
                %(by rw [← HmA]; exact Hcm) HG)
        rcases HR with ⟨Hsg, rfl⟩ | ⟨Hns, hb, pvsR, rfl, Hhb, HmmR⟩
        · -- (2026-10-14) the leader is the single voter: each answered at once
          have Hf := readRespondAll_fields id
            { s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } }
            (pendReqs { s with logst := { s.logst with committed := N } })
          have Hpv := readRespondAll_prvals id
            { s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } }
            pvs3 (pendReqs { s with logst := { s.logst with committed := N } })
          ihave Hphys := ownRaftPhysC_eq c r id _
            { readRespondAll id
                { s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } }
                (pendReqs { s with logst := { s.logst with committed := N } }) with
              prvals := pvs3 }
            (by rw [← Hpv]; rfl) $$ Hphys
          ihave HGc : Gc true N ({ readRespondAll id
                { s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } }
                (pendReqs { s with logst := { s.logst with committed := N } }) with
              prvals := pvs3 } : NState).outbox $$ [HGc]
          · iapply idx_eq _ ?_ $$ HGc
            exact congrArg NState.outbox Hpv
          wp_apply wp_raft_bcastAppend c r id _ (Gc true N) (by exact Hf.2.1.trans Hlead)
            (by
              obtain ⟨o, rd', h⟩ := readRespondAll_eq id
                ({ s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } } : NState)
                (pendReqs { s with logst := { s.logst with committed := N } })
              show ({ readRespondAll id _ _ with prvals := pvs3 } : NState).stepfn = _
              rw [h]; exact Hsf) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
            (by first | exact HiC true N | (rw [readRespondAll_gh]; exact HiC true N) | (show IdxFreeN nc (readRespondAll _ _ _).gh.tr _; rw [readRespondAll_gh]; exact HiC true N)) $$ [$Hphys $HGc]
            as %ms %pvs4 ⟨Hphys, %Hms, %Hmm4, HGc⟩
          · -- (slice 9) the `MsgApp`s' gate, at the committed state (the responses apart)
            obtain ⟨o, rd', Hrr⟩ := readRespondAll_eq id
              ({ s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } } : NState)
              (pendReqs { s with logst := { s.logst with committed := N } })
            rw [Hrr]
            isplitr
            · imodintro
              iintro %to %mm %o %Hto %Hmm HG
              iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
                (Hgaapp $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %true %N %to %mm %o %Hto
                %(and4_last (fun h => by simpa only [HmA] using h) Hmm) HG)
            isplitr; · ipureintro; trivial
            iapply noSnapG_logst nc _ _ _ _ (by rfl) (by rfl) (by rfl) $$ Hnosnap
          wp_join_done
          iexists N, readRespondAll id
            { s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } }
            (pendReqs { s with logst := { s.logst with committed := N } }), [], ms, pvs4, true, N
          ihave Hphys := ownRaftPhysC_eq c r id _
            { sendMsgs (sendMsgs (readRespondAll id
                { s with logst := { s.logst with committed := N }, rd := { s.rd with pend := [] } }
                (pendReqs { s with logst := { s.logst with committed := N } })) []) ms with
              prvals := pvs4 }
            (by simp [sendMsgs]) $$ Hphys
          isplitl [HGc]
          · iidx HGc
          iframe
          ipureintro
          refine ⟨Or.inr HcN, ?_, fun m' hm => replACS_proper _ _ _ _ ?_ ?_ ?_ ?_ ?_ (Hms m' hm) ?_,
            Hmm4, rfl, Hout⟩
          · simp only [HNne, ↓reduceIte]
            first
              | exact Or.inr ⟨Hsg, rfl, rfl⟩
              | exact Or.inr ⟨Hsg, rfl, trivial⟩
              | exact Or.inr ⟨Hsg, trivial, trivial⟩
          all_goals first | rfl | (rw [readRespondAll_progress]) | (rw [readRespondAll_gh]) | simp only [toPState, Hf.1, Hf.2.2]
        wp_apply wp_raft_bcastAppend c r id _ (Gc true N) (by exact Hlead) (by first | exact Hsf | simp_all) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
          (by first | exact HiC true N | (simp only [sendMsgs, releasedState]; exact HiC true N)) $$ [$Hphys $HGc]
          as %ms %pvs4 ⟨Hphys, %Hms, %Hmm4, HGc⟩
        · isplitr
          · imodintro
            iintro %to %mm %o %Hto %Hmm HG
            iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
              (Hgaapp $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %true %N %to %mm %o %Hto
                %(and4_last (fun h => by simpa only [HmmR, HmA] using h) Hmm) HG)
          isplitr; · ipureintro; trivial
          iapply noSnapG_logst nc _ _ _ _ (by rfl) (by rfl) (by rfl) $$ Hnosnap
        wp_join_done
        iexists N, releasedState id { s with logst := { s.logst with committed := N } }, hb, ms,
          pvs4, true, N
        ihave Hphys := ownRaftPhysC_eq c r id _
          { sendMsgs (sendMsgs (releasedState id { s with logst := { s.logst with committed := N } })
              hb) ms with prvals := pvs4 }
          (by simp [sendMsgs, releasedState]) $$ Hphys
        isplitl [HGc]
        · iapply idx_eq _ ?_ $$ HGc
          simp [sendMsgs, releasedState]
        iframe
        ipureintro
        refine ⟨Or.inr HcN, ?_, fun m' hm => replACS_proper _ _ _ _ rfl rfl rfl rfl rfl (Hms m' hm) rfl,
          Hmm4.trans HmmR, rfl, Hout⟩
        simp only [HNne, ↓reduceIte]
        first
          | exact Or.inl ⟨Hns, Hhb, rfl⟩
          | exact Or.inl ⟨Hns, Hhb, trivial⟩
    iNamed HJ
    have Hs2f : s2.progress = s.progress ∧ s2.term = s.term ∧
        s2.logst = { s.logst with committed := n } ∧ s2.role = s.role ∧ s2.gh = s.gh ∧
        s2.vote = s.vote := by
      split at Hs2
      · obtain ⟨-, rfl⟩ := Hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases Hs2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨o, rd', h⟩ := readRespondAll_eq id
            ({ s with logst := { s.logst with committed := n }, rd := { s.rd with pend := [] } } : NState)
            (pendReqs { s with logst := { s.logst with committed := n } })
          rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- (2026-11-12, implementation step 3) the transferee kept
    have Hs2lt : s2.lt = s.lt := by
      split at Hs2
      · obtain ⟨-, rfl⟩ := Hs2; rfl
      · rcases Hs2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · rfl
        · obtain ⟨o, rd', h⟩ := readRespondAll_eq id
            ({ s with logst := { s.logst with committed := n }, rd := { s.rd with pend := [] } } : NState)
            (pendReqs { s with logst := { s.logst with committed := n } })
          rw [h]
    -- (#66 T2 phase 4b) the step function kept
    have Hs2sf : s2.stepfn = s.stepfn := by
      split at Hs2
      · obtain ⟨-, rfl⟩ := Hs2; rfl
      · rcases Hs2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · rfl
        · obtain ⟨o, rd', h⟩ := readRespondAll_eq id
            ({ s with logst := { s.logst with committed := n }, rd := { s.rd with pend := [] } } : NState)
            (pendReqs { s with logst := { s.logst with committed := n } })
          rw [h]
    have Hs2p : s2.progress = s.progress := Hs2f.1
    have Hs2r : s2.role = s.role := Hs2f.2.2.2.1
    have Hs2gh : s2.gh = s.gh := Hs2f.2.2.2.2.1
    -- (slice 9) `s2`'s header is the commit outcome's
    have HhdT : s2.term = (commitAt s bc Nc).term := by rw [Hs2f.2.1]; cases bc <;> rfl
    have HhdV : s2.vote = (commitAt s bc Nc).vote := by rw [Hs2f.2.2.2.2.2]; cases bc <;> rfl
    have HhdL : s2.logst = (commitAt s bc Nc).logst := by
      rw [Hs2f.2.2.1, HbN]; cases bc <;> rfl
    have HhdR : s2.role = (commitAt s bc Nc).role := by rw [Hs2r]; cases bc <;> rfl
    generalize Hsc : ({ s with logst := { s.logst with committed := n } } : NState) = sc at *
    have Hs2l : s2.term = sc.term ∧ s2.logst = sc.logst := by
      rw [← Hsc]; exact ⟨Hs2f.2.1, Hs2f.2.2.1⟩
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    -- `if r.id != m.From { for r.maybeSendAppend(m.From, false) {} }`, joined
    wp_join iprop(∃ (ms' : List Msg) (pvs5 : GMap w64 Progress),
        "HGc" ∷ Gc bc Nc ({ sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 } : NState).outbox ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id { sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 } ∗
        "%Hms'" ∷ ⌜ReplSends id sc ms'⌝ ∗
        "%Hmm5" ∷ ⌜prvalsMatch pvs5 = prvalsMatch pvs4⌝ ∗
        "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ "r" ∷ r_ptr ↦ r) at next
      with [Hphys m Hm r HGc] as HJ
    · by_cases Hsame : id = m.From'
      · simp only [eq_true Hsame, _root_.decide_true]
        wp_auto
        wp_join_done
        iexists [], pvs4
        rw [List.append_nil]
        iframe
        ipureintro
        exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
      simp only [Hsame, decide_false, Bool.not_false]
      wp_auto
      ihave IH : iprop(∃ (ms' : List Msg) (pvs5 : GMap w64 Progress),
          "HGc" ∷ Gc bc Nc ({ sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 } : NState).outbox ∗
          "Hphys" ∷ ownRaftPhysCV c c.voters r id
            { sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 } ∗
          "%Hms'" ∷ ⌜ReplSends id sc ms'⌝ ∗
          "%Hmm5" ∷ ⌜prvalsMatch pvs5 = prvalsMatch pvs4⌝ ∗
          "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ "r" ∷ r_ptr ↦ r)
          $$ [Hphys m Hm r HGc]
      · iexists [], pvs4
        rw [List.append_nil]
        iframe
        ipureintro
        exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
      wp_for IH
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_raft_maybeSendAppend c r id _ m.From' false (Gc bc Nc) (Ne.symm Hsame)
          (by show m.From' ∈ domSet s2.progress; rw [Hs2p]; exact Hfcfg)
          (by show s2.role = .leader; rw [Hs2r]; exact Hlead) (by show s2.stepfn = _; rw [Hs2sf]; exact Hsf) (by show s2.term ≠ W64 0; rw [Hs2f.2.1]; exact Hnz)
          (by show IdxFreeN nc s2.gh.tr (Gc bc Nc); rw [Hs2gh]; exact HiC bc Nc) $$ [$Hphys $HGc]
        as %b %ms'' %pvs'' ⟨Hphys, %Hms'', %Hmm'', HGc⟩
      · -- (slice 9) the `MsgApp`'s gate, at the commit outcome's state (`s2`'s header)
        isplitr
        · iintro %mm %o %Hmm HG
          have Hmm' : AppOk id (toPState (commitAt s bc Nc)) mm ∧
              mm.commit = (commitAt s bc Nc).logst.committed ∧ mm.dst = m.From' ∧
              uint.Z ((appRespMatch s m.From' m.Index' !! m.From').getD (W64 0)) ≤ uint.Z mm.index ∧
                mm.rejecthint = W64 0 :=
            ⟨(appOk_hdr id _ _ mm HhdT HhdL).1 Hmm.1,
              by rw [Hmm.2.1]; exact congrArg LogState.committed HhdL, Hmm.2.2.1,
              by have h := Hmm.2.2.2.1; simp only at h; rwa [Hmm5, Hmm4, HmA] at h, Hmm.2.2.2.2⟩
          iapply hookGateOpt_congr _ _ r _ _ _ ?hg1 ?hg2
          case hg1 => exact (congrArg NGhost.tr Hs2gh).symm
          case hg2 => exact (sendOutGate_hdr id _ _ c MsgApp [mm] HhdT HhdV HhdL HhdR).symm
          iapply Hgaapp $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %bc %Nc %m.From' %mm %o %(And.intro (Ne.symm Hsame) Hfcfg) %Hmm' HG
        isplitr; · ipureintro; trivial
        iapply noSnapG_logst nc s.gh.tr _ s.logst _ ?t1 ?t2 ?t3
        case t1 => exact (congrArg NGhost.tr Hs2gh).symm
        case t2 => show s.logst.prev = s2.logst.prev; rw [Hs2f.2.2.1]
        case t3 => show s.logst.storage = s2.logst.storage; rw [Hs2f.2.2.1]
        iexact Hnosnap
      have Hms3 : ReplSends id sc (ms' ++ ms'') :=
        replSends_app _ _ _ _ Hms' (by
          intro m' hm
          refine replACS_proper _ _ _ _ ?_ ?_ ?_ ?_ ?_ (Hms'' m' hm) ?_
          · exact Hs2l.1.symm
          · exact congrArg LogState.prev Hs2l.2.symm
          · exact congrArg (fun l => l.sents ++ l.uents) Hs2l.2.symm
          · exact congrArg LogState.committed Hs2l.2.symm
          · rw [← Hsc]; exact Hs2p.symm
          · rw [← Hsc]; simp only [sendMsgs]; rw [Hs2f.2.2.2.2.1])
      ihave Hphys := ownRaftPhysC_eq c r id _
        { sendMsgs (sendMsgs s2 hb) (ms ++ (ms' ++ ms'')) with prvals := pvs'' }
        (by simp [sendMsgs, List.append_assoc]) $$ Hphys
      cases b
      · simp only [if_decide_bool_eq_true, if_decide_bool_eq_false, if_decide_eq, if_decide_true_eq_false, if_decide_false_eq_true, _root_.decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]
        isplitr
        · itrivial
        iexists ms' ++ ms'', pvs''
        isplitl [HGc]
        · iidx HGc
        iframe
        ipureintro
        exact ⟨Hms3, Hmm''.trans Hmm5⟩
      · simp only [if_decide_bool_eq_true, if_decide_bool_eq_false, if_decide_eq, if_decide_true_eq_false, if_decide_false_eq_true, _root_.decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]
        wp_auto
        wp_for_post
        iframe
        iexists ms' ++ ms'', pvs''
        isplitl [HGc]
        · iidx HGc
        iframe
        ipureintro
        exact ⟨Hms3, Hmm''.trans Hmm5⟩
    iNamed HJ
    wp_auto
    -- (2026-10-13) `if m.From == r.leadTransferee && pr.Match == r.raftLog.lastIndex()`: a
    -- transferee that caught up gets its `MsgTimeoutNow`, which the model does not see
    have Hs2p : s2.progress = s.progress := Hs2f.1
    obtain ⟨p5, Hp5⟩ : ∃ p5, pvs5 !! m.From' = some p5 := by
      have H5 : prvalsMatch pvs5 !! m.From' ≠ none := by
        rw [Hmm5, Hmm4, Hmm3, Hmm2, GMap.lookup_insert_eq]; simp
      simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap] at H5
      cases h : pvs5 !! m.From' with
      | none => rw [h] at H5; exact absurd rfl H5
      | some p5 => exact ⟨p5, rfl⟩
    wp_join at next with [Hphys m Hm r pr HGc]
    · wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply raft.wp_load_leadTransfereeC $$ Hphys as Hphys
      by_cases Hft : m.From' = ({ sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 } : NState).lt
      · rw [decide_eq_true Hft]
        wp_auto
        icases ownRaftPhysC_lt_ne c r id _ $$ Hphys with ⟨%Hltid, Hphys⟩
        have Hfid : m.From' ≠ id := by rw [Hft]; exact Hltid
        icases ownRaftPhysC_pr c r id _ m.From' pr p5 $$ Hphys
          %(by show (sendMsgs s2 hb).progress !! m.From' = some pr
               simp only [sendMsgs]; rw [Hs2p]; exact Hlk) %Hp5 with ⟨Hpa, Hpback⟩
        iNamed Hpa
        wp_auto
        ihave Hphys := Hpback $$ [Hpv Hinfl]
        · iapply ownProgress_intro $$ Hpv Hinfl %Habs
        wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
        icases ownRaftPhysC_log_same c r id _ $$ Hphys with ⟨Hlog, Hlogback⟩
        wp_apply wp_raftLog_lastIndex $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
        ihave Hphys := Hlogback $$ Hlog
        wp_if_destruct
        · wp_apply raft.wp_load_idC $$ Hphys as Hphys
          wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
          wp_raft_logC
          wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
          -- (2026-11-24, #33 S4) a transferee: a transfer request was stepped
          icases ownRaftPhysC_xs_of_lt c r id _ $$ Hphys with ⟨%Hxsl, Hphys⟩
          -- (antithesis parity B1, option (b)) the transferee recorded (`Hxta`): its `Match`, which
          -- the response set to its index (`Hran`), is the last index
          have Hmi : m.Index' = logLast s.logst := by
            have h1 : prvalsMatch pvs5 !! m.From' = some p5.matched := by
              simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap, Hp5]; rfl
            rw [Hmm5, Hmm4, HmA, appRespMatch_ran_self s _ _ Hran] at h1
            have hl := logLast_eq_of_Z _ _ Hli
            have hlg : logLast s2.logst = logLast s.logst := by rw [Hs2f.2.2.1]; rfl
            rw [Option.some.inj h1, ← ((progressAbs_Some _ _ _).1 Habs).2.2.1]
            exact hl.trans hlg
          have Hxtt : (s2.gh.xt !! (m.From', s2.term)).isSome := by
            rw [Hs2gh, Hs2f.2.1]
            exact Hxta Hrej (by rw [Hft]; show s2.lt = s.lt; exact Hs2lt) Hmi
          wp_apply wp_raft_sendTimeoutNow c r id _ m.From'
              (Gc bc Nc ({ sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 } : NState).outbox)
              Hfid (by show s2.term ≠ W64 0; rw [Hs2f.2.1]; exact Hnz)
              (by
                -- (implementation step 3) a traced node has no transferee, and `From ≠ 0`
                show s2.gh.tr = none
                rw [Hs2gh]
                apply Classical.byContradiction
                intro htr
                have hlt := Hltr htr
                have : m.From' = s.lt := by rw [Hft]; show s2.lt = s.lt; exact Hs2lt
                exact Hfrom0 (this.trans hlt)) (Hxsl (fun h => Hfrom0 (Hft.trans h))) Hxtt $$ [$Hphys HGc] as ⟨Hphys, HGc⟩
          · -- (slice 9) at no event
            iapply hookGateOpt_congr s.gh.tr _ r none none _ ?hg1 rfl
            case hg1 => exact (congrArg NGhost.tr Hs2gh).symm
            iapply Hgatnow $$ %(And.intro (by first | trivial | exact Hty) (by first | trivial | rfl | exact Hrej)) %bc %Nc
              %(({ sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 } : NState).outbox) HGc
          wp_join_done
        · wp_join_done
      · rw [decide_eq_false Hft]
        wp_auto
        wp_join_done
    iapply HΦ $$ %interface.nil %{ sendMsgs (sendMsgs s2 hb) (ms ++ ms') with prvals := pvs5 }
    iframe Hphys
    isplitl [HGc]
    · ileft
      iexists bc, Nc
      iframe HGc
      ipureintro
      exact ⟨rfl, pvs3, HmA, Hout⟩
    ipureintro
    have Hts : toPState { s with prvals := pvs5 } = toPState { s with prvals := pvs3 } := by
      simp only [toPState, Hmm5, Hmm4]
    subst Hsc
    refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inr (Or.inr ⟨Hfdom, Hrej,
      p.matched, pvs5, n, hb, ms ++ ms', Hx, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩))))⟩
    · rw [Hmm5, Hmm4, Hmm3, Hmm2]
    · rw [Hts]; exact Hn
    · intro _; exact ⟨bc, Nc, maybeCommitOut_prvals Hout (Hmm5.trans Hmm4), HbN⟩
    · intro h; exact absurd Hran h
    · exact replSends_app _ _ _ _ Hms Hms'
    · by_cases Hceq : n = s.logst.committed
      · simp only [Hceq, ↓reduceIte] at Hs2 ⊢
        obtain ⟨rfl, rfl⟩ := Hs2
        exact ⟨rfl, by simp [sendMsgs]⟩
      · simp only [Hceq, ↓reduceIte] at Hs2 ⊢
        rcases Hs2 with ⟨Hns, Hhb, rfl⟩ | ⟨Hsg, rfl, rfl⟩
        · refine Or.inl ⟨Hns, fun m' hm => ⟨?_, (Hhb m' hm).2⟩, rfl⟩
          have Hts' : toPState { s with logst := { s.logst with committed := n }, prvals := pvs5 } =
              toPState { s with logst := { s.logst with committed := n }, prvals := pvs3 } := by
            simp only [toPState, Hmm5, Hmm4]
          rw [Hts']; exact (Hhb m' hm).1
        · refine Or.inr ⟨Hsg, rfl, ?_⟩
          simp [sendMsgs]
  · -- rejected
    have Hself := Hself Hrej
    ispecialize Hgrej $$ %rfl
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetRejectHint.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_GetLogTerm.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_GetIndex.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    wp_apply wp_GetRejectHint.1 ml _ _ _ _ $$ [$Hm] as Hm
    try wp_auto
    wp_apply wp_GetLogTerm.1 ml _ _ _ _ $$ [$Hm] as Hm
    -- `nextProbeIdx`, from `findConflictByTerm` when `m.LogTerm > 0`
    -- (D21 M3) in the no-snapshot mode the probe index is at least `1` and at most the rejected
    -- index: the rejection's hint is (`isMessage`'s clause, `Hrj`), and the walk from it stops at
    -- or above `1`, the leader's term at `1` being at most `1`, below `LogTerm`
    wp_join iprop(∃ (np : w64),
        "nextProbeIdx" ∷ nextProbeIdx_ptr ↦ np ∗
        "%Hnp" ∷ ⌜s.gh.ns = true → 1 ≤ uint.Z np ∧ uint.Z np ≤ uint.Z m.Index'⌝ ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id { s with prvals := pvs1 } ∗
        "m" ∷ m_ptr ↦ ml ∗ "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗ "r" ∷ r_ptr ↦ r) with [nextProbeIdx Hphys m Hm r] as HR
    · wp_apply wp_GetRejectHint.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_GetLogTerm.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
      icases ownRaftPhysC_log_same c r id _ $$ Hphys with ⟨Hlog, Hlogback⟩
      wp_apply wp_raftLog_findConflictByTerm $$ [$Hlog] as %i' %t' ⟨Hlog, %Hi'⟩
      ihave Hphys := Hlogback $$ Hlog
      wp_join_done
      iexists _
      iframe
      ipureintro
      intro hns
      obtain ⟨h1, h2, h3, h4⟩ := Hrj Hty Hrej hns
      refine ⟨Hi'.2.2 h2 (fun t0 ht => by have := h4 t0 ht; word), by have := Hi'.1; omega⟩
    · iexists _
      iframe
      ipureintro
      intro hns
      obtain ⟨h1, h2, h3, h4⟩ := Hrj Hty Hrej hns
      exact ⟨h2, h3⟩
    iNamed HR
    wp_auto
    -- `pr.MaybeDecrTo(m.Index, nextProbeIdx)`
    icases ownRaftPhys_pr_at c r id s pvs1 m.From' pr ({ p with active := true }) $$ Hphys %Hlk %Hpvs1' with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
    wp_apply wp_GetIndex.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_Progress_MaybeDecrTo $$ [$Hpa] as Hpa
    ihave Hphys := Hpback $$ %(progressMaybeDecrTo ({ p with active := true }) m.Index' np).2 Hpa %(by first | rfl | simp)
      %(fun Hl => (Hok Hl).maybeDecrTo Hnw (fun hns =>
        ⟨(Hrj Hty Hrej hns).1, (Hnp hns).1, (Hnp hns).2⟩))
      %(fun _ _ Hne => .inl (HrecA Hne (.inl Hrej))) %(by pract)
    have Hmm2 : prvalsMatch (<[m.From' := (progressMaybeDecrTo ({ p with active := true }) m.Index' np).2]> pvs1)
        = prvalsMatch s.prvals := by
      rw [← Hmm1]; exact prvalsMatch_insert_same _ _ ({ p with active := true }) _ Hpvs1' (decrTo_match _ _ _)
    generalize Hp2 : (progressMaybeDecrTo ({ p with active := true }) m.Index' np) = dp at *
    obtain ⟨b, p2⟩ := dp
    generalize Hpvs2 : (<[m.From' := p2]> pvs1 : GMap w64 Progress) = pvs2 at *
    have Hpvs2' : pvs2 !! m.From' = some p2 := by rw [← Hpvs2]; exact GMap.lookup_insert_eq _ _ _
    cases b
    · -- nothing to resend
      wp_auto
      iapply HΦ $$ %interface.nil %{ s with prvals := pvs2 }
      iframe Hphys
      isplitl [HG]
      · iright; isplitr
        · ipureintro; rintro ⟨h, -⟩; first | cases h | (rw [Hrej] at h; cases h)
        iidx HG
      ipureintro
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inr (Or.inl ⟨Hfdom, Hrej, [], pvs2, ?_,
        fun _ h => absurd h List.not_mem_nil, Hmm2⟩)⟩))))⟩
      rw [sendMsgs_nil_prvals]
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_raft_logC
    -- `if pr.State == StateReplicate { pr.BecomeProbe() }`
    icases ownRaftPhys_pr_at c r id s pvs2 m.From' pr p2 $$ Hphys %Hlk %Hpvs2' with ⟨%Hok, %Hnw, %cf, %Hak, Hpa, Hpback⟩
    iNamed Hpa
    have Hst2 := ((progressAbs_Some _ _ _).1 Habs).2.1
    wp_auto
    rw [Hst2]
    ihave Hpa := ownProgress_intro pr _ p2 $$ Hpv Hinfl %Habs
    by_cases Hrep : p2.state = .replicate
    · rw [Hrep]
      wp_auto
      wp_apply wp_Progress_BecomeProbe $$ [$Hpa] as Hpa
      ihave Hphys := Hpback $$ %(progressBecomeProbe p2) Hpa %(by first | rfl | simp)
        %(fun Hl => (Hok Hl).becomeProbe Hnw (fun _ => Hrep))
        %(fun _ _ Hne => .inl (HrecA Hne (.inl Hrej))) %(by pract)
      have HM3 : (progressBecomeProbe p2).matched = p2.matched := rfl
      generalize Hpvs3 : (<[m.From' := progressBecomeProbe p2]> pvs2 : GMap w64 Progress) = pvs3
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_raft_sendAppend c r id _ m.From' G Hself (by exact Hfcfg) (by exact Hlead) (by first | exact Hsf | simp_all) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
        (by exact HiG) $$ [$Hphys $HG Hgrej] as %ms %pvs ⟨Hphys, %Hms, %Hmm, HG⟩
      · isplitl [Hgrej]
        · iintro %mm %o %Hmm HG
          iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
            (Hgrej $$ %mm %o %(and4_last (fun h => by
              simp only at h; rwa [← Hpvs3, prvalsMatch_insert_same _ _ p2 _ Hpvs2' HM3, Hmm2] at h) Hmm) HG)
        isplitr; · ipureintro; trivial
        iexact Hnosnap
      ihave Hphys := ownRaftPhysC_eq c r id _ { sendMsgs s ms with prvals := pvs }
        (by simp [sendMsgs]) $$ Hphys
      iapply HΦ $$ %interface.nil %{ sendMsgs s ms with prvals := pvs }
      iframe Hphys
      isplitl [HG]
      · iright; isplitr
        · ipureintro; rintro ⟨h, -⟩; first | cases h | (rw [Hrej] at h; cases h)
        iidx HG
      ipureintro
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inr (Or.inl ⟨Hfdom, Hrej, ms, pvs, rfl,
        (replSends_prvals id s _ ms).1 Hms, ?_⟩)⟩))))⟩
      rw [Hmm, ← Hmm2, ← Hpvs3]
      exact prvalsMatch_insert_same _ _ p2 _ Hpvs2' HM3
    · have Hne : prstateW64 p2.state ≠ W64 1 := prstateW64_ne_replicate Hrep
      simp only [show (prstateW64 p2.state = W64 1) = False from eq_false Hne, decide_false]
      wp_auto
      ihave Hphys := Hpback $$ %p2 Hpa %(by first | rfl | simp) %(by prok) %(by prak) %(by pract)
      have HM3 : p2.matched = p2.matched := rfl
      generalize Hpvs3 : (<[m.From' := p2]> pvs2 : GMap w64 Progress) = pvs3
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_raft_sendAppend c r id _ m.From' G Hself (by exact Hfcfg) (by exact Hlead) (by first | exact Hsf | simp_all) (by first | exact Htz | exact Hnz | simpa using Htz | simpa using Hnz | simp_all)
        (by exact HiG) $$ [$Hphys $HG Hgrej] as %ms %pvs ⟨Hphys, %Hms, %Hmm, HG⟩
      · isplitl [Hgrej]
        · iintro %mm %o %Hmm HG
          iapply hookGateOpt_congr _ _ r _ _ _ (by rfl) (by rfl) $$
            (Hgrej $$ %mm %o %(and4_last (fun h => by
              simp only at h; rwa [← Hpvs3, prvalsMatch_insert_same _ _ p2 _ Hpvs2' HM3, Hmm2] at h) Hmm) HG)
        isplitr; · ipureintro; trivial
        iexact Hnosnap
      ihave Hphys := ownRaftPhysC_eq c r id _ { sendMsgs s ms with prvals := pvs }
        (by simp [sendMsgs]) $$ Hphys
      iapply HΦ $$ %interface.nil %{ sendMsgs s ms with prvals := pvs }
      iframe Hphys
      isplitl [HG]
      · iright; isplitr
        · ipureintro; rintro ⟨h, -⟩; first | cases h | (rw [Hrej] at h; cases h)
        iidx HG
      ipureintro
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hty, Or.inr (Or.inl ⟨Hfdom, Hrej, ms, pvs, rfl,
        (replSends_prvals id s _ ms).1 Hms, ?_⟩)⟩))))⟩
      rw [Hmm, ← Hmm2, ← Hpvs3]
      exact prvalsMatch_insert_same _ _ p2 _ Hpvs2' HM3


end proof

end EtcdGrove
end Perennial
