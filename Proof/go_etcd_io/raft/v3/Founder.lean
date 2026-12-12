/- Lean-first. G10/F4 (#92). Local founder checks for I-R, I-W and I-N. -/
module

public import Proof.go_etcd_io.raft.v3.InvRawnode
public import Proof.go_etcd_io.raft.v3.Protocol.EnterCutLag

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.Founder

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
variable [GooseExts]

/-- I-R. At a dynamic leader, a voter in the ghost configuration is tracked
even when restart allowed a boot-pending prefix before the election. -/
theorem tracked_of_leader [GooseSemantics] [GooseInterp] [GoGlobalContext] {γ : RaftNames} {rs : RNState} {gc : CCState} {cf : CfgM} {s : NState}
    (ht : RNTie γ rs gc cf s) (hd : rs.mode.isDyn = true) (hr : s.role = .leader)
    (hc : CfgInv gc) {v : w64} (hv : v ∈ gc.cfg.incoming) :
    rs.bpend = false ∧ v ∈ rs.cfg.prs := by
  have hn : s.role ≠ .follower := by rw [hr]; decide
  have hb := ht.bpend_of_nonfol hd hn
  refine ⟨hb, ?_⟩
  rw [← (ht hd).2.1 hb]
  exact hc.1 v (.inl hv)

/-- I-R. At the actual Changer.applyOne branch, an AddNode of an
already tracked voter uses the copy/update branch, including promotion. -/
theorem add_tracked (c : CCState) (cc : ConfChangeSingleM)
    (hn : cc.NodeId' ≠ W64 0) (ha : cc.Type' = W32 0) (ht : cc.NodeId' ∈ c.prs) :
    applyOne cc c = some
      { cfg := { c.cfg with incoming := <[cc.NodeId' := ()]> c.cfg.incoming,
                             learners := GMap.delete cc.NodeId' c.cfg.learners,
                             learnersNext := GMap.delete cc.NodeId' c.cfg.learnersNext },
        prs := <[cc.NodeId' := false]> c.prs } := by
  unfold applyOne makeVoterM
  simp only [ite_eq_right hn, ite_eq_left ha, ite_eq_left ht]

/-- I-R. The rejected-change marker and update operation leave the tracker alone. -/
theorem no_change (c : CCState) (cc : ConfChangeSingleM)
    (h : cc.NodeId' = W64 0 ∨ cc.Type' = W32 2) :
    applyOne cc c = some c := by
  rcases h with h | h
  · simp [applyOne, h]
  · simp [applyOne, h]

/-- I-R. The Progress copy in ownNewPr changes only IsLearner. -/
theorem copy_preserves_pause (pv : tracker.Progress) (learner : Bool) (i : Inflights)
    {p : Progress} (hp : progressAbs pv i = some p) :
    progressAbs {pv with IsLearner' := learner} i = some {p with learner := learner} := by
  rw [progressAbs_Some] at hp ⊢
  exact ⟨rfl, hp.2⟩

/-- I-R. A reset probe either is paused already or, after sending
a nonempty suffix and marking the commit, is paused at the same Next. -/
theorem reset_probe {id li v : w64} {p : Progress} (h : ResetPr id li v p)
    (n bytes commit : w64) (hn : 0 < sint.Z n) :
    let q := if progressIsPaused p then p else progressSentCommit (progressSentEntries p n bytes) commit
    q.state = .probe ∧ progressIsPaused q = true ∧ q.next = li + W64 1 := by
  have hs := h.2.2.2
  by_cases hp : p.paused = true <;>
    simp [progressIsPaused, hs, hp, progressSentCommit, progressSentEntries, hn, h.1]

/-- I-R. PrKeptAt currently forgets pause even for an existing copied peer.
The stronger implication required by a caller cannot follow from this summary. -/
theorem copy_summary_loses_pause (old : GMap w64 Progress) (li v : w64) (p : Progress)
    (hp : old !! v = some p) (h : p.paused = true) :
    ∃ p', PrKeptAt old li v p' ∧ p'.paused ≠ p.paused := by
  exact ⟨{p with paused := false}, .inl ⟨p, hp, rfl, rfl, rfl, rfl⟩, by simp [h]⟩

/-- I-R. The no-op is precisely the suffix for a reset probe. A mere
prefix postcondition for entries would still admit the empty list. -/
theorem reset_suffix {id v : w64} {ls : LogState} {p : Progress}
    (hw : LogNoWrap ls) (h : ResetPr id (logLast ls) v p) (e : EntryM) :
    let ls' := logAppend ls [e]
    plogFrom ls'.prev (ls'.sents ++ ls'.uents) p.next = [e] := by
  have hli := hw.logLast
  have hoff : (uint.Z p.next - uint.Z ls.prev.index' - 1).toNat =
      (ls.sents ++ ls.uents).length := by
    have hn : uint.Z p.next = uint.Z (logLast ls) + 1 := by rw [h.1]; word
    rw [hn, hw.logLast_Z, List.length_append]; omega
  simp only [logAppend, plogFrom, hoff, ← List.append_assoc, List.drop_left]

/-- I-R. A Match-only post permits clearing pause on any tracked probe. -/
theorem match_summary_loses_pause [GoGlobalContext] [GoSemanticsFunctions] (old : GMap w64 Progress) (v : w64) (p : Progress)
    (hp : old !! v = some p) (h : p.paused = true) :
    ∃ new : GMap w64 Progress, prvalsMatch new = prvalsMatch old ∧
      ∃ q, new !! v = some q ∧ q.paused ≠ p.paused := by
  exact ⟨_, prvalsMatch_insert_same old v p {p with paused := false} hp rfl,
    _, GMap.lookup_insert_eq _ _ _, by simp [h]⟩

/-- I-R. The success implication in raftLog.term.spec applies at Next-1
after append, even at equality with the storage floor or the base. -/
theorem reset_previous_term {id v : w64} {ls : LogState} {p : Progress}
    (hw : LogNoWrap ls) (hf : uint.Z ls.fl ≤ uint.Z (logLast ls))
    (h : ResetPr id (logLast ls) v p) (e : EntryM) :
    let post := logAppend ls [e]
    let i := p.next - W64 1
    (uint.Z post.prev.index' ≤ uint.Z i ∧
      uint.Z i ≤ uint.Z post.prev.index' + (post.sents.length : Int) + (post.uents.length : Int)) ∧
      uint.Z post.fl ≤ uint.Z i := by
  have hi : p.next - W64 1 = logLast ls := by rw [h.1]; word
  simp only [hi, logAppend, List.length_append, List.length_cons, List.length_nil]
  exact ⟨by rw [hw.logLast_Z]; omega, hf⟩

section durable
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- I-W, I-N. An entered acknowledgement is tied to a respondent, independent
of restart generation. A positive term excludes a blank durable term. -/
theorem ack_excludes_blank (γ : RaftNames) (id : w64) (q : Qp)
    (S : RaftState) (E : DurMaps) (t i : w64) (ht : 0 < uint.Z t) :
    ⊢ durShares (GF := GF) γ id q E -∗ durPers γ id S E -∗ ackFrag γ id t i -∗
      durShares γ id q E ∗ ⌜0 < uint.Z S.term⌝ := by
  iintro Hsh #Hd #Ha
  icases durShares_ackFrag γ id t i q E $$ Hsh Ha with ⟨Hsh, %Hin⟩
  iframe Hsh
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hpd, -⟩
  ipureintro
  exact Int.lt_of_lt_of_le ht (Hpd.2.1 (t, i) Hin)

/-- I-N. An empty-context heartbeat response's isMessage is constructible
without owning the sender's disk. This is a contract check only. -/
theorem heartbeat_empty (γ : RaftNames) (m : Msg) (ht : m.ty = .heartbeatResp) (hc : m.ctx = []) :
    ⊢ isMessage (GF := GF) γ m := by
  unfold isMessage
  rw [ht]
  ileft; ipureintro; exact hc

/-- I-N. Both rejecting and positive accepting responses carry the
respondent's entered acknowledgement, including rejection at index zero. -/
theorem app_response (γ : RaftNames) (m : Msg) (ht : m.ty = .appResp)
    (hi : m.reject = true ∨ uint.Z m.index ≠ 0) :
    isMessage (GF := GF) γ m ⊢ ∃ i, ackFrag γ m.src m.term i := by
  cases hr : m.reject with
  | true =>
    iintro #Hm
    iexists W64 0
    iapply isMessage_appResp_rej_ack γ m ht hr $$ Hm
  | false =>
    have hne := hi.resolve_left (by simp [hr])
    unfold isMessage
    rw [ht]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨#Ha, -⟩
    iexists m.index
    iapply isAcked_ackFrag γ m.src m.term m.index hne $$ Ha

/-- I-N. The exact receive predicate for a stale response at index zero
has no premise about the respondent, even at positive message terms. -/
theorem zero_response (γ : RaftNames) (m : Msg) (ht : m.ty = .appResp)
    (hr : m.reject = false) (hz : uint.Z m.index = 0) :
    ⊢ recvMsg (GF := GF) γ m := by
  unfold recvMsg
  isplit
  · unfold isMessage
    rw [ht]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    isplit
    · unfold isAcked; ileft; ipureintro; exact hz
    · iapply ackIn_zero γ m.term m.index hz
  · iapply msgF3_of_ne γ m (by simp [ht])

/-- I-N. An empty heartbeat response is also admissible at recvMsg. -/
theorem heartbeat_recv (γ : RaftNames) (m : Msg) (ht : m.ty = .heartbeatResp) (hc : m.ctx = []) :
    ⊢ recvMsg (GF := GF) γ m := by
  unfold recvMsg
  isplit
  · iapply heartbeat_empty γ m ht hc
  · iapply msgF3_of_ne γ m (by simp [ht])

/-- I-N and I-W. At receive the covered AppResps directly exclude a
blank respondent. This consumes neither the disk share nor a generation. -/
theorem recv_excludes_blank (γ : RaftNames) (m : Msg) (q : Qp) (S : RaftState) (E : DurMaps)
    (ht : m.ty = .appResp) (hi : m.reject = true ∨ uint.Z m.index ≠ 0)
    (hpos : 0 < uint.Z m.term) :
    ⊢ durShares (GF := GF) γ m.src q E -∗ durPers γ m.src S E -∗ recvMsg γ m -∗
      durShares γ m.src q E ∗ ⌜0 < uint.Z S.term⌝ := by
  iintro Hsh #Hd #Hr
  iunfold recvMsg at Hr
  icases Hr with ⟨#Hm, -⟩
  icases app_response γ m ht hi $$ Hm with ⟨%i, #Ha⟩
  iapply ack_excludes_blank γ m.src q S E m.term i hpos $$ Hsh Hd Ha

end durable
end Perennial.EtcdGrove.Founder
