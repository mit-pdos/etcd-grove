/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the laws of the reports that commit (helper sd, 2026-11-30)

The `sim_<kind>` laws of the reports whose step may move a commit index (`CommitRec.c > 0`: `Track`
then tests `CommitSafety`, `LeaderCompleteness`, `CommittedEntriesPreserved`,
`CommitBeyondConfirmed`, and for `fsm.apply` `StateMachineSafety`): `rpc.send` of an append or a
heartbeat (`SendAppendWithCommit`, B 243-262), `fsm.apply` (B 478, `SeeCommit`), `rpc.reply` of an
append's success (`Reply`'s ack, then `FollowerCommit` or `LateCommit`), of a vote or pre-vote whose
commit moved (`LateCommit`), and the two replies without a commit (a pre-vote's, an append's
failure).

The commit invariants are `SimC` (helper sd's; since helper se, `Sim.com` in `Sim/Defs.lean`, and these laws'
`SimC` premise and conclusion are redundant: `Sim/Laws.lean` states and proves the final laws from these
`C.sim_<kind>`): every checker commit index is within `chain` and the node's durable prefix (`IDur`), an
announced write never cuts the durable prefix (`AnnCut`, so `SimC.curDur'`), a recorded leadership not over
has its leader log, and the request in flight is a fact.

The commit premises are what raft's hook R4 gives at the report point (`cidxProv`): a leader commit
(`LedOk`: the leader's commitment quorum, the acks' tokens `AckQuorum`, raft's recorded commit), a
follower commit within the flight's request (R5's `fseen`), or one already recorded (`RecOk`, the
token of the send that carried it); with raft's `durLb γ i c` (`c ≤ dur.1`, which `cidxCell`'s
coupling gives: the commit index is at most the durable prefix, `IDur`). Defs tier (pure lemmas);
`notes/hraft-antithesis-h2-refinement.md` §2, §8.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Role
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Rpc
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Logs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-! ## The commit invariants (`SimC`, now `Sim.com`: `Sim/Defs.lean`) -/

/-- **An announced write keeps the durable prefix** (helper sd's `curDur`, now derived from `AnnCut`:
a store appends, a truncation is past the durable prefix, `tr_gt_dur`). -/
theorem SimC.curDur' {S : State} {σ : PState} {V : SID → NodeV} (h : SimC S σ V) (hP : PInv σ) {j : SID}
    (hj : j ∈ σ.srvs) (hlog : σ.log j = (V j).dur.log) :
    agree (V j).cur.log (V j).dur.log (σ.srv j).dur.1 := by
  have hdl := dur_le_log hP hj
  rw [hlog] at hdl
  obtain ⟨hst, hdel, -⟩ := h.annCut j hj
  unfold NodeV.cur Dur.after
  cases ha : (V j).ann with
  | none => exact agree_refl _ _ hdl
  | some w =>
    cases w with
    | term t => exact agree_refl _ _ hdl
    | vterm t => exact agree_refl _ _ hdl
    | vcand c => exact agree_refl _ _ hdl
    | store f es =>
      have hf := hst f es ha
      show agree ((V j).dur.log.take (f - 1) ++ es) (V j).dur.log _
      rw [hf, Nat.add_sub_cancel, List.take_of_length_le (Nat.le_refl _)]
      exact agree_append_left es (agree_refl _ _ hdl)
    | del mn mx =>
      obtain ⟨_, prev, pt, ents, lci, k, hmn, htp⟩ := hdel mn mx ha
      have hgt := tr_gt_dur hP htp
      show agree ((V j).dur.log.take (mn - 1)) (V j).dur.log _
      exact agree_take_self _ (by omega) hdl

/-- **A node reported leader announces no truncation and appends at the end** (helper sd's `leadAnn`:
`LogInv.annLead` with the cut). -/
theorem Sim.leadAnn {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V) {j : SID}
    (hj : j ∈ σ.srvs) (hr : (V j).role = leader) :
    ∀ w, (V j).ann = some w →
      (∀ mn mx, w ≠ .del mn mx) ∧ (∀ f es, w = .store f es → f = (V j).dur.log.length + 1) := by
  intro w hw
  exact ⟨(hS.logs.annLead j hj hr w hw).1, fun f es e => (hS.com.annCut j hj).1 f es (by rw [hw, e])⟩

/-! ## Logs against the committed log -/

/-- The take of a reported log is the report of the take. -/
theorem logOf_take (L : RLog) (n : Nat) : (logOf L).take n = logOf (L.take n) := by
  unfold logOf; rw [List.map_take]

theorem logOf_length (L : RLog) : (logOf L).length = L.length := List.length_map _

/-- **A durable prefix is committed**: under `PInv`, a server's log agrees with `C` up to `dur.1`. -/
theorem dur_agree_C {σ : PState} (hP : PInv σ) {j : SID} (hj : j ∈ σ.srvs) :
    (σ.srv j).dur.1 ≤ (σ.log j).length ∧ (σ.srv j).dur.1 ≤ σ.C.length ∧
      (σ.log j).take (σ.srv j).dur.1 = σ.C.take (σ.srv j).dur.1 := by
  obtain ⟨hd, _⟩ := hP.2.2.2.2.2.2.2.2.2.1 j hj
  rcases hd with h0 | ⟨_, ⟨k', p, hk', hcom⟩, hag⟩
  · rw [h0]; simp
  · obtain ⟨_, _, hagC⟩ := hP.2.2.2.2.2.2.2.2.1.1 _ k' p hcom
    obtain ⟨h1, _, h3⟩ := hag
    obtain ⟨hC1, _, hC3⟩ := hagC
    refine ⟨h1, by omega, ?_⟩
    rw [h3, take_eq_of_take_eq hC3 hk']

/-- **A recorded commit is in `C`**: `C` agrees with `llog T` up to a recorded commit of `T`. -/
theorem commits_C {σ : PState} (hP : PInv σ) {T k p : Nat} (h : σ.commits T k p) :
    k ≤ σ.C.length ∧ k ≤ (σ.llog T).length ∧ σ.C.take k = (σ.llog T).take k := by
  obtain ⟨_, _, hag⟩ := hP.2.2.2.2.2.2.2.2.1.1 T k p h
  exact ⟨hag.1, hag.2.1, hag.2.2⟩

/-- **Leader completeness, for a commit** (`CommitW`; helper fx: a recorded one before): the leader log
of a later term with a leader agrees with `C` up to the commit, and its election-time log holds it. -/
theorem commitW_later {σ : PState} (hP : PInv σ) {T k p T' : Nat} (h : CommitW σ T k p) (hT : T < T')
    (hl : σ.leader T' ≠ none) :
    k ≤ σ.len0 T' ∧ k ≤ (σ.llog T').length ∧ (σ.llog T').take k = σ.C.take k := by
  obtain ⟨hcomm, hadm, hag⟩ := h
  have hnl := hP.2.2.2.2.2.2.2.1 T k p hcomm hadm T' hT hl
  unfold lacks at hnl
  obtain ⟨hk0, hagr⟩ := Classical.not_not.1 hnl
  refine ⟨hk0, hagr.1, ?_⟩
  rw [hagr.2.2, hag.2.2]

/-- **A node's checker log, within its durable prefix, is `C`'s**. -/
theorem cur_take_C {σ : PState} {V : SID → NodeV} (hP : PInv σ) {j : SID} (hj : j ∈ σ.srvs)
    (hlog : σ.log j = (V j).dur.log) (hcur : agree (V j).cur.log (V j).dur.log (σ.srv j).dur.1)
    {c : Nat} (hc : c ≤ (σ.srv j).dur.1) :
    c ≤ (V j).cur.log.length ∧ c ≤ σ.C.length ∧ (V j).cur.log.take c = σ.C.take c := by
  obtain ⟨_, hdC, hdt⟩ := dur_agree_C hP hj
  obtain ⟨hc1, _, hc3⟩ := hcur
  refine ⟨by omega, by omega, ?_⟩
  rw [take_eq_of_take_eq hc3 hc, ← hlog, take_eq_of_take_eq hdt hc]

/-! ## The two replies that move nothing -/

namespace C

/-- **rpc.reply, an append's failure** (B 406-407, then `Replied`: the pending request cleared): the
response's term is at most the node's (R5's freshness: the stored term), and the commit reported is
not above the node's (`cm`, a commit not moved; a moved one is the binding's `LateCommit`, which a
failure reply never carries: the handler answers before it sets a commit). -/
abbrev sim_replyAppendFail.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (T prev pt : Nat) (ents : RLog) (lci rt cm k : Nat),
    Sim cfg S σ V → SimC S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → S.cfg.server[k]? = some (nameOf i) →
    rt ≤ (V i).cur.term → (cm : Int) ≤ S.commitIndex[k]! →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf rt false) cm)) S' ∧
      Sim cfg S' σ (upd V i { V i with flight := none }) ∧ SimC S' σ (upd V i { V i with flight := none })

/-- **rpc.reply, a pre-vote** (B 358-368), the commit not moved: granted, the request is from another
node, of a term at least the node's, and up to date against its log (raft's `requestPreVote` check,
R5's freshness); the pre-grant fact is added iff the request is a fact. The reply's token: the
pre-grant's (`TokOk`), given the request's (its fact, or the candidate past its term: `Garbage`'s
condition). -/
abbrev sim_replyPrevote.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i c : SID) (T li lt rt cm k : Nat)
    (g : Bool),
    Sim cfg S σ V → SimC S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → c ∈ σ.srvs →
    S.cfg.server[k]? = some (nameOf i) → (cm : Int) ≤ S.commitIndex[k]! →
    (g = true → c ≠ i ∧ (V i).cur.term ≤ T ∧ upToDate li lt (V i).cur.log) →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧
      Sim cfg S' σ V ∧ SimC S' σ V ∧
      (g = true → (pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!) →
        TokOk S' (.fact (preGrantFactOf i c T)))

end C

/-- The view with the flight cleared keeps the stores, announced writes and roles. -/
theorem updFlight_dur (V : SID → NodeV) (i : SID) (f : Option Fact) (j : SID) :
    (upd V i { V i with flight := f } j).dur = (V j).dur ∧ (upd V i { V i with flight := f } j).ann = (V j).ann ∧
      (upd V i { V i with flight := f } j).role = (V j).role := by
  by_cases hj : j = i
  · subst hj; rw [upd_eq]; exact ⟨rfl, rfl, rfl⟩
  · rw [upd_neq _ _ _ _ hj]; exact ⟨rfl, rfl, rfl⟩

theorem C.sim_replyAppendFail : C.sim_replyAppendFail.law := by
  intro cfg S σ V i src T prev pt ents lci rt cm k0 hS hC hP hi hready hk00 hrt hcm
  refine takes_of_step (fun S' => Sim cfg S' σ (upd V i { V i with flight := none }) ∧
    SimC S' σ (upd V i { V i with flight := none })) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, ⟨l, ms0, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  have hC1 := hS1.com
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hkk : k = k0 := by
    have h1 : S₁.cfg.server[k0]? = some (nameOf i) := by rw [hfr]; exact hk00
    have := (idx_node hS1 h1).symm.trans hk
    exact (Except.ok.inj this).symm
  subst hkk
  have hcm1 : (cm : Int) ≤ S₁.commitIndex[k]! := by rw [hfr]; exact hcm
  let ev := atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf rt false) cm)
  have he : ev.e_ = .ok go!"rpc.reply" := Event.e_of _ rfl (by simp only [ev]; bits)
  have hn : ev.node_ = .ok (nameOf i) := Event.node_of _ rfl (by simp only [ev]; bits)
  have hkd : ev.kind_ = .ok go!"append" := Event.kind_of _ rfl (by simp only [ev]; bits)
  have hsr : ev.src_ = .ok (nameOf src) := Event.src_of _ rfl (by simp only [ev]; bits)
  have hrq : ev.req_ = .ok (aeReqOf T prev pt ents lci) := Event.req_of _ rfl (by simp only [ev]; bits)
  have hrs : ev.resp_ = .ok (aeRespOf rt false) := Event.resp_of _ rfl (by simp only [ev]; bits)
  have hcmt : ev.commit_ = .ok (cm : Int) := Event.commit_of _ rfl (by simp only [ev]; bits)
  have hrt' : (aeReqOf T prev pt ents lci).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrp : (aeReqOf T prev pt ents lci).prevLogIndex_ = .ok (prev : Int) := Req.prevLogIndex_of _ rfl (by bits)
  have hrpt : (aeReqOf T prev pt ents lci).prevLogTerm_ = .ok (pt : Int) := Req.prevLogTerm_of _ rfl (by bits)
  have hre : (aeReqOf T prev pt ents lci).entries_ = .ok (logOf ents) := Req.entries_of _ rfl (by bits)
  have hrc : (aeReqOf T prev pt ents lci).commit_ = .ok (lci : Int) := Req.commit_of _ rfl (by bits)
  have hsu : (aeRespOf rt false).success_ = .ok false := Resp.success_of _ rfl (by bits)
  have hrsT : (aeRespOf rt false).term_ = .ok (rt : Int) := Resp.term_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hready
  have hpos : S₁.pos (nameOf i) = k := pos_of_getElem? (server_nodup hS1) hk0
  have hmv : decide ((cm : Int) > S₁.commitIndex[k]!) = false := decide_eq_false (Int.not_lt.mpr hcm1)
  have hct := getElem!_of_simNode_ct hnode
  have hle : decide ((rt : Int) ≤ S₁.currentTerm[k]!) = true := by rw [hct]; simp; omega
  have hb : S₁.bind ev = .ok (some S₁) := by
    unfold State.bind State.reply State.commitMove State.moved
    simp +decide only [he, hkd, hn, hk, hrd, hrs, hcmt, hsu, hrsT, hmv, hle, bind,
      Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  have hr : ∃ D, S₁.replied S₁ ev = .ok { S₁ with done := D, pending := setPending S₁.pending k none } := by
    simp +decide only [State.replied, State.repliedDone, State.repliedPending, appendFact, he, hkd, hn,
      hsr, hrq, hrt', hrp, hrpt, hre, hrc, hpos, HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte, Int.natCast_nonneg]
    exact ⟨_, rfl⟩
  obtain ⟨D, hr⟩ := hr
  have hrec : S₁.commitRecOf (nameOf i) ev = .ok {} := by
    have hle' : decide ((cm : Int) ≤ S₁.commitIndex[k]!) = true := decide_eq_true hcm1
    simp +decide only [State.commitRecOf, he, hkd, hrd, hcmt, hk, hle', HraftCheck.andM, HraftCheck.orM,
      bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true]
  have htn : S₁.stepTn (nameOf i) go!"rpc.reply" ev = .ok S₁.tn := by
    simp +decide only [State.stepTn, hkd, HraftCheck.andM, bind, Except.bind, pure, Except.pure,
      ↓reduceIte]
  have hj : S₁.stepJunk (nameOf i) go!"rpc.reply" k ev = .ok S₁.junk := by
    simp +decide only [State.stepJunk, State.replaces, he, HraftCheck.andM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte]
  have hno : ∃ notes, S₁.notes (nameOf i) ev = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, he, hkd, hrs, hsu, hrd, hk, hn,
      hrq, hrt', hrp, hrpt, hsnap, List.length_nil, replaces_false he (by decide), str_beq, ev_ok_bind, ev_pure,
      andM_false, andM_true, Bool.false_eq_true, ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok,
      notM_ok, Bool.not_false, bne_self_eq_false]
    exact ⟨_, rfl⟩
  obtain ⟨notes, hno⟩ := hno
  have ht := track_quiet (ns := { S₁ with done := D, pending := setPending S₁.pending k none }) hrec hk he
    (by decide) (by decide) rfl rfl rfl hsnap hsnap hbase rfl
  have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
  refine ⟨_, _, hst, ?_⟩
  have hlt : k < S₁.pending.length := (List.getElem?_eq_some_iff.mp hnode.2.2.2.2.2.2.2.2.2.2.2).1
  have key : ∀ X : State, NodeEqP S₁ X → X.pending = setPending S₁.pending k none → X.msgs = S₁.msgs →
      X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.chain = S₁.chain →
      X.viol = S₁.viol → X.tn = S₁.tn → X.commitIndex = S₁.commitIndex → X.confirmed = S₁.confirmed →
      violated X = [] ∧ Sim cfg X σ (upd V i { V i with flight := none }) ∧
        SimC X σ (upd V i { V i with flight := none }) := by
    intro X hN hp hm hl hv hll hch hvi htn hci hcf
    obtain ⟨hv', hsim⟩ := sim_pend hS1 hi hnode hN (f := none)
      (by rw [hp]; exact setAt_get_self S₁.pending k _ hlt)
      (fun k' h => by rw [hp]; exact setAt_get_ne _ _ _ _ h) hm hl hv hll hch hvi htn (fun m h => by cases h)
    exact ⟨hv', hsim, hsim.com⟩
  exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### The pre-vote reply -/

theorem isGarbage_prevote_true {S : State} {m : Fact} (ht : m.type = go!"prevote")
    (h : S.isGarbage m = .ok true) : S.currentTerm[posN S m.src]! ≥ m.term := by
  unfold State.isGarbage at h
  simp +decide only [ht, ↓reduceIte] at h
  obtain ⟨k, hk, h2⟩ := ebind_ok h
  rw [posN_of_idx hk]
  injection h2 with h2
  exact of_decide_eq_true h2

theorem posN_congr {S S' : State} (h : S'.cfg = S.cfg) (n : Str) : posN S' n = posN S n := by
  unfold posN State.pos; rw [h]

theorem PvTok.gc {S S' : State} {c : SID} {T li lt : Nat} (h : PvTok S c T li lt) (hgc : S.gc = .ok S') :
    PvTok S' c T li lt := by
  obtain ⟨_, _, hct, _, _, _, _, _, _, _, hcfg⟩ := gc_keeps S S' hgc
  unfold PvTok at *
  rw [posN_congr hcfg, hct]
  rcases h with h | h
  · by_cases h' : pvFactOf c T li lt ∈ S'.msgs
    · exact Or.inl h'
    · have hg := gc_removed hgc h h'
      have := isGarbage_prevote_true (by rfl) hg
      exact Or.inr (by simpa [pvFactOf, voteFactOf] using this)
  · exact Or.inr h

theorem PvTok.gcStar {S S₁ : State} {c : SID} {T li lt : Nat} (h : PvTok S c T li lt) (hs : GcStar S S₁) :
    PvTok S₁ c T li lt := by
  revert h
  induction hs with
  | refl => exact id
  | step S S₁ S₂ hgc _ ih => intro h; exact ih (h.gc hgc)

theorem C.sim_replyPrevote : C.sim_replyPrevote.law := by
  intro cfg S σ V i c T li lt rt cm k0 g hS hC hP hi hready hc hk00 hcm hg
  refine takes_of_step (fun S' => Sim cfg S' σ V ∧ SimC S' σ V ∧
    (g = true → (pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!) →
      TokOk S' (.fact (preGrantFactOf i c T)))) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, ⟨l, ms0, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  have hC1 := hS1.com
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hkk : k = k0 := by
    have h1 : S₁.cfg.server[k0]? = some (nameOf i) := by rw [hfr]; exact hk00
    have := (idx_node hS1 h1).symm.trans hk
    exact (Except.ok.inj this).symm
  subst hkk
  have hcm1 : (cm : Int) ≤ S₁.commitIndex[k]! := by rw [hfr]; exact hcm
  have he : (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).e_ =
      .ok go!"rpc.reply" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).node_ =
      .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).kind_ =
      .ok go!"prevote" := Event.kind_of _ rfl (by bits)
  have hsr : (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).src_ =
      .ok (nameOf c) := Event.src_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).req_ =
      .ok (rvReqOf T li lt) := Event.req_of _ rfl (by bits)
  have hrs : (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).resp_ =
      .ok (rvRespOf rt g) := Event.resp_of _ rfl (by bits)
  have hcmt : (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).commit_ =
      .ok (cm : Int) := Event.commit_of _ rfl (by bits)
  have hrt : (rvReqOf T li lt).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrli : (rvReqOf T li lt).lastLogIndex_ = .ok (li : Int) := Req.lastLogIndex_of _ rfl (by bits)
  have hrlt : (rvReqOf T li lt).lastLogTerm_ = .ok (lt : Int) := Req.lastLogTerm_of _ rfl (by bits)
  have hgr : (rvRespOf rt g).granted_ = .ok g := Resp.granted_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hready
  have hmv : decide ((cm : Int) > S₁.commitIndex[k]!) = false := decide_eq_false (Int.not_lt.mpr hcm1)
  have hpv : preVoteFact (nameOf c) (rvReqOf T li lt) = .ok (pvFactOf c T li lt) := by
    simp only [preVoteFact, hrt, hrli, hrlt, ev_ok_bind, ev_pure]; rfl
  have hpg : preGrantFact (nameOf i) (nameOf c) (rvReqOf T li lt) = .ok (preGrantFactOf i c T) := by
    simp only [preGrantFact, hrt, ev_ok_bind, ev_pure]; rfl
  -- the successor: the pre-grant added iff granted and the request is a fact
  let add : Bool := g && factsHas S₁.msgs (pvFactOf c T li lt)
  let ms : List Fact := if add then factsAdd S₁.msgs (preGrantFactOf i c T) else S₁.msgs
  have hb : S₁.bind (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) =
      .ok (some { S₁ with msgs := ms }) := by
    unfold State.bind State.reply State.commitMove State.moved
    cases g with
    | false =>
      simp +decide only [he, hkd, hn, hk, hrd, hsr, hrq, hrs, hcmt, hgr, hmv, bind,
        Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rfl
    | true =>
      obtain ⟨hci, hT, hup⟩ := hg rfl
      have hne : (nameOf c != nameOf i) = true := by
        simp only [bne_iff_ne, ne_eq]; exact fun e => hci (nameOf_inj e)
      have hct := getElem!_of_simNode_ct hnode
      have hTge : decide ((pvFactOf c T li lt).term ≥ S₁.currentTerm[k]!) = true := by
        rw [hct]; simp [pvFactOf, voteFactOf]; omega
      have hlog : S₁.log[k]! = logOf (V i).cur.log := getElem!_of hnode.2.2.2.2.2.1
      have hutd : S₁.upToDate (pvFactOf c T li lt) k = true := upToDate_logOf hlog _ rfl rfl hup
      simp +decide only [he, hkd, hn, hk, hrd, hsr, hrq, hrs, hcmt, hgr, hmv, hpv, hpg, hne, hTge, hutd, bind,
        Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false]
      cases hf : factsHas S₁.msgs (pvFactOf c T li lt) <;> simp [ms, add, hf]
  obtain ⟨hr, hrec, htn, hj, notes, hno⟩ := reply_parts (S := S₁) (ns := { S₁ with msgs := ms }) he hkd
    (Or.inr (Or.inl rfl)) hk hrd (Or.inr ⟨_, hcmt, hcm1⟩)
  have ht := track_quiet (ns := { S₁ with msgs := ms }) hrec hk he
    (by decide) (by decide) rfl rfl rfl hsnap hsnap hbase rfl
  have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
  refine ⟨_, _, hst, ?_⟩
  have hms : ∀ m ∈ ms, FactOk σ m := by
    intro m hm
    by_cases ha : add = true
    · simp only [ms, ha, ↓reduceIte] at hm
      rcases (mem_factsAdd _ _ _).mp hm with h | h
      · exact hS1.facts m h
      · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, c, T, rfl, hi, hc⟩)))))
    · simp only [ms, ha, Bool.false_eq_true, ↓reduceIte] at hm
      exact hS1.facts m hm
  have hsub : S₁.msgs ⊆ ms := by
    intro m hm
    by_cases ha : add = true
    · simp only [ms, ha, ↓reduceIte]; exact (mem_factsAdd _ _ _).mpr (Or.inl hm)
    · simp only [ms, ha, Bool.false_eq_true, ↓reduceIte]; exact hm
  have htok : g = true → (pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!) →
      ∀ X : State, X.msgs = ms → X.currentTerm = S₁.currentTerm → X.cfg = S₁.cfg →
        TokOk X (.fact (preGrantFactOf i c T)) := by
    intro hgt hpvt X hm hct hcfg
    have hpv1 : PvTok S₁ c T li lt := PvTok.gcStar hpvt hstar
    unfold TokOk preGrantFactOf
    simp +decide only [↓reduceIte]
    by_cases hf : factsHas S₁.msgs (pvFactOf c T li lt) = true
    · left
      rw [hm]
      simp only [ms, add, hgt, hf, Bool.and_self, ↓reduceIte]
      exact (mem_factsAdd _ _ _).mpr (Or.inr rfl)
    · right
      rcases hpv1 with h | h
      · exact absurd ((ev_factsHas_iff _ _).2 h) hf
      · rw [posN_congr hcfg, hct]; exact h
  have key : ∀ X : State, NodeEq S₁ X → X.msgs = ms → X.leaders = S₁.leaders → X.votes = S₁.votes →
      X.ledLog = S₁.ledLog → X.chain = S₁.chain → X.viol = S₁.viol → X.tn = S₁.tn →
      X.commitIndex = S₁.commitIndex → X.confirmed = S₁.confirmed →
      violated X = [] ∧ Sim cfg X σ V ∧ SimC X σ V ∧
        (g = true → (pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!) →
          TokOk X (.fact (preGrantFactOf i c T))) := by
    intro X hN hm hl hv hll hch hvi htn' hci hcf
    have hpost := post_msgs hS1 hN (by rw [hm]; exact hms) (by rw [hm]; exact hsub) hl hv hll hch hvi htn'
    exact ⟨hpost.1, hpost.2, hpost.2.com, fun h1 h2 => htok h1 h2 X hm hN.currentTerm hN.cfg⟩
  exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## `Track` with a commit -/

/-- `IsPrefix` of a list prefix. -/
theorem isPrefix_of_prefix {a b : List HraftCheck.Entry} (h : a <+: b) : isPrefix a b = .ok true := by
  unfold isPrefix
  have hl : a.length ≤ b.length := h.length_le
  rw [if_pos hl]
  by_cases h0 : a.length = 0
  · have : a = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    unfold subSeq
    simp [entriesEqual]
  · rw [subSeq_take b a.length (by omega) (by omega), ev_ok_bind]
    show Except.ok (entriesEqual _ _) = _
    rw [(ev_entriesEqual_iff _ _).2]
    obtain ⟨t, rfl⟩ := h
    simp

/-- `IsPrefix` evaluates. -/
theorem isPrefix_ok (a b : List HraftCheck.Entry) : ∃ v, isPrefix a b = .ok v := by
  unfold isPrefix
  split
  · by_cases h0 : a.length = 0
    · have : subSeq b 1 a.length = .ok [] := by unfold subSeq; rw [if_pos (by omega)]; rfl
      rw [this]; exact ⟨_, rfl⟩
    · rw [subSeq_take b a.length (by omega) (by omega)]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Two prefixes of one list are comparable. -/
theorem comparable_of_prefix {a b X : List HraftCheck.Entry} (ha : a <+: X) (hb : b <+: X) :
    comparable a b = .ok true := by
  unfold comparable
  rcases Nat.le_total a.length b.length with h | h
  · rw [isPrefix_of_prefix (List.prefix_of_prefix_length_le ha hb h)]; rfl
  · obtain ⟨v, hv⟩ := isPrefix_ok a b
    rw [hv]
    cases v
    · rw [orM_false]; exact isPrefix_of_prefix (List.prefix_of_prefix_length_le hb ha h)
    · rfl

/-- `chain'` (B 681): the longer of `chain` and the new commit. -/
def chainNext (s : State) (newC : List HraftCheck.Entry) : List HraftCheck.Entry :=
  if newC.length > s.chain.length then newC else s.chain

/-- `TermFn.get` of a term in the domain: a point of the function. -/
theorem termFn_get_of_has {α : Type} : ∀ (f : TermFn α) (t : Int), f.has t = true →
    ∃ v, f.get t = .ok v ∧ (t, v) ∈ f := by
  intro f t h
  unfold TermFn.has at h
  unfold TermFn.get
  cases hf : f.find? (fun p => p.1 == t) with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.1 h
    exact absurd hpt (hf p hp)
  | some p =>
    refine ⟨p.2, rfl, ?_⟩
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    have : p.1 = t := by simpa using h2
    rw [← this]; exact h1

/-- `Track`'s successor for a commit (B 681-685), before its violations. -/
def trackOutS (s ns : State) (k : Nat) (t old : Int) (newC : List HraftCheck.Entry) : State :=
  { ns with
    chain := chainNext s newC
    termLen := s.termLen.with t (imax old newC.length)
    srvLen := setInt s.srvLen k (imax (s.srvLen[k]!) newC.length) }

/-- The value `get` reads at `t` is the first point's. -/
theorem find_old {f : TermFn Int} {t old : Int}
    (h : (if f.has t = true then f.get t else Except.ok 0 : EvalM Int) = .ok old) :
    ∀ q, f.find? (fun p => p.1 == t) = some q → q.2 ≤ old := by
  intro q hq
  have hh : f.has t = true := by
    unfold TermFn.has; rw [List.any_eq_true]
    exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩
  rw [if_pos hh] at h
  unfold TermFn.get at h
  rw [hq] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [h]; exact Int.le_refl _

/-- (helper sf) A recorded commit gives `RecOk`. -/
theorem RecI.recOk {S : State} {T c : Nat} (h : RecI S T c) : RecOk S T c := by
  rcases h with h | ⟨h1, p, hp, h2, h3⟩
  · left; omega
  · right; exact ⟨by omega, p, hp, h2, h3⟩

/-- **`Track` of a step that commits `rec_.c > 0`** (and keeps the node's log, term, role, snapshot,
and FSM position not lowered): `chain'`, `termLen'`, `srvLen'` as B 681-685, no violation, given
each property's condition (`CommitSafety` comparable, `StateMachineSafety`, `LeaderCompleteness` of
every leader of a later term, `CommittedEntriesPreserved` of the node, `CommitBeyondConfirmed` of a
follower commit). -/
theorem track_commit {s ns : State} {n : Str} {ev : Event} {e : Str} {k : Nat} {rec_ : CommitRec}
    {newC : List HraftCheck.Entry}
    (hE : ev.e_ = .ok e) (hboot : e ≠ go!"boot") (hrec : s.commitRecOf n ev = .ok rec_)
    (hk : s.idx n = .ok k) (hadv : rec_.c > 0) (hnewC : subSeq (ns.log[k]!) 1 rec_.c = .ok newC)
    (hb1 : comparable s.chain newC = .ok true)
    (hb2 : ∀ X : State, X.chain = chainNext s newC → X.stateMachineSafetyBad ev = .ok false)
    (hb3 : ∀ j : Nat, j < s.cfg.server.length → ns.role[j]! = leader → rec_.t < ns.currentTerm[j]! →
      isPrefix newC (ns.log[j]!) = .ok true)
    (hrole : ns.role[k]! = s.role[k]!) (hlog : ns.log[k]! = s.log[k]!)
    (hb5 : (do isPrefix (← subSeq (chainNext s newC) 1 (imax (s.srvLen[k]!) newC.length)) (ns.log[k]!)) = .ok true)
    (hsl : k < s.srvLen.length)
    (hb6 : ¬ ns.currentTerm[k]! < s.currentTerm[k]!)
    (hb7 : rec_.follower = true → rec_.c ≤ (ns.confirmed[k]!).index)
    (hsnap : ns.snap[k]! = []) (hsnapS : s.snap[k]! = []) (hbase : ns.base[k]! = 0)
    (hla : ¬ ns.lastApplied[k]! < s.lastApplied[k]!) :
    ∃ old : Int, s.track ns n ev = .ok { trackOutS s ns k rec_.t old newC with viol := s.viol } ∧
      (s.termLen.has rec_.t = true → (rec_.t, old) ∈ s.termLen) ∧ (s.termLen.has rec_.t = false → old = 0) ∧
      (∀ q, s.termLen.find? (fun p => p.1 == rec_.t) = some q → q.2 ≤ old) := by
  have hold : ∃ old : Int, (if s.termLen.has rec_.t = true then s.termLen.get rec_.t else Except.ok 0 : EvalM Int) = .ok old ∧
      (s.termLen.has rec_.t = true → (rec_.t, old) ∈ s.termLen) ∧ (s.termLen.has rec_.t = false → old = 0) := by
    cases hh : s.termLen.has rec_.t with
    | false => exact ⟨0, rfl, (fun h => by cases h), fun _ => rfl⟩
    | true =>
      obtain ⟨v, hv, hm⟩ := termFn_get_of_has _ _ hh
      exact ⟨v, by rw [if_pos rfl, hv], (fun _ => hm), (fun h => by cases h)⟩
  obtain ⟨old, hold, hmem, hmem0⟩ := hold
  refine ⟨old, ?_, hmem, hmem0, find_old hold⟩
  have hsrv : (setInt s.srvLen k (imax (s.srvLen[k]!) newC.length))[k]! = imax (s.srvLen[k]!) newC.length := by
    have : (setInt s.srvLen k (imax (s.srvLen[k]!) newC.length))[k]? = some (imax (s.srvLen[k]!) newC.length) :=
      setInt_get?_self (List.getElem?_eq_getElem hsl)
    exact get!_of this
  have hadvd : decide (rec_.c > 0) = true := decide_eq_true hadv
  have hbne : (e == go!"boot") = false := by simp [hboot]
  have hch : (if decide (newC.length > s.chain.length) = true then newC else s.chain) = chainNext s newC := by
    unfold chainNext; by_cases h : newC.length > s.chain.length <;> simp [h]
  have e1 : s.commitSafetyBad true newC = .ok false := by
    simp only [State.commitSafetyBad, ev_pure, andM_true, hb1, notM_ok]; rfl
  have e3 : ∀ out : State, out.role = ns.role → out.currentTerm = ns.currentTerm → out.log = ns.log →
      s.leaderCompletenessBad out k true rec_.t newC = .ok false := by
    intro out hr1 hc1 hl1
    unfold State.leaderCompletenessBad
    rw [hr1, hc1, hl1]
    have hany : anyM (List.range s.cfg.server.length) (fun j => HraftCheck.andM
        (pure (ns.role[j]! == leader && decide (rec_.t < ns.currentTerm[j]!)))
        (HraftCheck.notM (isPrefix newC (ns.log[j]!)))) = .ok false := by
      apply anyM_false
      intro j hjr
      have hjl := List.mem_range.1 hjr
      cases hb : (ns.role[j]! == leader && decide (rec_.t < ns.currentTerm[j]!)) with
      | false => simp only [ev_pure, andM_false]
      | true =>
        rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
        simp only [ev_pure, andM_true, hb3 j hjl hb.1 hb.2, notM_ok]; rfl
    simp only [↓reduceIte, ev_ok_bind, hany, hrole, bne, Bool.not_false, Bool.true_and]
    cases (s.role[k]! == leader) <;> rfl
  have e5 : ∀ out : State, out.chain = chainNext s newC →
      out.srvLen = setInt s.srvLen k (imax (s.srvLen[k]!) newC.length) → out.log = ns.log →
      out.committedEntriesPreservedBad k true false = .ok false := by
    intro out hc1 hs1 hl1
    unfold State.committedEntriesPreservedBad
    rw [hc1, hs1, hl1, hsrv]
    simp only [Bool.false_or, ev_pure, andM_true]
    rw [hb5]; rfl
  have e4 : (!entriesEqual (ns.log[k]!) (s.log[k]!)) = false := by rw [hlog, entriesEqual_refl]; rfl
  have e6 : decide (ns.currentTerm[k]! < s.currentTerm[k]!) = false := decide_eq_false hb6
  have e7 : (true && rec_.follower && decide (rec_.c > (ns.confirmed[k]!).index)) = false := by
    cases hf : rec_.follower
    · rfl
    · simp only [Bool.true_and]; exact decide_eq_false (Int.not_lt.2 (hb7 hf))
  have e10 : decide (ns.base[k]! > (ns.snap[k]!).length) = false := by rw [hbase, hsnap]; rfl
  have e11 : decide (ns.lastApplied[k]! < s.lastApplied[k]!) = false := decide_eq_false hla
  unfold State.track
  simp only [hrec, hk, hE, ev_ok_bind, hadvd, ↓reduceIte, hnewC, hbne]
  unfold State.trackOut
  simp only [hadvd, Bool.true_and, ↓reduceIte, hold, ev_ok_bind, ev_pure, hch]
  unfold State.trackViol
  simp only [ev_ok_bind, hadvd, e1]
  rw [hb2 _ rfl]
  simp only [ev_ok_bind]
  rw [e3]
  rotate_left
  · rfl
  · rfl
  · rfl
  simp only [ev_ok_bind]
  rw [e4]
  rw [e5]
  rotate_left
  · rfl
  · rfl
  · rfl
  simp only [ev_ok_bind, e4, Bool.or_false]
  simp only [hsnap, hsnapS, ev_isPrefix_nil, entriesEqual_refl, Bool.not_true, andM_false, ev_ok_bind,
    Bool.not_false, Bool.true_and, Bool.false_eq_true, e6, e7, e10, e11, Bool.and_false, ev_pure,
    State.logMatchingBad, Bool.false_and]
  simp only [violAdd, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte]
  have e10' : decide (ns.base[k]! > (([] : List HraftCheck.Entry).length : Int)) = false := by rw [hbase]; rfl
  rw [e10']
  rfl

/-! ## Positions, prefixes, `LedCommit`, `RecordedIn` -/

/-- Under `Sim`, every position of the servers is a server's, with its fields. -/
theorem Sim.node_at {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {j : Nat} (hj : j < S.cfg.server.length) : ∃ x ∈ σ.srvs, SimNode S j x (V x) := by
  obtain ⟨x, hx, e⟩ := hS.server_name (List.getElem_mem hj)
  obtain ⟨k', hk'⟩ := hS.nodes x hx
  have h1 : S.cfg.server[j]? = some (nameOf x) := by rw [List.getElem?_eq_getElem hj, e]
  have := (idx_of hS.nodup h1).symm.trans (idx_of hS.nodup hk'.1)
  have hkk : j = k' := Except.ok.inj this
  subst hkk
  exact ⟨x, hx, hk'⟩

theorem take_take_eq {α : Type} {A B : List α} {n c : Nat} (h : A.take n = B.take n) (hc : c ≤ n) :
    A.take c = B.take c := take_eq_of_take_eq h hc

/-- Raft's `termAt` within an agreeing prefix. -/
theorem termAt_of_take {A B : RLog} {n c : Nat} (h : A.take n = B.take n) (hc : c ≤ n) :
    github_com.hashicorp.raft.proto.termAt A c = github_com.hashicorp.raft.proto.termAt B c := by
  unfold github_com.hashicorp.raft.proto.termAt ent
  by_cases h0 : c = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have e1 : A[c - 1]? = (A.take n)[c - 1]? := by rw [List.getElem?_take_of_lt (by omega)]
    have e2 : B[c - 1]? = (B.take n)[c - 1]? := by rw [List.getElem?_take_of_lt (by omega)]
    rw [e1, e2, h]

/-- A reported prefix of `C` is a prefix of a reported log agreeing with `C` there. -/
theorem isPrefix_C_take {σ : PState} {M : RLog} {c : Nat} (hc : c ≤ M.length)
    (hM : M.take c = σ.C.take c) : isPrefix (logOf (σ.C.take c)) (logOf M) = .ok true := by
  apply isPrefix_of_prefix
  rw [← hM, ← logOf_take]
  exact List.take_prefix _ _

/-- `SubSeq(l, 1, c)` of a reported log. -/
theorem subSeq_logOf {L : RLog} {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ L.length) :
    subSeq (logOf L) 1 c = .ok (logOf (L.take c)) := by
  rw [subSeq_take (logOf L) c (by omega) (by rw [logOf_length]; omega), ← logOf_take]
  rfl

/-- `SubSeq(l, prev + 1, prev + |ents|)` of a reported log holding `ents` after `prev`. -/
theorem subSeq_slice {L ents : RLog} {prev : Nat} (hlen : prev + ents.length ≤ L.length)
    (he : ents = (L.drop prev).take ents.length) :
    subSeq (logOf L) ((prev : Int) + 1) ((prev : Int) + ents.length) = .ok (logOf ents) := by
  unfold subSeq
  by_cases h0 : ents.length = 0
  · have : ents = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    rw [if_pos (by simp only [List.length_nil]; omega)]; rfl
  · rw [if_neg (by omega), if_neg (by rw [logOf_length]; omega)]
    have e1 : ((prev : Int) + 1 - 1).toNat = prev := by omega
    have e2 : ((prev : Int) + ents.length - (prev + 1) + 1).toNat = ents.length := by omega
    rw [e1, e2]
    show Except.ok _ = Except.ok _
    congr 1
    unfold logOf
    rw [← List.map_drop, ← List.map_take, ← he]

/-- `At(l, c)` of a reported log within it, and its term. -/
theorem atE_logOf {L : RLog} {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ L.length) :
    ∃ e, atE (logOf L) c = .ok e ∧ e.term = (github_com.hashicorp.raft.proto.termAt L c : Int) := by
  refine ⟨(logOf L)[((c : Int) - 1).toNat]!, ?_, ?_⟩
  · unfold atE; rw [if_neg (by rw [logOf_length]; omega)]; rfl
  · rw [← termAt_logOf]
    unfold HraftCheck.termAt
    rw [if_pos (by rw [logOf_length]; omega)]

/-- The term of a leader commit's entry: past `len0 T`, recorded in `T`, the entry at `c` of `C` is of
term `T`. -/
theorem termAt_C_led {σ : PState} (hP : PInv σ) {T c k p : Nat} {i : SID} (hl : σ.leader T = some i)
    (hlen : σ.len0 T < c) (hck : c ≤ k) (hcom : σ.commits T k p) :
    github_com.hashicorp.raft.proto.termAt σ.C c = T := by
  obtain ⟨hkC, hkl, hag⟩ := commits_C hP hcom
  rw [termAt_of_take hag hck]
  have hshape := (hP.2.1.1 T i hl).2.2.2.2.2.2.1 c
  unfold github_com.hashicorp.raft.proto.termAt
  cases he : ent (σ.llog T) c with
  | none =>
    unfold ent at he
    rw [if_neg (by omega), List.getElem?_eq_none_iff] at he
    omega
  | some e => exact hshape e hlen he

/-- The acks the binding's `Acked` counts: a quorum `Q` of other servers, each with an ack fact to `i`
in `T` at `c` or above in `msgs`. -/
def AckIn (S : State) (σ : PState) (i : SID) (T c : Nat) : Prop :=
  ∃ Q : List SID, Q.Nodup ∧
    (∀ j ∈ Q, j ∈ σ.srvs ∧ j ≠ i ∧ ∃ a ∈ S.msgs, a.type = go!"ack" ∧ a.src = nameOf j ∧ a.dst = nameOf i ∧
      a.term = T ∧ a.index ≥ c) ∧
    σ.srvs.length < 2 * (Q.length + 1)

/-- The ack tokens of a quorum are acks in `msgs` unless `GC` dropped them, which needs the node's
commit index past them and its leaderships of their term or later over. -/
theorem ackIn_of {S : State} {σ : PState} {i : SID} {T c : Nat} (h : AckQuorum S σ i T c)
    (hno : ∀ m : Nat, c ≤ m → S.commitIndex[posN S (nameOf i)]! ≥ m →
      (∀ l ∈ S.leaders, l.server = nameOf i → l.term ≥ T → S.over l.term = true ∨ RecI S l.term m) → False) :
    AckIn S σ i T c := by
  obtain ⟨Q, hnd, hQ, hlen⟩ := h
  refine ⟨Q, hnd, fun j hj => ?_, hlen⟩
  obtain ⟨hjs, hji, m, hcm, htok⟩ := hQ j hj
  refine ⟨hjs, hji, ?_⟩
  simp (config := { decide := true }) only [TokOk, ackFactOf, ↓reduceIte] at htok
  rcases htok with ⟨-, ⟨a, ha, h1, h2, h3, h4, h5⟩ | ⟨-, h1, -, h2⟩⟩
  · exact ⟨a, ha, h1, h2, h3, h4, by omega⟩
  · exact absurd (hno m hcm h1 h2) id

/-- **`LedCommit(n, c)` holds** (B 225-228) for a leader commit of `T` whose acks are in `msgs`: the
node's log agrees with `C` up to `c`, the entry at `c` is of term `T`, the leadership is recorded. -/
theorem ledCommit_true {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) {i : SID} {k : Nat} (hnode : SimNode S k i (V i)) {T c : Nat} (hc0 : 0 < c)
    (hcL : c ≤ (V i).cur.log.length) (hLC : (V i).cur.log.take c = σ.C.take c)
    (hled : ⟨nameOf i, (T : Int)⟩ ∈ S.leaders) (hterm : github_com.hashicorp.raft.proto.termAt σ.C c = T)
    (hacks : AckIn S σ i T c) :
    S.ledCommit k c = .ok true ∧ ∃ e, atE (S.log[k]!) c = .ok e ∧ e.term = T := by
  have hlog : S.log[k]! = logOf (V i).cur.log := get!_of hnode.2.2.2.2.2.1
  have hname : S.name k = nameOf i := get!_of hnode.1
  obtain ⟨e, he, het⟩ := atE_logOf (L := (V i).cur.log) (c := c) (by omega) hcL
  have het' : e.term = (T : Int) := by rw [het, termAt_of_take hLC (Nat.le_refl c), hterm]
  refine ⟨?_, e, by rw [hlog]; exact he, het'⟩
  unfold State.ledCommit
  have hle : decide ((c : Int) ≤ ((S.log[k]!).length : Int)) = true := by
    rw [hlog, logOf_length]; simp; omega
  have hlh : leadersHas S.leaders { server := nameOf i, term := (T : Int) } = true :=
    List.any_eq_true.2 ⟨_, hled, beq_self_eq_true _⟩
  rw [hlog] at hle ⊢
  simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he, ev_ok_bind, het', hname, hlh, ev_pure]
  -- the quorum of acks
  obtain ⟨Q, hQnd, hQm, hQlen⟩ := hacks
  have hfun : (fun out j => if (j == nameOf i) = true then out
      else if S.msgs.any (fun a => a.type == go!"ack" && a.src == j && a.dst == nameOf i && a.term == (T : Int) &&
        decide (a.index ≥ (c : Int))) = true then setAdd out j else out) =
      (fun out j => if (j != nameOf i && S.msgs.any (fun a => a.type == go!"ack" && a.src == j &&
        a.dst == nameOf i && a.term == (T : Int) && decide (a.index ≥ (c : Int)))) = true then setAdd out j
        else out) := by
    funext out j
    by_cases hj : j = nameOf i
    · simp [hj]
    · have : (j == nameOf i) = false := by simp [hj]
      simp only [this, Bool.false_eq_true, ↓reduceIte, bne, Bool.not_false, Bool.true_and]
  suffices hq : S.isQuorum (S.acked k (T : Int) (c : Int)) = true by rw [hq]
  unfold State.acked
  simp only [hname]
  rw [hfun]
  obtain ⟨hsrt, hmem⟩ := foldl_cond_setAdd _ S.cfg.server [nameOf i] (List.pairwise_singleton _ _)
  refine quorum_of hS hP Q hQnd (fun j hj => (hQm j hj).2.1) hQlen _ hsrt.nodup
    ((hmem _).2 (Or.inl (List.mem_singleton_self _))) ?_
  intro j hj
  obtain ⟨hjs, hji, a, ha, h1, h2, h3, h4, h5⟩ := hQm j hj
  refine (hmem _).2 (Or.inr ⟨hS.mem_server hjs, ?_⟩)
  have hne : (nameOf j != nameOf i) = true := by
    simp only [bne_iff_ne, ne_eq]; exact fun e => hji (ev_nameOf_inj e)
  rw [hne, Bool.true_and]
  refine List.any_eq_true.2 ⟨a, ha, ?_⟩
  simp [h1, h2, h3, h4]; omega

/-- `Acked` (M 275-278) as a filter: a sorted set whose members are `i` and the servers with an ack. -/
theorem acked_mem (S : State) (k : Nat) (t c : Int) (y : Str) :
    SSorted (S.acked k t c) ∧ (y ∈ S.acked k t c ↔ y = S.name k ∨ (y ∈ S.cfg.server ∧ y ≠ S.name k ∧
      S.msgs.any (fun a => a.type == go!"ack" && a.src == y && a.dst == S.name k && a.term == t &&
        decide (a.index ≥ c)) = true)) := by
  unfold State.acked
  have hfun : (fun out j => if (j == S.name k) = true then out
      else if S.msgs.any (fun a => a.type == go!"ack" && a.src == j && a.dst == S.name k && a.term == t &&
        decide (a.index ≥ c)) = true then setAdd out j else out) =
      (fun out j => if (j != S.name k && S.msgs.any (fun a => a.type == go!"ack" && a.src == j &&
        a.dst == S.name k && a.term == t && decide (a.index ≥ c))) = true then setAdd out j else out) := by
    funext out j
    by_cases hj : j = S.name k
    · simp [hj]
    · have : (j == S.name k) = false := by simp [hj]
      simp only [this, Bool.false_eq_true, ↓reduceIte, bne, Bool.not_false, Bool.true_and]
  simp only
  rw [hfun]
  obtain ⟨hsrt, hmem⟩ := foldl_cond_setAdd _ S.cfg.server [S.name k] (List.pairwise_singleton _ _)
  refine ⟨hsrt, ?_⟩
  rw [hmem]
  simp only [List.mem_singleton, Bool.and_eq_true, bne_iff_ne, ne_eq]

/-! ### (helper fx) `LedCommit` at a follower: a commit by `RunInv` -/

/-- An ack fact of `msgs`: `j` acknowledged `m` entries in `T`, whose leader is `ℓ`. -/
theorem ack_fact_acked {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {a : Fact} (ha : a ∈ S.msgs) (ht : a.type = go!"ack") :
    ∃ j ℓ T m, a = ackFactOf j ℓ T m ∧ σ.leader T = some ℓ ∧ σ.acked j T m := by
  rcases hS.facts a ha with ⟨src, dst, T, prev, pt, ents, lci, rfl, -⟩ | ⟨c, T, li, lt, rfl, -⟩ |
      ⟨j, c, T, rfl, -⟩ | h | ⟨i, j, rfl, -⟩ | ⟨c, T, li, lt, rfl, -⟩ | ⟨j, c, T, rfl, -⟩
  · exact absurd ht (by simp [aeFact])
  · exact absurd ht (by simp [voteFactOf])
  · exact absurd ht (by simp [grantFactOf])
  · exact h
  · exact absurd ht (by simp)
  · exact absurd ht (by simp [voteFactOf])
  · exact absurd ht (by simp [preGrantFactOf])

/-- Under `FixedCfg`, the latest configuration of every non-empty prefix of a leader log is the
bootstrap one, at index 1. -/
theorem lastCfgIdx_fixed {σ : PState} (hF : FixedCfg σ) {T c : Nat} {e : github_com.hashicorp.raft.proto.Entry} (he : ent (σ.llog T) 1 = some e)
    (hk : e.kind = kConfig) (hc : 1 ≤ c) : lastCfgIdx ((σ.llog T).take c) = 1 := by
  obtain ⟨hle, hor, hlast⟩ := lastCfgIdx_spec ((σ.llog T).take c)
  have hle' : lastCfgIdx ((σ.llog T).take c) ≤ c := Nat.le_trans hle (List.length_take_le _ _)
  rcases hor with h0 | ⟨e', he', hk'⟩
  · exfalso
    exact hlast 1 e (by omega) (by rw [ent_take _ _ _ hc]; exact he) hk
  · rw [ent_take _ _ _ hle'] at he'
    exact hF.2 T _ e' he' hk'

/-- A quorum of the checker's servers, as raft's servers. -/
theorem quorum_srvs {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) {X : SSet} (hX : X.Nodup) (hq : S.isQuorum X = true) (hXs : ∀ y ∈ X, y ∈ S.cfg.server) :
    σ.srvs.length < 2 * (σ.srvs.filter (fun j => decide (nameOf j ∈ X))).length := by
  unfold State.isQuorum at hq
  simp only [decide_eq_true_eq] at hq
  rw [hS.server_length hP] at hq
  have hsub : X ⊆ (σ.srvs.filter (fun j => decide (nameOf j ∈ X))).map nameOf := by
    intro y hy
    have h1 := hXs y hy
    rw [hS.cfg.1, hS.cfg.2.1] at h1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ((mem_setOf _ _).1 h1)
    exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using hy⟩, rfl⟩
  have := List.Nodup.length_le_of_subset hX hsub
  simp only [List.length_map] at this
  omega

/-- `LedCommit(n, c)` evaluates, for `c` within the node's log: false, or true with the leadership of the
entry's term recorded and a quorum of acks. -/
theorem ledCommit_cases {S : State} {k : Nat} {L : RLog} {c : Nat} (hlog : S.log[k]! = logOf L) (hc0 : 0 < c)
    (hcL : c ≤ L.length) :
    ∃ e, atE (S.log[k]!) c = .ok e ∧ (S.ledCommit k c = .ok false ∨
      (S.ledCommit k c = .ok true ∧ leadersHas S.leaders { server := S.name k, term := e.term } = true ∧
        S.isQuorum (S.acked k e.term c) = true)) := by
  obtain ⟨e, he, -⟩ := atE_logOf (L := L) (c := c) (by omega) hcL
  refine ⟨e, by rw [hlog]; exact he, ?_⟩
  unfold State.ledCommit
  have hle : decide ((c : Int) ≤ ((S.log[k]!).length : Int)) = true := by
    rw [hlog, logOf_length]; simp; omega
  rw [hlog] at hle ⊢
  simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he, ev_ok_bind, ev_pure]
  cases hl : leadersHas S.leaders { server := S.name k, term := e.term } <;>
    cases hq : S.isQuorum (S.acked k e.term c) <;> simp

/-- **`LedCommit(n, c)` at a node `i`, under `RunInv`**: the entry at `c` is of the term `te` of `C`'s entry
there, which `i` led, and `llog te [1..c]` is committed by the bootstrap configuration (index 1), admissible,
and in `C` (`CommitW`): the binding's quorum of acks are raft's acknowledgements of `te` (`FactOk`), `i`'s own
given (`hself`: `LeaderSelfAck`, or the flight's ack). -/
theorem ledCommitW {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) (hR : RunInv σ) {i : SID} {k : Nat} (hnode : SimNode S k i (V i)) {c : Nat}
    (hc0 : 0 < c) (hcL : c ≤ (V i).cur.log.length) (hLC : (V i).cur.log.take c = σ.C.take c)
    {e : HraftCheck.Entry} (he : atE (S.log[k]!) c = .ok e)
    (hlh : leadersHas S.leaders { server := S.name k, term := e.term } = true)
    (hq : S.isQuorum (S.acked k e.term c) = true)
    (hself : σ.leader (github_com.hashicorp.raft.proto.termAt σ.C c) = some i →
      ∃ m, c ≤ m ∧ σ.acked i (github_com.hashicorp.raft.proto.termAt σ.C c) m) :
    e.term = (github_com.hashicorp.raft.proto.termAt σ.C c : Int) ∧
      σ.leader (github_com.hashicorp.raft.proto.termAt σ.C c) = some i ∧
      CommitW σ (github_com.hashicorp.raft.proto.termAt σ.C c) c 1 := by
  generalize hte : github_com.hashicorp.raft.proto.termAt σ.C c = te at hself ⊢
  have hlog : S.log[k]! = logOf (V i).cur.log := get!_of hnode.2.2.2.2.2.1
  have hname : S.name k = nameOf i := get!_of hnode.1
  obtain ⟨e0, he0, het0⟩ := atE_logOf (L := (V i).cur.log) (c := c) (by omega) hcL
  rw [hlog, he0] at he
  have hee : e = e0 := by injection he with h; exact h.symm
  subst hee
  have het : e.term = (te : Int) := by rw [het0, termAt_of_take hLC (Nat.le_refl c), hte]
  refine ⟨het, ?_⟩
  rw [het, hname] at hlh
  rw [het] at hq
  -- the leadership
  obtain ⟨l, hl, hbeq⟩ := List.any_eq_true.1 hlh
  have hl' : l = { server := nameOf i, term := (te : Int) } := by simpa using hbeq
  subst hl'
  obtain ⟨ℓ, T, e1, hlT⟩ := hS.leaders _ hl
  simp only [LeaderRec.mk.injEq] at e1
  obtain ⟨e1a, e1b⟩ := e1
  have hℓ : ℓ = i := (ev_nameOf_inj e1a).symm
  have hT : T = te := by omega
  subst hℓ hT
  refine ⟨hlT, ?_⟩
  -- `C` and `llog te` agree up to `c`
  have hcC : c ≤ σ.C.length := by
    have := congrArg List.length hLC; simp only [List.length_take] at this; omega
  have hagC : agree σ.C (σ.llog T) c := by
    have := hP.2.2.1.2.2.2.1 c hc0 hcC
    rwa [hte] at this
  have hcl : c ≤ (σ.llog T).length := hagC.2.1
  have htl : github_com.hashicorp.raft.proto.termAt (σ.llog T) c = T := by
    rw [← agree_termAt hagC (Nat.le_refl c), hte]
  -- the bootstrap configuration
  obtain ⟨-, -, -, -, hg1, -⟩ := hP.2.1.1 T ℓ hlT
  have hgk : σ.g.kind = kConfig := hP.1.2.1
  have hcv : cfgValid σ.srvs (σ.cv σ.g.data) := hP.1.2.2.2.1
  have hnd : σ.srvs.Nodup := hP.1.2.2.1
  -- the quorum: the servers in `Acked`
  let X := S.acked k (T : Int) (c : Int)
  let Q := σ.srvs.filter (fun j => decide (nameOf j ∈ X))
  have hXs : ∀ y ∈ X, y ∈ S.cfg.server := by
    intro y hy
    rcases ((acked_mem S k (T : Int) (c : Int) y).2).1 hy with h | ⟨h, -⟩
    · rw [h, hname]; exact mem_server hS (hP.2.1.1 T ℓ hlT).1
    · exact h
  have hQlen := quorum_srvs hS hP (acked_mem S k (T : Int) (c : Int) "").1.nodup hq hXs
  have hcvl : (σ.cv σ.g.data).length ≤ σ.srvs.length :=
    List.Nodup.length_le_of_subset hcv.2.1 hcv.2.2
  refine ⟨⟨by rw [hlT]; simp, hc0, hcl, htl, σ.g, hg1, hgk, Q, ⟨hnd.sublist List.filter_sublist,
      fun j hj => hR.1.1 j (List.mem_filter.1 hj).1, Nat.lt_of_le_of_lt hcvl hQlen⟩, ?_⟩,
    ⟨c, Nat.le_refl c, hcl, Or.inl (lastCfgIdx_fixed hR.1 hg1 hgk hc0).symm⟩, hagC⟩
  intro j hj
  have hjX : nameOf j ∈ X := by simpa using (List.mem_filter.1 hj).2
  rcases ((acked_mem S k (T : Int) (c : Int) (nameOf j)).2).1 hjX with h | ⟨-, -, h⟩
  · rw [hname] at h
    have hji : j = ℓ := ev_nameOf_inj h
    subst hji
    exact hself hlT
  · obtain ⟨a, ha, hab⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hab
    obtain ⟨j', ℓ', T', m, rfl, -, hack⟩ := ack_fact_acked hS ha h1
    simp only [ackFactOf] at h2 h4 h5
    have hjj : j' = j := ev_nameOf_inj h2
    have hTT : T' = T := by omega
    subst hjj hTT
    exact ⟨m, by omega, hack⟩

/-- `RecordedIn(l, c, t)` (B 232-235) evaluates, and holds exactly when `chain` and a summary of a
term `≤ t` cover `c` (the prefixes agreeing, both `C`'s). -/
theorem recordedIn_eval {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {L : RLog} {c T : Nat} (hc0 : 0 < c) (hcL : c ≤ L.length) (hLC : L.take c = σ.C.take c) :
    ∃ b, S.recordedIn (logOf L) c T = .ok b ∧ (b = true ↔ (c ≤ S.chain.length ∧
      ∃ p ∈ S.termLen, p.1 ≤ (T : Int) ∧ (c : Int) ≤ p.2)) := by
  obtain ⟨L0, hch, hpre⟩ := hS.chain
  unfold State.recordedIn
  by_cases hcc : c ≤ S.chain.length
  · have h1 : ((c : Int) ≤ ((logOf L).length : Int) ∧ (c : Int) ≤ (S.chain.length : Int)) := by
      rw [logOf_length]; omega
    simp only [h1, not_true_eq_false, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    cases hany : S.termLen.any (fun p => decide (p.1 ≤ (T : Int)) && decide (p.2 ≥ (c : Int))) with
    | false =>
      refine ⟨false, by simp, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ ⟨p, hp, h1, h2⟩
      have := List.any_eq_false.1 hany p hp
      simp [h1] at this; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hL0 : c ≤ L0.length := by rw [hch, logOf_length] at hcc; exact hcc
      rw [hch, subSeq_logOf (by omega) hL0, subSeq_logOf (by omega) hcL, ev_ok_bind, ev_ok_bind]
      refine ⟨true, ?_, ?_⟩
      · show Except.ok (entriesEqual _ _) = _
        rw [(ev_entriesEqual_iff _ _).2]
        obtain ⟨t, ht⟩ := hpre
        rw [hLC, ← ht, List.take_append_of_le_length hL0]
      · simp only [true_iff]
        refine ⟨by rw [logOf_length]; exact hL0, ?_⟩
        obtain ⟨p, hp, hp1⟩ := List.any_eq_true.1 hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1
        exact ⟨p, hp, hp1.1, hp1.2⟩
  · have h1 : ¬ ((c : Int) ≤ ((logOf L).length : Int) ∧ (c : Int) ≤ (S.chain.length : Int)) := by omega
    refine ⟨false, ?_, ?_⟩
    · simp only [h1, not_false_eq_true, decide_true, Bool.not_true]; rfl
    · simp only [Bool.false_eq_true, false_iff, not_and]; intro h; exact absurd h hcc

/-! ## The successor of a commit, under `Sim` -/

theorem logOf_C_take_length {σ : PState} {c : Nat} (h : c ≤ σ.C.length) : (logOf (σ.C.take c)).length = c := by
  rw [logOf_length, List.length_take]; omega

/-- `chain'` is a reported prefix of `C`, at least `chain` and the commit. -/
theorem chainNext_ok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {c : Nat} (hc : c ≤ σ.C.length) :
    (∃ L, chainNext S (logOf (σ.C.take c)) = logOf L ∧ L <+: σ.C) ∧
      S.chain.length ≤ (chainNext S (logOf (σ.C.take c))).length ∧
      c ≤ (chainNext S (logOf (σ.C.take c))).length := by
  obtain ⟨L0, hch, hpre⟩ := hS.chain
  have hl := logOf_C_take_length hc
  unfold chainNext
  by_cases h : (logOf (σ.C.take c)).length > S.chain.length
  · rw [if_pos h]
    exact ⟨⟨σ.C.take c, rfl, List.take_prefix _ _⟩, by omega, by omega⟩
  · rw [if_neg h]
    exact ⟨⟨L0, hch, hpre⟩, Nat.le_refl _, by omega⟩

/-- A node reported leader holds its stores' log, an announced append on top. -/
theorem cur_log_ext {v : NodeV} (h : ∀ w, v.ann = some w →
      (∀ mn mx, w ≠ .del mn mx) ∧ (∀ f es, w = .store f es → f = v.dur.log.length + 1)) :
    ∃ X, v.cur.log = v.dur.log ++ X := by
  unfold NodeV.cur Dur.after
  cases ha : v.ann with
  | none => exact ⟨[], by simp⟩
  | some w =>
    obtain ⟨h1, h2⟩ := h w ha
    cases w with
    | term t => exact ⟨[], by simp [Write.apply]⟩
    | vterm t => exact ⟨[], by simp [Write.apply]⟩
    | vcand c => exact ⟨[], by simp [Write.apply]⟩
    | store f es =>
      have hf := h2 f es rfl
      exact ⟨es, by simp [Write.apply, hf]⟩
    | del mn mx => exact absurd rfl (h1 mn mx)

/-- **`LeaderCompleteness` for a commit** (B 692-695): every node reported leader of a term above the
commit's term holds the committed prefix (its stores hold its leader log, `I3`, which holds every
earlier recorded commit, `ILC`). -/
theorem lc_ok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hC : SimC S σ V) (hP : PInv σ) {c T0 k' p : Nat} (hcom : CommitW σ T0 k' p) (hck : c ≤ k') {ct : Int}
    (hct : (T0 : Int) ≤ ct) :
    ∀ j : Nat, j < S.cfg.server.length → S.role[j]! = leader → ct < S.currentTerm[j]! →
      isPrefix (logOf (σ.C.take c)) (S.log[j]!) = .ok true := by
  intro j hj hr hlt
  obtain ⟨x, hx, hn⟩ := hS.node_at hj
  have hrole : (V x).role = leader := by rw [← get!_of hn.2.2.2.2.2.2.2.2.2.1]; exact hr
  have hcterm : S.currentTerm[j]! = ((V x).cur.term : Int) := get!_of hn.2.2.1
  have hlog : S.log[j]! = logOf (V x).cur.log := get!_of hn.2.2.2.2.2.1
  obtain ⟨_, hlead, hdl⟩ := hS.leaderOk x hx hrole
  have hT : T0 < (V x).cur.term := by omega
  obtain ⟨hk0, hkl, htk⟩ := commitW_later hP hcom hT (by rw [hlead]; simp)
  obtain ⟨X, hX⟩ := cur_log_ext (hS.leadAnn hx hrole)
  rw [hlog]
  apply isPrefix_C_take
  · rw [hX, List.length_append, hdl]; omega
  · rw [hX, List.take_append_of_le_length (by rw [hdl]; omega), hdl]
    exact take_eq_of_take_eq htk hck

/-- **`CommittedEntriesPreserved` for a commit** (B 700-701): the node's log holds `chain'` up to its
new committed length (both within its durable prefix, which is `C`'s: `I4`, `SimC.curDur`, `IDur`). -/
theorem cep_ok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hC : SimC S σ V) (hP : PInv σ) {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hnode : SimNode S k i (V i))
    {c : Nat} (hcd : c ≤ (σ.srv i).dur.1) :
    k < S.srvLen.length ∧
    (do isPrefix (← subSeq (chainNext S (logOf (σ.C.take c))) 1
      (imax (S.srvLen[k]!) (logOf (σ.C.take c)).length)) (logOf (V i).cur.log)) = .ok true := by
  obtain ⟨n, hsl, hnc, hnd⟩ := hS.srvLen i hi k hnode.1
  obtain ⟨_, hdC, _⟩ := dur_agree_C hP hi
  have hcC : c ≤ σ.C.length := by omega
  have hl := logOf_C_take_length hcC
  refine ⟨getElem?_lt hsl, ?_⟩
  rw [get!_of hsl, hl]
  obtain ⟨⟨L', hL', hpre'⟩, hge, hgc⟩ := chainNext_ok hS hcC
  have hmax : imax (n : Int) (c : Int) = ((max n c : Nat) : Int) := by unfold imax; split <;> omega
  rw [hmax, hL']
  have hsd : max n c ≤ (σ.srv i).dur.1 := by omega
  obtain ⟨hsL, _, hst⟩ := cur_take_C hP hi (hS.log i hi) (hC.curDur' hP hi (hS.log i hi)) hsd
  have hL'len : max n c ≤ L'.length := by
    have := hge; rw [hL', logOf_length] at this hgc; omega
  apply prefix_chain_ok L' (V i).cur.log _ (by omega) (by omega)
  simp only [Int.toNat_natCast]
  obtain ⟨t, ht⟩ := hpre'
  rw [hst, ← ht, List.take_append_of_le_length hL'len]

/-- The flights kept or cleared, each still a fact (or of a term left), as the facts grow. -/
theorem SimC.flight_sub {S S' : State} {σ : PState} {V V' : SID → NodeV} (h : SimC S σ V)
    (hmsg : S.msgs ⊆ S'.msgs) (hVf : ∀ j m, (V' j).flight = some m → (V j).flight = some m)
    (hcur : ∀ j, (V' j).cur = (V j).cur) :
    ∀ j ∈ σ.srvs, ∀ m, (V' j).flight = some m →
      m.type = go!"append" ∧ m.dst = nameOf j ∧ (m ∈ S'.msgs ∨ m.term < ((V' j).cur.term : Int)) := by
  intro j hj m hm
  obtain ⟨h1, h2, h3⟩ := h.flightOk j hj m (hVf j m hm)
  refine ⟨h1, h2, ?_⟩
  rw [hcur j]
  rcases h3 with h3 | h3
  · exact Or.inl (hmsg h3)
  · exact Or.inr h3

/-- The view with node `i`'s flight cleared or kept (`f`): its flights are the old ones, or none. -/
theorem updFlight_sub (V : SID → NodeV) (i : SID) (j : SID) (m : Fact)
    (h : (upd V i { V i with flight := none } j).flight = some m) : (V j).flight = some m := by
  by_cases hj : j = i
  · subst hj; rw [upd_eq] at h; cases h
  · rw [upd_neq _ _ _ _ hj] at h; exact h

/-- (helper sf) A node's term reaches every term it leads (`cand`, `IVotes`), through its stores. -/
theorem leader_le_cur {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hC : SimC S σ V) (hP : PInv σ) {i : SID} (hi : i ∈ σ.srvs) {T : Nat} (hl : σ.leader T = some i) :
    T ≤ (V i).cur.term := by
  have hP' := hP
  unfold PInv at hP'
  obtain ⟨-, hLead, -, -, hVotes, -⟩ := hP'
  unfold ILeaders at hLead
  unfold IVotes at hVotes
  obtain ⟨_, _, _, _, _, _, _, hcand, _⟩ := hLead.1 T i hl
  have h1 := (hVotes.2.2 i T _ hcand).2.2.1
  have h2 := (hS.term i hi).1
  have h3 := hC.curTerm i hi
  omega

/-- **`Sim` and `SimC` after a commit step** (the binding's successor with `Track`'s `chain'`,
`termLen'`, `srvLen'`): the new facts true, the commit `c ≤ dur.1` covered by a recorded commit of a
term `≤` the step's commit term, the node's new commit index `c` or its old one. -/
theorem commit_post {cfg : Config} {S X : State} {σ : PState} {V V' : SID → NodeV} (hS : Sim cfg S σ V)
    (hC : SimC S σ V) (hP : PInv σ) {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hnode : SimNode S k i (V i))
    {c : Nat} (hc0 : 0 < c) (hcd : c ≤ (σ.srv i).dur.1) {ct old : Int}
    (hold1 : S.termLen.has ct = true → (ct, old) ∈ S.termLen) (hold0 : S.termLen.has ct = false → old = 0)
    (hcom : ∃ T0 k' p : Nat, (T0 : Int) ≤ ct ∧ c ≤ k' ∧ CommitW σ T0 k' p)
    (hcfg : X.cfg = S.cfg) (hch : X.chain = chainNext S (logOf (σ.C.take c)))
    (htl : X.termLen = S.termLen.with ct (imax old (logOf (σ.C.take c)).length))
    (hsl : X.srvLen = setInt S.srvLen k (imax (S.srvLen[k]!) (logOf (σ.C.take c)).length))
    (hl : X.leaders = S.leaders) (hv : X.votes = S.votes) (hll : X.ledLog = S.ledLog) (hvi : X.viol = S.viol)
    (htn : X.tn = S.tn) (hct : X.currentTerm = S.currentTerm)
    (hmsgs : ∀ m ∈ X.msgs, m ∈ S.msgs ∨ FactOk σ m) (hmsup : S.msgs ⊆ X.msgs)
    (hV : ∀ j, (V' j).dur = (V j).dur ∧ (V' j).ann = (V j).ann ∧ (V' j).role = (V j).role)
    (hnodes : ∀ j ∈ σ.srvs, ∃ k, SimNode X k j (V' j))
    (hciK : ∃ cn : Nat, X.commitIndex[k]? = some (cn : Int) ∧ (cn ≤ c ∨ S.commitIndex[k]? = some (cn : Int)))
    (hciO : ∀ k', k' ≠ k → X.commitIndex[k']? = S.commitIndex[k']?)
    (hcf : X.confirmed.length = S.confirmed.length)
    (hVf : ∀ j m, (V' j).flight = some m → (V j).flight = some m)
    (hfind : ∀ q, S.termLen.find? (fun p => p.1 == ct) = some q → q.2 ≤ old)
    (hctk : ct ≤ ((V i).cur.term : Int)) (hown : OwnOk X σ V') :
    Sim cfg X σ V' ∧ SimC X σ V' := by
  obtain ⟨_, hdC, _⟩ := dur_agree_C hP hi
  have hcC : c ≤ σ.C.length := by omega
  have hlen := logOf_C_take_length hcC
  obtain ⟨⟨L', hL', hpre'⟩, hge, hgc⟩ := chainNext_ok hS hcC
  have hcur : ∀ j, (V' j).cur = (V j).cur := by
    intro j; unfold NodeV.cur; rw [(hV j).1, (hV j).2.1]
  have hC' : SimC X σ V' := by
    have hTL : TLGrows S.termLen X.termLen := by
      rw [htl]
      exact termFn_with_grows _ _ _ (fun q hq => by have := hfind q hq; unfold imax; split <;> omega)
    have hCH : S.chain.length ≤ X.chain.length := by rw [hch]; exact hge
    refine ⟨?_, ?_, ?_, by rw [hcfg, hcf]; exact hC.confLen, hC.flight_sub hmsup hVf hcur, ?_,
      hC.curTerm_congr (fun j => (hV j).1) (fun j => (hV j).2.1)⟩
    rotate_left 3
    · intro k1
      have hctX : X.currentTerm[k1]! = S.currentTerm[k1]! := by rw [hct]
      rw [hctX]
      by_cases hk1 : k1 = k
      · subst hk1
        obtain ⟨cn, hcn, hor⟩ := hciK
        rw [get!_of hcn]
        rcases hor with hle | hold'
        · by_cases cn0 : cn = 0
          · left; omega
          · right
            have hk : S.currentTerm[k1]! = ((V i).cur.term : Int) := get!_of hnode.2.2.1
            refine ⟨by rw [hch]; omega, (ct, imax old (logOf (σ.C.take c)).length), ?_, ?_, ?_⟩
            · rw [htl]; exact mem_termFn_with_self _ _ _
            · show ct ≤ S.currentTerm[k1]!; omega
            · show (cn : Int) ≤ imax old (logOf (σ.C.take c)).length; rw [hlen]; unfold imax; split <;> omega
        · have := hC.cidxRec k1
          rw [get!_of hold'] at this
          exact this.grow hCH hTL
      · have e : X.commitIndex[k1]! = S.commitIndex[k1]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, hciO k1 hk1]
        rw [e]
        exact (hC.cidxRec k1).grow hCH hTL
    · intro j hj k1 hk1
      rw [hcfg] at hk1
      rw [hch]
      by_cases hjk : k1 = k
      · subst hjk
        have hji : j = i := by
          have := hnode.1.symm.trans hk1
          exact (ev_nameOf_inj (Option.some.inj this)).symm
        subst hji
        obtain ⟨cn, hcn, hor⟩ := hciK
        refine ⟨cn, hcn, ?_⟩
        rcases hor with h | h
        · exact ⟨by omega, by omega⟩
        · obtain ⟨c0, hc0', hc0c, hc0d⟩ := hC.commitOk j hj k1 hk1
          rw [h] at hc0'
          have : cn = c0 := by injection hc0' with e; omega
          subst this
          exact ⟨by omega, hc0d⟩
      · rw [hciO k1 hjk]
        obtain ⟨c0, hc0', hc0c, hc0d⟩ := hC.commitOk j hj k1 hk1
        exact ⟨c0, hc0', by omega, hc0d⟩
    · intro j hj; exact (hC.annCut j hj).congr (hV j).2.1 (hV j).1
    · intro l hlm ho
      rw [hl] at hlm; rw [over_congr hct] at ho; rw [hll]
      exact hC.ledHas l hlm ho
  exact ⟨{
      cfg := by rw [hcfg]; exact hS.cfg
      nodes := hnodes
      log := fun j hj => by rw [(hV j).1]; exact hS.log j hj
      term := fun j hj => by rw [(hV j).1]; exact hS.term j hj
      facts := by
        intro m hm
        rcases hmsgs m hm with h | h
        · exact hS.facts m h
        · exact h
      leaders := by rw [hl]; exact hS.leaders
      votes := by
        rw [hv]
        intro vr hvr
        obtain ⟨j, c', T, h1, h2⟩ := hS.votes vr hvr
        exact ⟨j, c', T, h1, by rw [(hV j).1, (hV j).2.1]; exact h2⟩
      ledLog := by
        rw [hll]
        intro p hp
        obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp
        refine ⟨ℓ, T, h1, h2, ?_⟩
        rcases h3 with h3 | ⟨f, es, a1, a2, a3, a4⟩
        · exact Or.inl h3
        · exact Or.inr ⟨f, es, by rw [(hV ℓ).2.1]; exact a1, a2.congr (hV ℓ).2.1 (hV ℓ).1,
            by rw [(hV ℓ).1]; exact a3, a4⟩
      logs := hS.logs.keep (fun j => (hV j).1) (fun j => (hV j).2.1)
        (fun j h => Or.inl (by rw [← (hV j).2.2]; exact h)) (fun p hp => Or.inl (by rw [← hll]; exact hp))
        (by rw [hll]; exact hS.logs.ledSorted)
      chain := by rw [hch]; exact ⟨L', hL', hpre'⟩
      termLen := by
        rw [htl, hch, hlen]
        intro x hx
        rcases mem_termFn_with _ _ _ _ hx with rfl | hx
        · by_cases hoc : old ≥ (c : Int)
          · have hmx : imax old (c : Int) = old := by unfold imax; rw [if_pos hoc]
            rw [hmx]
            cases hh : S.termLen.has ct with
            | false => have := hold0 hh; omega
            | true =>
              obtain ⟨h1, h2⟩ := hS.termLen _ (hold1 hh)
              exact ⟨by omega, h2⟩
          · have hmx : imax old (c : Int) = c := by unfold imax; rw [if_neg hoc]
            rw [hmx]
            obtain ⟨T0, k', p, h1, h2, h3⟩ := hcom
            exact ⟨by omega, T0, k', p, h1, by omega, h3⟩
        · obtain ⟨h1, h2⟩ := hS.termLen x hx
          exact ⟨by omega, h2⟩
      viol := by rw [hvi]; exact hS.viol
      leaderOk := by
        intro j hj hr
        rw [(hV j).2.2] at hr
        rw [hcur j, hl, (hV j).1]
        exact hS.leaderOk j hj hr
      srvLen := by
        intro j hj k1 hk1
        rw [hcfg] at hk1
        rw [hsl, hch]
        by_cases hjk : k1 = k
        · subst hjk
          have hji : j = i := by
            have := hnode.1.symm.trans hk1
            exact (ev_nameOf_inj (Option.some.inj this)).symm
          subst hji
          obtain ⟨n, hsn, hnc, hnd⟩ := hS.srvLen j hj k1 hk1
          refine ⟨max n c, ?_, by omega, by omega⟩
          rw [setInt_get?_self hsn, get!_of hsn, hlen]
          congr 1; unfold imax; split <;> omega
        · obtain ⟨n, hsn, hnc, hnd⟩ := hS.srvLen j hj k1 hk1
          refine ⟨n, ?_, by omega, hnd⟩
          rw [setInt_get?_ne _ _ hjk]; exact hsn
      voteRec := by
        intro j hj
        rw [hcur j, hv]; exact hS.voteRec j hj
      tn := by
        rw [htn]
        intro n hn
        obtain ⟨m, hm, h1, h2⟩ := hS.tn n hn
        exact ⟨m, hmsup hm, h1, h2⟩
      com := hC'
      own := hown }, hC'⟩

/-! ## rpc.send of an append or a heartbeat -/

namespace C

/-- **rpc.send, an append or heartbeat** (B 306-330: `FromLed` + `SendAppendWithCommit`; the replicator
and the heartbeat goroutine; supersedes `Sim/Defs.lean`'s `sim_sendAppend.law`): the node leads `T`
(reported, and raft's `leaderIs`), the request is a valid AppendEntries of `T` (raft's `aeValid`: the
fork's `replicateTo` sends only after checking it still leads `T`), and its `LeaderCommitIndex`, within
the node's durable prefix (raft's `durLb`, the `commitIndex` cell's coupling), is recorded already
(`RecOk`, `0` included: R4's follower `cidxProv`, through R5's `fseen` of the request that carried it)
or a leader commit of a term `≤ T` (`LedOk`: R4's leader `cidxProv`). The send's token: the commit
recorded at `T`, or the term over (no fact added). -/
abbrev sim_sendAppend.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (kind : Str)
    (T prev pt : Nat) (ents : RLog) (lci : Nat),
    Sim cfg S σ V → SimC S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → j ∈ σ.srvs → j ≠ i →
    (kind = go!"append" ∨ kind = go!"heartbeat") →
    ⟨nameOf i, (T : Int)⟩ ∈ S.leaders → σ.leader T = some i → AEok σ T prev pt ents lci →
    lci ≤ (σ.srv i).dur.1 →
    (S.over T = true ∨ RecOk S T lci ∨ ∃ T', T' ≤ T ∧ LedOk S σ i T' lci) →
    ∃ S', Takes S (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) S' ∧
      Sim cfg S' σ V ∧ SimC S' σ V ∧ (S'.over T = true ∨ RecOk S' T lci)

end C

/-- `StateMachineSafety` is not tested off an `fsm.apply`. -/
theorem smsBad_off {ev : Event} {e : Str} (hE : ev.e_ = .ok e) (h : e ≠ go!"fsm.apply") (X : State) :
    X.stateMachineSafetyBad ev = .ok false := by
  unfold State.stateMachineSafetyBad
  simp [hE, beq_false_of_ne h]

/-- The ack tokens of `AckQuorum` survive `GC`. -/
theorem AckQuorum.mono {S S' : State} {σ : PState} {i : SID} {T c : Nat} (h : AckQuorum S σ i T c)
    (ht : ∀ t, TokOk S t → TokOk S' t) : AckQuorum S' σ i T c := by
  obtain ⟨Q, hnd, hQ, hlen⟩ := h
  refine ⟨Q, hnd, fun j hj => ?_, hlen⟩
  obtain ⟨h1, h2, m, h3, h4⟩ := hQ j hj
  exact ⟨h1, h2, m, h3, ht _ h4⟩

/-- A leader log in the checker is a reported extension of raft's. -/
theorem ledLog_get {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {T : Nat} {l : List HraftCheck.Entry} (hm : ((T : Int), l) ∈ S.ledLog) :
    ∃ LL, l = logOf LL ∧ σ.llog T <+: LL := by
  obtain ⟨ℓ, T', h1, _, h3⟩ := hS.ledLog _ hm
  have hT : T' = T := by simp at h1; omega
  subst hT
  rcases h3 with h3 | ⟨_, es, _, _, _, h3⟩
  · exact ⟨_, h3, List.prefix_refl _⟩
  · exact ⟨_, h3, List.prefix_append _ _⟩

/-- An AppendEntries' commit within the leader log is `C`'s. -/
theorem AEok.lci_C {σ : PState} (hP : PInv σ) {T prev pt : Nat} {ents : RLog} {lci : Nat}
    (hae : AEok σ T prev pt ents lci) (h0 : 0 < lci) :
    lci ≤ (σ.llog T).length ∧ lci ≤ σ.C.length ∧ (σ.llog T).take lci = σ.C.take lci ∧
      ∃ T' k' p', T' ≤ T ∧ lci ≤ k' ∧ σ.commits T' k' p' := by
  obtain ⟨_, _, _, _, _, hl⟩ := hae
  rcases hl with h | ⟨⟨T', k', p', hT, hk, hcom, hag⟩, _⟩
  · omega
  · obtain ⟨hkC, _, htC⟩ := commits_C hP hcom
    obtain ⟨h1, _, h3⟩ := hag
    refine ⟨h1, by omega, ?_, T', k', p', hT, hk, hcom⟩
    rw [h3, take_eq_of_take_eq htC hk]

theorem C.sim_sendAppend : C.sim_sendAppend.law := by
  intro cfg S σ V i j kind T prev pt ents lci hS hC hP hi hready hj hji hkind hled hlead hae hcd hwhy
  refine takes_of_step (fun S' => Sim cfg S' σ V ∧ SimC S' σ V ∧ (S'.over T = true ∨ RecOk S' T lci)) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, ⟨l0, ms0, d0, hfr⟩, -⟩ := gc_reach hS hP hstar
  have hC1 := hS1.com
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  obtain ⟨kj, hkj⟩ := hS1.nodes j hj
  have hposj : S₁.pos (nameOf j) = kj := pos_of_getElem? (server_nodup hS1) hkj.1
  have hkb : kind = go!"append" ∨ kind = go!"heartbeat" := hkind
  have he : (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))).e_ = .ok go!"rpc.send" :=
    Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))).node_ = .ok (nameOf i) :=
    Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))).kind_ = .ok kind :=
    Event.kind_of _ rfl (by bits)
  have hpe : (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))).peer_ = .ok (nameOf j) :=
    Event.peer_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))).req_ =
      .ok (aeReqOf T prev pt ents lci) := Event.req_of _ rfl (by bits)
  have hrt : (aeReqOf T prev pt ents lci).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrp : (aeReqOf T prev pt ents lci).prevLogIndex_ = .ok (prev : Int) := Req.prevLogIndex_of _ rfl (by bits)
  have hrpt : (aeReqOf T prev pt ents lci).prevLogTerm_ = .ok (pt : Int) := Req.prevLogTerm_of _ rfl (by bits)
  have hre : (aeReqOf T prev pt ents lci).entries_ = .ok (logOf ents) := Req.entries_of _ rfl (by bits)
  have hrc : (aeReqOf T prev pt ents lci).commit_ = .ok (lci : Int) := Req.commit_of _ rfl (by bits)
  have hrd : S₁.ready.has (nameOf i) = true := by
    rw [hfr]; unfold SSet.has; simpa using hready
  have hkv : (kind == go!"vote") = false := by rcases hkb with rfl | rfl <;> decide
  have hkp : (kind == go!"prevote") = false := by rcases hkb with rfl | rfl <;> decide
  have hkt : (kind == go!"timeoutnow") = false := by rcases hkb with rfl | rfl <;> decide
  have hks : (kind == go!"snapshot") = false := by rcases hkb with rfl | rfl <;> decide
  have hka : ((kind == go!"heartbeat") || (kind == go!"append")) = true := by rcases hkb with rfl | rfl <;> decide
  have hka' : ((kind == go!"append") || (kind == go!"heartbeat")) = true := by rcases hkb with rfl | rfl <;> decide
  have hled1 : ⟨nameOf i, (T : Int)⟩ ∈ S₁.leaders := by rw [hfr]; exact hled
  have haf : appendFact (nameOf i) (nameOf j) (aeReqOf T prev pt ents lci) = .ok (aeFact i j T prev pt ents lci) := by
    simp only [appendFact, hrt, hrp, hrpt, hre, hrc, ev_ok_bind, ev_pure]; rfl
  have hfo : FactOk σ (aeFact i j T prev pt ents lci) := Or.inl ⟨i, j, T, prev, pt, ents, lci, rfl, hlead, hj, hae⟩
  -- the parts that do not depend on the commit
  have hrep : ∀ ns : State, ∃ D, S₁.replied ns (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
      .ok { ns with done := D } := by
    intro ns
    simp +decide only [State.replied, State.repliedDone, State.repliedPending, he, hkd, hn, hpe, hrq, haf, hposj,
      hka', HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte, Int.natCast_nonneg,
      decide_true, str_beq, orM_ok_ok, Bool.or_eq_true, beq_iff_eq]
    rcases hkb with rfl | rfl <;> simp +decide <;> exact ⟨_, rfl⟩
  have htn : S₁.stepTn (nameOf i) go!"rpc.send" (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
      .ok S₁.tn := by
    simp +decide only [State.stepTn, HraftCheck.andM, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  have hj' : S₁.stepJunk (nameOf i) go!"rpc.send" k (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
      .ok S₁.junk := by
    simp +decide only [State.stepJunk, State.replaces, he, HraftCheck.andM, bind, Except.bind, pure, Except.pure,
      ↓reduceIte]
  have hno : ∃ notes, S₁.notes (nameOf i) (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
      .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, he, hkd, hkt, str_beq, ev_ok_bind, ev_pure,
      andM_false, andM_true, Bool.false_eq_true, ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok,
      replaces_false he (by decide)]
    rcases hkb with rfl | rfl <;> simp +decide <;> exact ⟨_, rfl⟩
  obtain ⟨notes, hno⟩ := hno
  have hviol1 : violated S₁ = [] := violated_nil hS1
  cases hov : S₁.over T with
  | true =>
    -- the term is over: no step
    have hb : S₁.bind (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) = .ok (some S₁) := by
      simp +decide only [State.bind, State.send, he, hn, hk, hrd, hkd, hkv, hkp, hkt, hka, hrq, hrt, hov,
        bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    have hrec : S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
        .ok {} := by
      simp +decide only [State.commitRecOf, he, hkd, hrq, hrt, hov, hka, HraftCheck.andM, HraftCheck.orM, bind,
        Except.bind, pure, Except.pure, ↓reduceIte, str_beq, orM_ok_ok]
      rcases hkb with rfl | rfl <;> simp +decide [hov]
    obtain ⟨D, hr⟩ := hrep S₁
    have ht := track_quiet (ns := { S₁ with done := D }) hrec hk he (by decide) (by decide) rfl rfl rfl hsnap hsnap
      hbase rfl
    have hst := step_eq he (by decide) hb hn hr ht htn hk hj' hno
    refine ⟨_, _, hst, ?_⟩
    have key : ∀ X : State, NodeEq S₁ X → X.msgs = S₁.msgs → X.leaders = S₁.leaders → X.votes = S₁.votes →
        X.ledLog = S₁.ledLog → X.chain = S₁.chain → X.viol = S₁.viol → X.tn = S₁.tn →
        X.commitIndex = S₁.commitIndex → X.confirmed = S₁.confirmed →
        violated X = [] ∧ Sim cfg X σ V ∧ SimC X σ V ∧ (X.over T = true ∨ RecOk X T lci) := by
      intro X hN hm hl hv hll hch hvi htn' hci hcf
      have hpost := post_same hS1 hN hm hl hv hll hch hvi htn'
      exact ⟨hpost.1, hpost.2, hpost.2.com, Or.inl (by rw [over_congr hN.currentTerm]; exact hov)⟩
    exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | false =>
    -- the leader log of `T`
    have hhas : S₁.ledLog.has T = true := hC1.ledHas _ hled1 hov
    obtain ⟨l, hget, hlm⟩ := termFn_get_of_has _ _ hhas
    obtain ⟨LL, hl, hpre⟩ := ledLog_get hS1 hlm
    have hae0 := hae
    obtain ⟨hlT, hlen, hp0, hp1, hents, hlciw⟩ := hae
    have hpreLen := hpre.length_le
    have hlen' : ((prev : Int) + ((logOf ents).length : Int) ≤ (l.length : Int)) := by
      rw [hl, logOf_length, logOf_length]; omega
    have hpt' : (pt : Int) = HraftCheck.termAt l prev := by
      rw [hl, termAt_logOf]
      by_cases h0 : prev = 0
      · subst h0; rw [hp0 rfl]; simp [github_com.hashicorp.raft.proto.termAt, ent]
      · obtain ⟨t, ht⟩ := hpre
        have : github_com.hashicorp.raft.proto.termAt LL prev = github_com.hashicorp.raft.proto.termAt (σ.llog T) prev := by
          rw [← ht]; exact termAt_of_take (n := (σ.llog T).length) (by rw [List.take_append_of_le_length (Nat.le_refl _)]) (by omega)
        rw [this, hp1 (by omega)]
    have hsl : subSeq l ((prev : Int) + 1) ((prev : Int) + ((logOf ents).length : Int)) = .ok (logOf ents) := by
      rw [hl, logOf_length]
      apply subSeq_slice (by omega)
      rw [hents]
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
        rw [List.length_drop]; rw [List.length_take, List.length_drop] at *; omega)]
      rw [List.length_take, List.length_drop]
      congr 1; omega
    have hlh : leadersHas S₁.leaders { server := nameOf i, term := (T : Int) } = true :=
      List.any_eq_true.2 ⟨_, hled1, beq_self_eq_true _⟩
    have hpeer : (nameOf j == nameOf i) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hji (nameOf_inj e)
    have hpt'' : HraftCheck.termAt l prev = (pt : Int) := hpt'.symm
    have hlenD : decide ((prev : Int) + ((logOf ents).length : Int) ≤ (l.length : Int)) = true := decide_eq_true hlen'
    -- no commit sent (`SendCommits` false): the fact added
    have hfl0 : S₁.sendCommits l (lci : Int) (T : Int) = .ok false → RecOk S₁ T lci →
        ∃ S' notes, S₁.step (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
          .ok (some (S', notes)) ∧ violated S' = [] ∧
          (Sim cfg S' σ V ∧ SimC S' σ V ∧ (S'.over T = true ∨ RecOk S' T lci)) := by
      intro hsc hro
      have hb : S₁.bind (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
          .ok (some { S₁ with msgs := factsAdd S₁.msgs (aeFact i j T prev pt ents lci) }) := by
        simp +decide only [State.bind, State.send, State.fromLed, State.sendAppendWithCommit, he, hn, hk, hrd, hkd, hkv,
          hkp, hkt, hka, hrq, hrt, hov, hlh, hhas, hpe, hpeer, hget, hrp, hre, hrpt, hrc, hsc, haf, hsl, hpt'',
          entriesEqual_refl, hlenD, bne_self_eq_false, bind, Except.bind, pure, Except.pure, ↓reduceIte,
          Bool.not_true, Bool.not_false, Bool.false_eq_true]
      have hrec : S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
          .ok {} := by
        simp +decide only [State.commitRecOf, he, hkd, hrq, hrt, hrc, hov, hget, hsc, HraftCheck.andM, HraftCheck.orM,
          bind, Except.bind, pure, Except.pure, ↓reduceIte, str_beq, orM_ok_ok]
        rcases hkb with rfl | rfl <;> simp +decide [hov, hget, hsc]
      obtain ⟨D, hr⟩ := hrep { S₁ with msgs := factsAdd S₁.msgs (aeFact i j T prev pt ents lci) }
      have ht := track_quiet (ns := { { S₁ with msgs := factsAdd S₁.msgs (aeFact i j T prev pt ents lci) } with done := D })
        hrec hk he (by decide) (by decide) rfl rfl rfl hsnap hsnap hbase rfl
      have hst := step_eq he (by decide) hb hn hr ht htn hk hj' hno
      refine ⟨_, _, hst, ?_⟩
      have hms : ∀ m ∈ factsAdd S₁.msgs (aeFact i j T prev pt ents lci), FactOk σ m := by
        intro m hm'
        rcases (mem_factsAdd _ _ _).mp hm' with h | h
        · exact hS1.facts m h
        · rw [h]; exact hfo
      have hsub : S₁.msgs ⊆ factsAdd S₁.msgs (aeFact i j T prev pt ents lci) :=
        fun m hm' => (mem_factsAdd _ _ _).mpr (Or.inl hm')
      have key : ∀ X : State, NodeEq S₁ X → X.msgs = factsAdd S₁.msgs (aeFact i j T prev pt ents lci) →
          X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.chain = S₁.chain →
          X.viol = S₁.viol → X.tn = S₁.tn → X.commitIndex = S₁.commitIndex → X.confirmed = S₁.confirmed →
          violated X = [] ∧ Sim cfg X σ V ∧ SimC X σ V ∧ (X.over T = true ∨ RecOk X T lci) := by
        intro X hN hm hl hv hll hch hvi htn' hci hcf
        have hpost := post_msgs hS1 hN (by rw [hm]; exact hms) (by rw [hm]; exact hsub) hl hv hll hch hvi htn'
        refine ⟨hpost.1, hpost.2, hpost.2.com, Or.inr ?_⟩
        unfold RecOk at hro ⊢
        rw [hch, hN.termLen]; exact hro
      exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rcases Nat.eq_zero_or_pos lci with h0 | h0
    · subst h0
      exact hfl0 (by unfold State.sendCommits; simp) (Or.inl rfl)
    obtain ⟨hlciL, hlciC, hlC, -⟩ := AEok.lci_C hP hae0 h0
    have hLLlen : lci ≤ LL.length := by omega
    have hLLC : LL.take lci = σ.C.take lci := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.take_append_of_le_length hlciL, hlC]
    obtain ⟨b, hbv, hbiff⟩ := recordedIn_eval hS1 (T := T) h0 hLLlen hLLC
    have hsc : S₁.sendCommits l (lci : Int) (T : Int) = .ok (!b) := by
      unfold State.sendCommits; rw [hl, hbv]
      simp only [show decide ((lci : Int) > 0) = true from decide_eq_true (by omega), ev_pure, andM_true, notM_ok]
    cases b with
    | true => exact hfl0 hsc (Or.inr (hbiff.1 rfl))
    | false =>
      -- not recorded: a leader commit, `LedCommit` holds and the step commits
      have hnotrec : ¬ RecOk S₁ T lci := by
        rintro (h | h)
        · omega
        · exact absurd (hbiff.2 h) (by simp)
      have hwhy1 : ∃ T', T' ≤ T ∧ LedOk S₁ σ i T' lci := by
        rcases hwhy with h | h | ⟨T', hT', hlo⟩
        · exfalso
          have e : S₁.over T = S.over T := by rw [hfr]; rfl
          rw [e, h] at hov; cases hov
        · refine absurd ?_ hnotrec
          unfold RecOk at h ⊢; rw [hfr]; exact h
        · refine ⟨T', hT', ?_⟩
          obtain ⟨a1, a2, a3, a4, a5⟩ := hlo
          exact ⟨by rw [hfr]; exact a1, a2, a3, a4, a5.mono htok1⟩
      obtain ⟨T', hT', hl1, hl2, hl3, ⟨kc, pc, hkc, hcomc⟩, hack⟩ := hwhy1
      obtain ⟨hcL, hcC, hLC⟩ := cur_take_C hP hi (hS1.log i hi) (hC1.curDur' hP hi (hS1.log i hi)) hcd
      have hterm := termAt_C_led hP hl2 hl3 hkc hcomc
      have hacks : AckIn S₁ σ i T' lci := ackIn_of hack (fun m hm _ hall => by
        rcases hall _ hled1 rfl (by show (T : Int) ≥ (T' : Int); omega) with h | h
        · rw [hov] at h; cases h
        · exact hnotrec (RecI.recOk (h.mono_c (by omega))))
      obtain ⟨hlc, e, hae_, het⟩ := ledCommit_true hS1 hP hnode h0 hcL hLC hl1 hterm hacks
      have hlog : S₁.log[k]! = logOf (V i).cur.log := get!_of hnode.2.2.2.2.2.1
      have hs1 : subSeq (S₁.log[k]!) 1 lci = .ok (logOf (σ.C.take lci)) := by
        rw [hlog, subSeq_logOf h0 hcL, hLC]
      have hs2 : subSeq l 1 lci = .ok (logOf (σ.C.take lci)) := by
        rw [hl, subSeq_logOf h0 hLLlen, hLLC]
      have hetT : decide (e.term ≤ (T : Int)) = true := by rw [het]; simp; omega
      have hlD : decide ((lci : Int) ≤ (l.length : Int)) = true := by rw [hl, logOf_length]; simp; omega
      obtain ⟨c0, hc0, _, _⟩ := hC1.commitOk i hi k hk0
      have hci0 : S₁.commitIndex[k]! = (c0 : Int) := get!_of hc0
      have hb : S₁.bind (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
          .ok (some { S₁ with commitIndex := setInt S₁.commitIndex k (imax (S₁.commitIndex[k]!) lci), msgs := factsAdd S₁.msgs (aeFact i j T prev pt ents lci) }) := by
        simp +decide only [State.bind, State.send, State.fromLed, State.sendAppendWithCommit, he, hn, hk, hrd, hkd, hkv,
          hkp, hkt, hka, hrq, hrt, hov, hlh, hhas, hpe, hpeer, hget, hrp, hre, hrpt, hrc, hsc, haf, hsl, hpt'',
          entriesEqual_refl, hlenD, bne_self_eq_false, hlc, hae_, hetT, hlD, hs1, hs2, andM_true, bind, Except.bind,
          pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true]
      have hrec : S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) =
          .ok { c := lci, t := (T' : Int), follower := false } := by
        simp +decide only [State.commitRecOf, State.ledRec, he, hkd, hrq, hrt, hrc, hov, hget, hsc, hn, hk, hae_, het,
          HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte, str_beq, orM_ok_ok]
        rcases hkb with rfl | rfl <;> simp +decide [hov, hget, hsc, hk, hae_, het]
      obtain ⟨D, hr⟩ := hrep { S₁ with commitIndex := setInt S₁.commitIndex k (imax (S₁.commitIndex[k]!) lci), msgs := factsAdd S₁.msgs (aeFact i j T prev pt ents lci) }
      obtain ⟨L0, hch0, hpre0⟩ := hS1.chain
      have hcp := cep_ok hS1 hC1 hP hi hnode hcd
      obtain ⟨old, ht, hold1, hold0, hold2⟩ := track_commit (s := S₁)
        (ns := { { S₁ with commitIndex := setInt S₁.commitIndex k (imax (S₁.commitIndex[k]!) lci), msgs := factsAdd S₁.msgs (aeFact i j T prev pt ents lci) } with done := D })
        (newC := logOf (σ.C.take lci)) he (by decide) hrec hk
        (show ((lci : Nat) : Int) > 0 by omega) hs1
        (by rw [hch0]; exact comparable_of_prefix (X := logOf σ.C) (hpre0.map _) ((List.take_prefix _ _).map _))
        (fun X _ => smsBad_off he (by decide) X)
        (fun j' hj' hr' hlt' => lc_ok hS1 hC1 hP (CommitW.of_commits hP hcomc) hkc (Int.le_refl _) j' hj' hr' hlt')
        rfl rfl (by show (do isPrefix (← subSeq _ 1 _) (S₁.log[k]!)) = _; rw [hlog]; exact hcp.2) hcp.1
        (Int.lt_irrefl _) (fun h => by cases h) hsnap hsnap hbase (Int.lt_irrefl _)
      have hst := step_eq he (by decide) hb hn hr ht htn hk hj' hno
      refine ⟨_, _, hst, ?_⟩
      have hlen := logOf_C_take_length hcC
      have key : ∀ X : State, X.transfer = S₁.transfer → X.cfg = S₁.cfg → X.chain = chainNext S₁ (logOf (σ.C.take lci)) →
          X.termLen = S₁.termLen.with (T' : Int) (imax old (logOf (σ.C.take lci)).length) →
          X.srvLen = setInt S₁.srvLen k (imax (S₁.srvLen[k]!) (logOf (σ.C.take lci)).length) →
          X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.viol = S₁.viol → X.tn = S₁.tn →
          X.currentTerm = S₁.currentTerm → X.msgs = factsAdd S₁.msgs (aeFact i j T prev pt ents lci) →
          X.commitIndex = setInt S₁.commitIndex k (imax (S₁.commitIndex[k]!) lci) →
          X.confirmed = S₁.confirmed →
          (∀ x ∈ σ.srvs, ∃ k, SimNode X k x (V x)) →
          violated X = [] ∧ Sim cfg X σ V ∧ SimC X σ V ∧ (X.over T = true ∨ RecOk X T lci) := by
        intro X htrX hcfg hch htl hsl hl hv hll hvi htn' hct hm hci hcf hnodes
        have hpost := commit_post (X := X) (V' := V) (hown := hS1.own.keep hcfg htrX htn' (fun _ => ⟨rfl, rfl⟩)) (hVf := fun _ _ h => h) (hfind := hold2) (hctk := by first | exact htc | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast hT') | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption))) hS1 hC1 hP hi hnode h0 hcd hold1 hold0
          ⟨T', kc, pc, Int.le_refl _, hkc, CommitW.of_commits hP hcomc⟩ hcfg hch htl hsl hl hv hll hvi htn' hct
          (by
            intro m hm'
            rw [hm] at hm'
            rcases (mem_factsAdd _ _ _).mp hm' with h | h
            · exact Or.inl h
            · rw [h]; exact Or.inr hfo)
          (fun m hm' => by rw [hm]; exact (mem_factsAdd _ _ _).mpr (Or.inl hm'))
          (fun _ => ⟨rfl, rfl, rfl⟩) hnodes
          ⟨max c0 lci, by
            rw [hci, setInt_get?_self hc0, hci0]
            congr 1; unfold imax; split <;> omega,
           by
            by_cases hcl : c0 ≤ lci
            · left; omega
            · right; rw [hc0]; congr 2; omega⟩
          (fun k' hk' => by rw [hci]; exact setInt_get?_ne _ _ hk') (by rw [hcf])
        refine ⟨violated_keep hviol1 hl hv hvi, hpost.1, hpost.2, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [hch]; exact (chainNext_ok hS1 hcC).2.2
        · refine ⟨((T' : Int), imax old (logOf (σ.C.take lci)).length), by rw [htl]; exact mem_termFn_with_self _ _ _,
            by simp; omega, ?_⟩
          rw [hlen]; unfold imax; split <;> omega
      exact key _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx => hS1.nodes x hx)


/-! ## Per-node updates of a reply or an apply -/

/-- **Every server's fields, after a step that changes only the reporter's pending request and FSM
position** (and bookkeeping no `SimNode` reads). -/
theorem nodes_upd {cfg : Config} {S X : State} {σ : PState} {V V' : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} {k : Nat} (hk : SimNode S k i (V i)) (hV' : ∀ x, x ≠ i → V' x = V x)
    (hself : SimNode X k i (V' i)) (hcfg : X.cfg = S.cfg) (hready : X.ready = S.ready)
    (hct : X.currentTerm = S.currentTerm) (hvt : X.voteTerm = S.voteTerm) (hvf : X.voteFor = S.voteFor)
    (hlog : X.log = S.log) (hsnap : X.snap = S.snap) (hbase : X.base = S.base) (hjunk : X.junk = S.junk)
    (hrole : X.role = S.role) (hla : ∀ k', k' ≠ k → X.lastApplied[k']? = S.lastApplied[k']?)
    (hpend : ∀ k', k' ≠ k → X.pending[k']? = S.pending[k']?) :
    ∀ x ∈ σ.srvs, ∃ k', SimNode X k' x (V' x) := by
  intro x hx
  by_cases hxi : x = i
  · subst hxi; exact ⟨k, hself⟩
  · obtain ⟨k', hk'⟩ := hS.nodes x hx
    have hne : k' ≠ k := pos_ne hk.1 hk'.1 hxi
    refine ⟨k', ?_⟩
    rw [hV' x hxi]
    exact SimNode.frame hk' hcfg hready (by rw [hct]) (by rw [hvt]) (by rw [hvf]) (by rw [hlog]) (by rw [hsnap])
      (by rw [hbase]) (by rw [hjunk]) (by rw [hrole]) (hla k' hne) (hpend k' hne)

/-- **`Sim` and `SimC` after a step that commits nothing** but may add true facts and change the
reporter's pending request, FSM position and bookkeeping. -/
theorem nocommit_post {cfg : Config} {S X : State} {σ : PState} {V V' : SID → NodeV} (hS : Sim cfg S σ V)
    (hC : SimC S σ V)
    (hcfg : X.cfg = S.cfg) (hch : X.chain = S.chain) (htl : X.termLen = S.termLen) (hsl : X.srvLen = S.srvLen)
    (hl : X.leaders = S.leaders) (hv : X.votes = S.votes) (hll : X.ledLog = S.ledLog) (hvi : X.viol = S.viol)
    (htn : X.tn = S.tn) (hct : X.currentTerm = S.currentTerm) (hci : X.commitIndex = S.commitIndex)
    (hcf : X.confirmed.length = S.confirmed.length)
    (hmsgs : ∀ m ∈ X.msgs, m ∈ S.msgs ∨ FactOk σ m) (hmsup : S.msgs ⊆ X.msgs)
    (hV : ∀ j, (V' j).dur = (V j).dur ∧ (V' j).ann = (V j).ann ∧ (V' j).role = (V j).role)
    (hnodes : ∀ j ∈ σ.srvs, ∃ k, SimNode X k j (V' j))
    (hVf : ∀ j m, (V' j).flight = some m → (V j).flight = some m) (hown : OwnOk X σ V') :
    violated X = [] ∧ Sim cfg X σ V' ∧ SimC X σ V' := by
  have hcur : ∀ j, (V' j).cur = (V j).cur := by
    intro j; unfold NodeV.cur; rw [(hV j).1, (hV j).2.1]
  have hC' : SimC X σ V' :=
    hC.keep hcfg hci hch
      (fun l hlm ho => by
        rw [hl] at hlm; rw [over_congr hct] at ho; rw [hll]; exact hC.ledHas l hlm ho)
      (fun j hj => (hC.annCut j hj).congr (hV j).2.1 (hV j).1) hcf (hC.flight_sub hmsup hVf hcur)
      (hC.curTerm_congr (fun j => (hV j).1) (fun j => (hV j).2.1)) htl (fun _ => by rw [hct]; exact Int.le_refl _)
  have hsim : Sim cfg X σ V' := {
      cfg := by rw [hcfg]; exact hS.cfg
      nodes := hnodes
      log := fun j hj => by rw [(hV j).1]; exact hS.log j hj
      term := fun j hj => by rw [(hV j).1]; exact hS.term j hj
      facts := by
        intro m hm
        rcases hmsgs m hm with h | h
        · exact hS.facts m h
        · exact h
      leaders := by rw [hl]; exact hS.leaders
      votes := by
        rw [hv]
        intro vr hvr
        obtain ⟨j, c', T, h1, h2⟩ := hS.votes vr hvr
        exact ⟨j, c', T, h1, by rw [(hV j).1, (hV j).2.1]; exact h2⟩
      ledLog := by
        rw [hll]
        intro p hp
        obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp
        refine ⟨ℓ, T, h1, h2, ?_⟩
        rcases h3 with h3 | ⟨f, es, a1, a2, a3, a4⟩
        · exact Or.inl h3
        · exact Or.inr ⟨f, es, by rw [(hV ℓ).2.1]; exact a1, a2.congr (hV ℓ).2.1 (hV ℓ).1,
            by rw [(hV ℓ).1]; exact a3, a4⟩
      logs := hS.logs.keep (fun j => (hV j).1) (fun j => (hV j).2.1)
        (fun j h => Or.inl (by rw [← (hV j).2.2]; exact h)) (fun p hp => Or.inl (by rw [← hll]; exact hp))
        (by rw [hll]; exact hS.logs.ledSorted)
      chain := by rw [hch]; exact hS.chain
      termLen := by rw [htl, hch]; exact hS.termLen
      viol := by rw [hvi]; exact hS.viol
      leaderOk := by
        intro j hj hr
        rw [(hV j).2.2] at hr
        rw [hcur j, hl, (hV j).1]
        exact hS.leaderOk j hj hr
      srvLen := by rw [hsl, hcfg, hch]; exact hS.srvLen
      voteRec := by
        intro j hj
        rw [hcur j, hv]; exact hS.voteRec j hj
      tn := by
        rw [htn]
        intro n hn
        obtain ⟨m, hm, h1, h2⟩ := hS.tn n hn
        exact ⟨m, hmsup hm, h1, h2⟩
      com := hC'
      own := hown }
  refine ⟨hsim.violated, hsim, ?_⟩
  exact hC'

/-- **Raft's follower checks, from the agreement with the leader log** (`appendEntries` answered
success: its log holds the request): the previous entry matches and every entry is held. -/
theorem agree_match {σ : PState} {L : RLog} {T prev pt : Nat} {ents : RLog} {lci : Nat}
    (hae : AEok σ T prev pt ents lci) (hag : agree L (σ.llog T) (prev + ents.length)) :
    prevMatch L prev pt ∧ matchedUpTo L prev ents ents.length := by
  obtain ⟨_, hlen, hp0, hp1, hents, _⟩ := hae
  obtain ⟨h1, h2, h3⟩ := hag
  refine ⟨?_, Nat.le_refl _, ?_⟩
  · by_cases h0 : prev = 0
    · exact Or.inl h0
    · right
      refine ⟨by omega, ?_⟩
      rw [termAt_of_take h3 (by omega), hp1 (by omega)]
  · intro j' hj'
    refine ⟨by omega, ?_⟩
    rw [termAt_of_take h3 (by omega)]
    unfold github_com.hashicorp.raft.proto.termAt ent
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show prev + 1 + j' ≠ 0 by omega, Nat.add_sub_cancel]
    rw [hents, List.getElem?_take_of_lt hj', List.getElem?_drop, show prev + 1 + j' - 1 = prev + j' by omega]

/-- `S'` has `S`'s per-node fields but `pending` and `lastApplied` (what a reply or an apply leaves). -/
structure NodeEqC (S S' : State) : Prop where
  cfg : S'.cfg = S.cfg
  ready : S'.ready = S.ready
  currentTerm : S'.currentTerm = S.currentTerm
  voteTerm : S'.voteTerm = S.voteTerm
  voteFor : S'.voteFor = S.voteFor
  log : S'.log = S.log
  snap : S'.snap = S.snap
  base : S'.base = S.base
  junk : S'.junk = S.junk
  role : S'.role = S.role
  transfer : S'.transfer = S.transfer

/-- **Every server's fields after a reply that clears the reporter's pending request.** -/
theorem reply_nodes {cfg : Config} {S X : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} {k : Nat} (hk : SimNode S k i (V i)) (hN : NodeEqC S X)
    (hp : X.pending = setPending S.pending k none) (hla : X.lastApplied = S.lastApplied) :
    ∀ x ∈ σ.srvs, ∃ k', SimNode X k' x (upd V i { V i with flight := none } x) := by
  have hlt : k < S.pending.length := (List.getElem?_eq_some_iff.mp hk.2.2.2.2.2.2.2.2.2.2.2).1
  apply nodes_upd hS hk (fun x hx => upd_neq _ _ _ _ hx) ?_ hN.cfg hN.ready hN.currentTerm hN.voteTerm
    hN.voteFor hN.log hN.snap hN.base hN.junk hN.role (fun k' _ => by rw [hla])
    (fun k' hk' => by rw [hp]; exact setAt_get_ne _ _ _ _ hk')
  rw [upd_eq]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩ := hk
  refine ⟨by rw [hN.cfg]; exact a1, by rw [hN.ready]; exact a2, by rw [hN.currentTerm]; exact a3,
    by rw [hN.voteTerm]; exact a4, by rw [hN.voteFor]; exact a5, by rw [hN.log]; exact a6,
    by rw [hN.snap]; exact a7, by rw [hN.base]; exact a8, by rw [hN.junk]; exact a9, by rw [hN.role]; exact a10,
    by rw [hla]; exact a11, ?_⟩
  rw [hp]; exact setAt_get_self _ _ _ hlt

/-- `confirmed[k]` after `Confirm` (M 310): the term, and an index at least `last`. -/
theorem confirmAck_get {S : State} {k : Nat} (hk : k < S.confirmed.length) (t last : Int) :
    ((S.confirmAck k t last)[k]!).index ≥ last := by
  unfold State.confirmAck setConfirmed
  have : (setAt S.confirmed (k : Int) { term := t, index := (if (S.confirmed[k]!).term == t then
      imax (S.confirmed[k]!).index last else last) })[k]? = some { term := t, index := (if (S.confirmed[k]!).term == t then
      imax (S.confirmed[k]!).index last else last) } := setAt_get_self _ _ _ hk
  rw [get!_of this]
  simp only
  split
  · unfold imax; split <;> omega
  · exact Int.le_refl _

/-- **The commit token from the commit index after a step** (helper sg): `Tok.cidx n c` read at the
node's position, which a step keeps (`cfg` unchanged). -/
theorem tokCidx_of {S₁ X : State} {n : Str} {k : Nat} {c : Nat} (hk : S₁.idx n = .ok k) (hcfg : X.cfg = S₁.cfg)
    (h : (c : Int) ≤ X.commitIndex[k]!) : TokOk X (.cidx n c) := by
  show X.commitIndex[posN X n]! ≥ c
  rw [posN_congr hcfg, posN_of_idx hk]; exact h

theorem confirmAck_length (S : State) (k : Nat) (t last : Int) :
    (S.confirmAck k t last).length = S.confirmed.length := by
  unfold State.confirmAck setConfirmed; rw [setAt_nat]; simp

/-! ## rpc.reply of an append's success -/

namespace C

/-- **rpc.reply, an append's success** (B 371-390, deliverOne or `flushReply`; supersedes `Sim/Defs.lean`'s
`sim_replyAppendOk.law`): the reply's request is the one in flight and a fact (the copy token: the node at
its term), raft answered it in the node's term with its log holding the request (raft's `ackIs`, so `acked`,
and R5's freshness: the stores at `Respond` are the stores at the report, nothing announced), and the commit
reported `c` (within the node's durable prefix: raft's `durLb`) is not above the node's reported one, or a
follower commit within the request's (`c ≤ lci`, `c ≤` its last index: R4's follower `cidxProv` of this
flight), or a leader commit of a term `≤ T` past the request's commit (R4's leader `cidxProv`; the binding's
`LateCommit`). The reply's token is the ack fact. -/
abbrev sim_replyAppendOk.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (prev pt : Nat) (ents : RLog) (lci c k : Nat),
    Sim cfg S σ V → SimC S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none →
    S.cfg.server[k]? = some (nameOf i) →
    (V i).flight = some (aeFact src i (V i).dur.term prev pt ents lci) →
    aeFact src i (V i).dur.term prev pt ents lci ∈ S.msgs →
    ⟨nameOf src, ((V i).dur.term : Int)⟩ ∈ S.leaders →
    σ.leader (V i).dur.term = some src → σ.acked i (V i).dur.term (prev + ents.length) →
    AEok σ (V i).dur.term prev pt ents lci →
    agree (V i).dur.log (σ.llog (V i).dur.term) (prev + ents.length) →
    c ≤ (σ.srv i).dur.1 →
    ((c : Int) ≤ S.commitIndex[k]! ∨ (c ≤ lci ∧ c ≤ prev + ents.length) ∨
      (lci < c ∧ ∃ T', T' ≤ (V i).dur.term ∧ LedOk S σ i T' c)) →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf (V i).dur.term prev pt ents lci)
        (aeRespOf (V i).dur.term true) c)) S' ∧
      Sim cfg S' σ (upd V i { V i with flight := none }) ∧ SimC S' σ (upd V i { V i with flight := none }) ∧
      TokOk S' (.fact (ackFactOf i src (V i).dur.term (prev + ents.length))) ∧
      TokOk S' (.cidx (nameOf i) c)

end C

theorem C.sim_replyAppendOk : C.sim_replyAppendOk.law := by
  intro cfg S σ V i src prev pt ents lci c k0 hS hC hP hi hready hann hk00 hfl hmsg hsrcL hlsrc hacked hae hag hcd hwhy
  have hcur := NodeV.cur_none hann
  generalize hTd : (V i).dur.term = T at *
  refine takes_of_step (fun S' => Sim cfg S' σ (upd V i { V i with flight := none }) ∧
    SimC S' σ (upd V i { V i with flight := none }) ∧ TokOk S' (.fact (ackFactOf i src T (prev + ents.length))) ∧
    TokOk S' (.cidx (nameOf i) c))
    hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, ⟨l0, ms0, d0, hfr⟩, hpk⟩ := gc_reach hS hP hstar
  have hC1 := hS1.com
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hkk : k = k0 := by
    have h1 : S₁.cfg.server[k0]? = some (nameOf i) := by rw [hfr]; exact hk00
    have := (idx_node hS1 h1).symm.trans hk
    exact (Except.ok.inj this).symm
  subst hkk
  let m := aeFact src i T prev pt ents lci
  have hpend1 : S₁.pending[k]! = some m := by rw [get!_of hnode.2.2.2.2.2.2.2.2.2.2.2, hfl]
  have hmsg1 : m ∈ S₁.msgs := by
    apply hpk m k hmsg rfl
    · show S.idx (nameOf i) = .ok k; exact idx_node hS hk00
    · rw [hfr] at hpend1; exact hpend1
  have he : (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf T true) c)).e_ =
      .ok go!"rpc.reply" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf T true) c)).node_ =
      .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf T true) c)).kind_ =
      .ok go!"append" := Event.kind_of _ rfl (by bits)
  have hsr : (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf T true) c)).src_ =
      .ok (nameOf src) := Event.src_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf T true) c)).req_ =
      .ok (aeReqOf T prev pt ents lci) := Event.req_of _ rfl (by bits)
  have hrs : (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf T true) c)).resp_ =
      .ok (aeRespOf T true) := Event.resp_of _ rfl (by bits)
  have hcmt : (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf T true) c)).commit_ =
      .ok (c : Int) := Event.commit_of _ rfl (by bits)
  have hrt : (aeReqOf T prev pt ents lci).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrp : (aeReqOf T prev pt ents lci).prevLogIndex_ = .ok (prev : Int) := Req.prevLogIndex_of _ rfl (by bits)
  have hrpt : (aeReqOf T prev pt ents lci).prevLogTerm_ = .ok (pt : Int) := Req.prevLogTerm_of _ rfl (by bits)
  have hre : (aeReqOf T prev pt ents lci).entries_ = .ok (logOf ents) := Req.entries_of _ rfl (by bits)
  have hrc : (aeReqOf T prev pt ents lci).commit_ = .ok (lci : Int) := Req.commit_of _ rfl (by bits)
  have hsu : (aeRespOf T true).success_ = .ok true := Resp.success_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hready
  have hpos : S₁.pos (nameOf i) = k := pos_of_getElem? (server_nodup hS1) hk0
  have haf : appendFact (nameOf src) (nameOf i) (aeReqOf T prev pt ents lci) = .ok m := by
    simp only [appendFact, hrt, hrp, hrpt, hre, hrc, ev_ok_bind, ev_pure]; rfl
  have hackf : ackFact (nameOf i) (nameOf src) (aeReqOf T prev pt ents lci) =
      .ok (ackFactOf i src T (prev + ents.length)) := by
    simp only [ackFact, hrt, hrp, hre, ev_ok_bind, ev_pure, ackFactOf, logOf_length]
    all_goals (congr 2)
  have hfh : factsHas S₁.msgs m = true := (ev_factsHas_iff _ _).2 hmsg1
  have hct : S₁.currentTerm[k]! = (T : Int) := by rw [get!_of hnode.2.2.1, hcur, hTd]
  have hctm : (S₁.currentTerm[k]! != m.term) = false := by rw [hct]; simp [m, aeFact]
  have hlog : S₁.log[k]! = logOf (V i).dur.log := by rw [get!_of hnode.2.2.2.2.2.1, hcur]
  obtain ⟨hpm, hmu⟩ := agree_match hae hag
  have hpo : S₁.prevOk k m = .ok true := prevOk_true hlog rfl rfl hpm
  have hhf : S₁.hasFirst k m (m.entries.length : Int) = .ok true := by
    have : (m.entries.length : Int) = (ents.length : Int) := by simp [m, aeFact, logOf_length]
    rw [this]; exact hasFirst_true hlog rfl rfl hmu
  have hfo : FactOk σ (ackFactOf i src T (prev + ents.length)) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨i, src, T, prev + ents.length, rfl, hlsrc, hacked⟩)))
  have hrep : ∀ ns : State, ∃ D, S₁.replied ns (atNode (nameOf i) (evReply go!"append" (nameOf src)
      (aeReqOf T prev pt ents lci) (aeRespOf T true) c)) = .ok { ns with done := D, pending := setPending S₁.pending k none } := by
    intro ns
    simp +decide only [State.replied, State.repliedDone, State.repliedPending, he, hkd, hn, hsr, hrq, haf, hpos,
      HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte, Int.natCast_nonneg]
    exact ⟨_, rfl⟩
  have htn : S₁.stepTn (nameOf i) go!"rpc.reply" (atNode (nameOf i) (evReply go!"append" (nameOf src)
      (aeReqOf T prev pt ents lci) (aeRespOf T true) c)) = .ok S₁.tn := by
    simp +decide only [State.stepTn, hkd, HraftCheck.andM, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  have hj : S₁.stepJunk (nameOf i) go!"rpc.reply" k (atNode (nameOf i) (evReply go!"append" (nameOf src)
      (aeReqOf T prev pt ents lci) (aeRespOf T true) c)) = .ok S₁.junk := by
    simp +decide only [State.stepJunk, State.replaces, he, HraftCheck.andM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte]
  have hno : ∃ notes, S₁.notes (nameOf i) (atNode (nameOf i) (evReply go!"append" (nameOf src)
      (aeReqOf T prev pt ents lci) (aeRespOf T true) c)) = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, he, hkd, hrs, hsu, hrd, hk,
      replaces_false he (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, ↓reduceIte, decide_false,
      ite_ok, decide_true, andM_ok_ok, notM_ok, Bool.not_true]
    exact ⟨_, rfl⟩
  obtain ⟨notes, hno⟩ := hno
  have hviol1 : violated S₁ = [] := violated_nil hS1
  obtain ⟨c0, hc0, hc0ch, hc0d⟩ := hC1.commitOk i hi k hk0
  have hci0 : S₁.commitIndex[k]! = (c0 : Int) := get!_of hc0
  have hkc : k < S₁.confirmed.length := by
    have := getElem?_lt hk0; have := hC1.confLen; omega
  -- the successor before the commit
  let M := factsAdd S₁.msgs (ackFactOf i src T (prev + ents.length))
  let Cf := S₁.confirmAck k m.term (m.prevLogIndex + m.entries.length)
  have hms : ∀ x ∈ M, x ∈ S₁.msgs ∨ FactOk σ x := by
    intro x hx
    rcases (mem_factsAdd _ _ _).mp hx with h | h
    · exact Or.inl h
    · rw [h]; exact Or.inr hfo
  have hsub : S₁.msgs ⊆ M := fun x hx => (mem_factsAdd _ _ _).mpr (Or.inl hx)
  have hsrcL1 : ({ server := nameOf src, term := (T : Int) } : LeaderRec) ∈ S₁.leaders := by
    rw [hfr]; exact hsrcL
  have htokX : ∀ X : State, X.msgs = M → X.leaders = S₁.leaders →
      TokOk X (.fact (ackFactOf i src T (prev + ents.length))) := by
    intro X hm hlX
    unfold TokOk ackFactOf
    simp +decide only [↓reduceIte]
    refine ⟨by rw [hlX]; exact hsrcL1, ?_⟩
    left
    exact ⟨_, by rw [hm]; exact (mem_factsAdd _ _ _).mpr (Or.inr rfl), rfl, rfl, rfl, rfl, Int.le_refl _⟩
  have hcfl : (Cf.length = S₁.confirmed.length) := confirmAck_length _ _ _ _
  by_cases hmv : (c : Int) > S₁.commitIndex[k]!
  rotate_left
  · -- the commit not moved: the ack only
    have hmvD : S₁.moved k (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf T true) c)) = .ok false := by
      unfold State.moved; rw [hcmt]; simp only [ev_ok_bind, ev_pure, decide_eq_false hmv]
    have hb : S₁.bind (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf T true) c)) = .ok (some { S₁ with msgs := M, confirmed := Cf }) := by
      simp +decide only [State.bind, State.reply, he, hkd, hn, hk, hrd, hrs, hsu, hsr, hrq, haf, hfh, hctm, hpo,
        hhf, hackf, hmvD, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.not_false,
        Bool.false_eq_true]
      all_goals rfl
    have hle : decide ((c : Int) ≤ S₁.commitIndex[k]!) = true := decide_eq_true (Int.not_lt.1 hmv)
    have hrec : S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evReply go!"append" (nameOf src)
        (aeReqOf T prev pt ents lci) (aeRespOf T true) c)) = .ok {} := by
      simp +decide only [State.commitRecOf, he, hkd, hrd, hcmt, hk, hle, HraftCheck.andM, HraftCheck.orM,
        bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true]
    obtain ⟨D, hr⟩ := hrep { S₁ with msgs := M, confirmed := Cf }
    have ht := track_quiet (ns := { { S₁ with msgs := M, confirmed := Cf } with done := D, pending := setPending S₁.pending k none }) hrec hk he (by decide) (by decide) rfl rfl rfl hsnap hsnap hbase rfl
    have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
    refine ⟨_, _, hst, ?_⟩
    have key : ∀ X : State, NodeEqC S₁ X → X.pending = setPending S₁.pending k none →
        X.lastApplied = S₁.lastApplied → X.chain = S₁.chain → X.termLen = S₁.termLen → X.srvLen = S₁.srvLen →
        X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.viol = S₁.viol →
        X.tn = S₁.tn → X.commitIndex = S₁.commitIndex → X.confirmed = Cf → X.msgs = M →
        violated X = [] ∧ Sim cfg X σ (upd V i { V i with flight := none }) ∧
          SimC X σ (upd V i { V i with flight := none }) ∧ TokOk X (.fact (ackFactOf i src T (prev + ents.length))) ∧
          TokOk X (.cidx (nameOf i) c) := by
      intro X hN hp hla hch htl hsl hl hv hll hvi htn' hci hcf hm
      obtain ⟨h1, h2, h3⟩ := nocommit_post (V' := upd V i { V i with flight := none }) (hown := hS1.own.keep hN.cfg hN.transfer htn' (upd_xt V i _ rfl rfl)) (hVf := updFlight_sub V i) hS1 hC1 hN.cfg hch htl hsl hl
        hv hll hvi htn' hN.currentTerm hci (by rw [hcf]; exact hcfl) (by rw [hm]; exact hms) (by rw [hm]; exact hsub)
        (fun j => updFlight_dur V i none j) (reply_nodes hS1 hnode hN hp hla)
      exact ⟨h1, h2, h3, htokX X hm hl, tokCidx_of hk hN.cfg (by rw [hci]; omega)⟩
    exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  -- the commit moved
  have hc0' : 0 < c := by rw [hci0] at hmv; omega
  have hmvD : S₁.moved k (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
      (aeRespOf T true) c)) = .ok true := by
    unfold State.moved; rw [hcmt]; simp only [ev_ok_bind, ev_pure, decide_eq_true hmv]
  have hnle : decide ((c : Int) ≤ S₁.commitIndex[k]!) = false := decide_eq_false (Int.not_le.2 hmv)
  obtain ⟨hcL, hcC, hLC⟩ := cur_take_C hP hi (hS1.log i hi) (hC1.curDur' hP hi (hS1.log i hi)) hcd
  rw [hcur] at hcL hLC
  have hs1 : subSeq (S₁.log[k]!) 1 c = .ok (logOf (σ.C.take c)) := by
    rw [hlog, subSeq_logOf hc0' hcL, hLC]
  obtain ⟨L0, hch0, hpre0⟩ := hS1.chain
  have hcp := cep_ok hS1 hC1 hP hi hnode hcd
  rw [hcur] at hcp
  have hlen := logOf_C_take_length hcC
  have hmoved : ∀ (t : Int) (fl : Bool) (T0 k' p : Nat), (T0 : Int) ≤ t → t ≤ ((V i).cur.term : Int) → c ≤ k' →
      σ.commits T0 k' p →
      (fl = true → c ≤ prev + ents.length) →
      S₁.bind (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf T true) c)) = .ok (some { { S₁ with msgs := M, confirmed := Cf } with
          commitIndex := setInt S₁.commitIndex k c }) →
      S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evReply go!"append" (nameOf src)
        (aeReqOf T prev pt ents lci) (aeRespOf T true) c)) = .ok { c := c, t := t, follower := fl } →
      ∃ S' notes, S₁.step (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf T true) c)) = .ok (some (S', notes)) ∧ violated S' = [] ∧
        (Sim cfg S' σ (upd V i { V i with flight := none }) ∧ SimC S' σ (upd V i { V i with flight := none }) ∧
          TokOk S' (.fact (ackFactOf i src T (prev + ents.length))) ∧ TokOk S' (.cidx (nameOf i) c)) := by
    intro t fl T0 k' p hT0 htc hck hcom hfl' hb hrec
    obtain ⟨D, hr⟩ := hrep { { S₁ with msgs := M, confirmed := Cf } with commitIndex := setInt S₁.commitIndex k c }
    obtain ⟨old, ht, hold1, hold0, hold2⟩ := track_commit (s := S₁)
      (ns := { { { S₁ with msgs := M, confirmed := Cf } with commitIndex := setInt S₁.commitIndex k c } with
        done := D, pending := setPending S₁.pending k none })
      (newC := logOf (σ.C.take c)) he (by decide) hrec hk (show ((c : Nat) : Int) > 0 by omega) hs1
      (by rw [hch0]; exact comparable_of_prefix (X := logOf σ.C) (hpre0.map _) ((List.take_prefix _ _).map _))
      (fun X _ => smsBad_off he (by decide) X)
      (fun j' hj' hr' hlt' => lc_ok hS1 hC1 hP (CommitW.of_commits hP hcom) hck hT0 j' hj' hr' hlt')
      rfl rfl (by show (do isPrefix (← subSeq _ 1 _) (S₁.log[k]!)) = _; rw [hlog]; exact hcp.2) hcp.1
      (Int.lt_irrefl _)
      (fun h => by
        have h1 := confirmAck_get (S := S₁) hkc m.term (m.prevLogIndex + m.entries.length)
        have h2 := hfl' h
        have : m.prevLogIndex + (m.entries.length : Int) = ((prev + ents.length : Nat) : Int) := by
          simp [m, aeFact, logOf_length]
        show (c : Int) ≤ ((S₁.confirmAck k m.term (m.prevLogIndex + m.entries.length))[k]!).index
        rw [this] at h1 ⊢; omega)
      hsnap hsnap hbase (Int.lt_irrefl _)
    have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
    refine ⟨_, _, hst, ?_⟩
    have key : ∀ X : State, NodeEqC S₁ X → X.pending = setPending S₁.pending k none →
        X.lastApplied = S₁.lastApplied → X.chain = chainNext S₁ (logOf (σ.C.take c)) →
        X.termLen = S₁.termLen.with t (imax old (logOf (σ.C.take c)).length) →
        X.srvLen = setInt S₁.srvLen k (imax (S₁.srvLen[k]!) (logOf (σ.C.take c)).length) →
        X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.viol = S₁.viol →
        X.tn = S₁.tn → X.commitIndex = setInt S₁.commitIndex k c → X.confirmed = Cf → X.msgs = M →
        violated X = [] ∧ Sim cfg X σ (upd V i { V i with flight := none }) ∧
          SimC X σ (upd V i { V i with flight := none }) ∧ TokOk X (.fact (ackFactOf i src T (prev + ents.length))) ∧
          TokOk X (.cidx (nameOf i) c) := by
      intro X hN hp hla hch htl hsl hl hv hll hvi htn' hci hcf hm
      have hpost := commit_post (X := X) (V' := upd V i { V i with flight := none }) (hown := hS1.own.keep hN.cfg hN.transfer htn' (upd_xt V i _ rfl rfl)) (hVf := updFlight_sub V i) (hfind := hold2) (hctk := by first | exact htc | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast hT') | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption))) hS1 hC1 hP hi hnode hc0' hcd
        hold1 hold0 ⟨T0, k', p, hT0, hck, CommitW.of_commits hP hcom⟩ hN.cfg hch htl hsl hl hv hll hvi htn' hN.currentTerm
        (by rw [hm]; exact hms) (by rw [hm]; exact hsub) (fun j => updFlight_dur V i none j)
        (reply_nodes hS1 hnode hN hp hla)
        ⟨c, by rw [hci]; exact setInt_get?_self hc0, Or.inl (Nat.le_refl _)⟩
        (fun k' hk' => by rw [hci]; exact setInt_get?_ne _ _ hk') (by rw [hcf]; exact hcfl)
      exact ⟨violated_keep hviol1 hl hv hvi, hpost.1, hpost.2, htokX X hm hl,
        tokCidx_of hk hN.cfg (by rw [hci, get!_of (setInt_get?_self (v := (c : Int)) hc0)]; omega)⟩
    exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rcases hwhy with hw | ⟨hcl, hcl2⟩ | ⟨hlc, T', hT', hlo⟩
  · have hcieq : S₁.commitIndex = S.commitIndex := by rw [hfr]
    rw [hcieq] at hmv; omega
  · -- a follower commit within the request's (`FollowerCommit`)
    obtain ⟨_, _, _, T0, k', p, hT0, hk', hcom⟩ := AEok.lci_C hP hae (by omega)
    have hle2 : (c : Int) ≤ m.commit := by simp [m, aeFact]; omega
    apply hmoved (T : Int) true T0 k' p (by omega) (by first | exact Int.le_refl _ | (rw [hcur, hTd]; exact Int.le_refl _) | exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption)) (by omega) hcom (fun _ => hcl2)
    · simp +decide only [State.bind, State.reply, he, hkd, hn, hk, hrd, hrs, hsu, hsr, hrq, haf, hfh, hctm, hpo,
        hhf, hackf, hmvD, hcmt, hle2, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true,
        Bool.not_false, Bool.false_eq_true]
      all_goals rfl
    · have hle3 : decide ((c : Int) ≤ (lci : Int)) = true := decide_eq_true (by omega)
      simp +decide only [State.commitRecOf, he, hkd, hrd, hcmt, hk, hnle, hrs, hsu, hrq, hrc, hrt, hle3,
        HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true]
  · -- a leader commit past the request's (`LateCommit`)
    obtain ⟨hl1, hl2, hl3, ⟨kc, pc, hkc', hcomc⟩, hack⟩ := hlo
    have hterm := termAt_C_led hP hl2 hl3 hkc' hcomc
    have hacks : AckIn S₁ σ i T' c := ackIn_of (hack.mono htok1) (fun m' hm' hge _ => by
      rw [posN_of_idx hk, hci0] at hge; rw [hci0] at hmv; omega)
    rw [← hcur] at hcL hLC
    obtain ⟨hlc', e, hae_, het⟩ := ledCommit_true hS1 hP hnode hc0' hcL hLC (by rw [hfr]; exact hl1) hterm hacks
    have hle2 : ¬ (c : Int) ≤ m.commit := by simp [m, aeFact]; omega
    apply hmoved (T' : Int) false T' kc pc (Int.le_refl _) (by first | exact Int.le_refl _ | (rw [hcur, hTd]; exact Int.le_refl _) | exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption)) hkc' hcomc (fun h => by cases h)
    · simp +decide only [State.bind, State.reply, State.lateCommit, he, hkd, hn, hk, hrd, hrs, hsu, hsr, hrq, haf,
        hfh, hctm, hpo, hhf, hackf, hmvD, hcmt, hle2, hlc', bind, Except.bind, pure, Except.pure, ↓reduceIte,
        Bool.not_true, Bool.not_false, Bool.false_eq_true]
      all_goals rfl
    · have hle3 : decide ((c : Int) ≤ (lci : Int)) = false := decide_eq_false (by omega)
      simp +decide only [State.commitRecOf, State.ledRec, he, hkd, hrd, hcmt, hk, hnle, hrs, hsu, hrq, hrc, hrt,
        hle3, hae_, het, HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte,
        Bool.not_true]

/-! ## fsm.apply -/

/-- **`Track` of a step that commits nothing but may apply** (`StateMachineSafety` given): `chain`,
`termLen`, `srvLen` kept, no violation. -/
theorem track_apply0 {s ns : State} {n : Str} {ev : Event} {e : Str} {k : Nat}
    (hE : ev.e_ = .ok e) (hboot : e ≠ go!"boot") (hrec : s.commitRecOf n ev = .ok {}) (hk : s.idx n = .ok k)
    (hb2 : ∀ X : State, X.chain = s.chain → X.stateMachineSafetyBad ev = .ok false)
    (hrole : ns.role[k]! = s.role[k]!) (hlog : ns.log[k]! = s.log[k]!)
    (hb6 : ¬ ns.currentTerm[k]! < s.currentTerm[k]!)
    (hsnap : ns.snap[k]! = []) (hsnapS : s.snap[k]! = []) (hbase : ns.base[k]! = 0)
    (hla : ¬ ns.lastApplied[k]! < s.lastApplied[k]!) :
    s.track ns n ev = .ok { ns with chain := s.chain, termLen := s.termLen, srvLen := s.srvLen, viol := s.viol } := by
  have hadvd : decide ((({} : CommitRec)).c > 0) = false := by decide
  have hbne : (e == go!"boot") = false := by simp [hboot]
  have e4 : (!entriesEqual (ns.log[k]!) (s.log[k]!)) = false := by rw [hlog, entriesEqual_refl]; rfl
  have e3 : ∀ out : State, out.role = ns.role → s.leaderCompletenessBad out k false 0 [] = .ok false := by
    intro out hr1
    apply lcBad_noWin
    rw [hr1, hrole]; exact fun h => h.1 h.2
  have e6 : decide (ns.currentTerm[k]! < s.currentTerm[k]!) = false := decide_eq_false hb6
  have e11 : decide (ns.lastApplied[k]! < s.lastApplied[k]!) = false := decide_eq_false hla
  have e10' : decide (ns.base[k]! > (([] : List HraftCheck.Entry).length : Int)) = false := by rw [hbase]; rfl
  unfold State.track
  simp only [hrec, hk, hE, ev_ok_bind, hadvd, Bool.false_eq_true, ↓reduceIte, ev_pure, hbne]
  unfold State.trackOut
  simp only [hadvd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ev_pure]
  unfold State.trackViol
  simp only [ev_ok_bind, hadvd, State.commitSafetyBad, andM_false]
  rw [hb2]
  rotate_left
  · rfl
  simp only [ev_ok_bind]
  rw [e3]
  rotate_left
  · rfl
  simp only [ev_ok_bind]
  rw [e4]
  simp only [cepBad_same, ev_ok_bind]
  simp only [hsnap, hsnapS, ev_isPrefix_nil, entriesEqual_refl, Bool.not_true, andM_false, ev_ok_bind,
    Bool.not_false, Bool.true_and, Bool.false_eq_true, e6, e11, Bool.and_false, ev_pure,
    State.logMatchingBad, Bool.false_and]
  simp only [violAdd, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte]
  rw [e10']
  rfl

theorem kindName_command {k : Nat} (h : kindName k = go!"command") : k = kCommand := by
  unfold kindName at h
  split at h
  · assumption
  · repeat (first | (split at h <;> (first | exact absurd h (by decide) | skip)) | exact absurd h (by decide))

/-- `At(l, q)` of a reported log at an entry. -/
theorem atE_entOf {L : RLog} {q : Nat} {e : PEntry} (h : ent L q = some e) :
    atE (logOf L) q = .ok (entOf e) := by
  unfold ent at h
  have hq : q ≠ 0 := by intro h0; simp [h0] at h
  simp only [hq, ↓reduceIte] at h
  have hlt : q - 1 < L.length := (List.getElem?_eq_some_iff.mp h).1
  unfold atE
  rw [if_neg (by rw [logOf_length]; omega)]
  show Except.ok _ = _
  congr 1
  rw [show ((q : Int) - 1).toNat = q - 1 by omega]
  unfold logOf
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, h]
  rfl

/-- `LateApply` (B 472-476) is false without a snapshot. -/
theorem lateApply_false {S : State} {k : Nat} {ev : Event} {q : Nat} (hsnap : S.snap[k]! = [])
    (hq : ev.index_ = .ok (q : Int)) (hq1 : 1 ≤ q) : S.lateApply k ev = .ok false := by
  unfold State.lateApply
  cases S.pending[k]! with
  | none => rfl
  | some p =>
    simp only [hq, hsnap, List.length_nil, ev_ok_bind, ev_pure]
    split
    · rfl
    · have : ¬ ((q : Int) ≤ ((0 : Nat) : Int)) := by omega
      simp [this]
      intro h0; omega

/-- `Skipped` (B 448) is false when no command lies between the last applied entry and `q`. -/
theorem skipped_false {S : State} {k : Nat} {L : RLog} {a q : Nat} (hL : S.log[k]! = logOf L)
    (ha : S.lastApplied[k]! = (a : Int)) (hq : q ≤ L.length)
    (hnc : ∀ q', a < q' → q' < q → ∀ e', ent L q' = some e' → e'.kind ≠ kCommand) :
    S.skipped k q = .ok false := by
  unfold State.skipped
  apply anyM_false
  intro x hx
  unfold intRange at hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at ht
  rw [ha, hL]
  have hx1 : a < a + 1 + t := by omega
  have hx2 : a + 1 + t < q := by omega
  have hlt : a + t < L.length := by omega
  have hent : ent L (a + 1 + t) = some L[a + t] := by
    unfold ent; rw [if_neg (by omega)]; rw [show a + 1 + t - 1 = a + t by omega]; simp [hlt]
  have hcast : ((a : Int) + 1 + (t : Int)) = ((a + 1 + t : Nat) : Int) := by push_cast; rfl
  rw [hcast, atE_entOf hent, ev_ok_bind]
  have hk := hnc _ hx1 hx2 _ hent
  show Except.ok _ = _
  congr 1
  simp only [entOf, beq_eq_false_iff_ne, ne_eq]
  intro h; exact hk (kindName_command h)

/-- **`StateMachineSafety`** (B 690-691) for an apply of entry `idx` within a prefix of `C` the node's log
holds and `chain'` covers. -/
theorem sms_ok {ev : Event} {idx : Nat} {e : PEntry} {σ : PState} {L L' : RLog}
    (hE : ev.e_ = .ok go!"fsm.apply") (hi : ev.index_ = .ok (idx : Int)) (hen : ev.entry_ = .ok (entOf e))
    (he : ent L idx = some e) (hn : idx ≤ L'.length) (hL' : L' <+: σ.C) (hLC : L.take idx = σ.C.take idx)
    (X : State) (hX : X.chain = logOf L') : X.stateMachineSafetyBad ev = .ok false := by
  have h1 : 1 ≤ idx := by
    rcases Nat.eq_zero_or_pos idx with h | h
    · simp [h, ent] at he
    · exact h
  have hidx : idx ≤ L.length := by
    unfold ent at he; rw [if_neg (by omega)] at he; have := (List.getElem?_eq_some_iff.mp he).1; omega
  have hent' : ent L' idx = some e := by
    have e1 : ent L idx = ent (L.take idx) idx := by
      unfold ent; rw [if_neg (by omega), if_neg (by omega), List.getElem?_take_of_lt (by omega)]
    have e2 : ent L' idx = ent (L'.take idx) idx := by
      unfold ent; rw [if_neg (by omega), if_neg (by omega), List.getElem?_take_of_lt (by omega)]
    obtain ⟨t, ht⟩ := hL'
    have e3 : L'.take idx = σ.C.take idx := by rw [← ht, List.take_append_of_le_length hn]
    rw [e2, e3, ← hLC, ← e1, he]
  unfold State.stateMachineSafetyBad
  rw [hE, hX]
  have hle : decide ((idx : Int) ≤ ((logOf L').length : Int)) = true := by rw [logOf_length]; simp; omega
  simp only [ev_ok_bind, ev_pure, beq_self_eq_true, andM_true, hi, hle, atE_entOf hent', hen, notM_ok]
  simp

namespace C

/-- **fsm.apply** (B 478-491, the FSM goroutine; supersedes `Sim/Defs.lean`'s `sim_fsmApply.law`): the
entry `idx` of the node's log is a command, the next command after the last one applied (raft's `isFSM.Apply`:
`k0 < k`, `noCmdBetween`, `durLb`), within the commit `c` the tracer reads (`CommitIndex()`, within the
durable prefix: `durLb`): `c` is not above the node's reported commit (`SeeCommit`'s first arm), or a leader
commit of a term `≤` the node's (R4's leader `cidxProv`; `LedCommit`), or a follower commit within the
pending request (R4's follower `cidxProv`, R5's `fseen` of the flight; `SeeCommit`'s third arm, the binding's
`LedCommit` not holding: see the note, §8), which the node has acknowledged (raft's `ackFollower`, which must
fire before `setCommitIndex`: the note's finding). -/
abbrev sim_fsmApply.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (idx c k : Nat) (e : PEntry),
    Sim cfg S σ V → SimC S σ V → PInv σ → RunInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready →
    S.cfg.server[k]? = some (nameOf i) →
    (V i).applied < idx → idx ≤ c → ent (V i).cur.log idx = some e → e.kind = kCommand →
    (∀ q, (V i).applied < q → q < idx → ∀ e', ent (V i).cur.log q = some e' → e'.kind ≠ kCommand) →
    c ≤ (σ.srv i).dur.1 →
    ((c : Int) ≤ S.commitIndex[k]! ∨ (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' c) ∨
      (∃ src prev pt ents lci,
        (V i).flight = some (aeFact src i (V i).cur.term prev pt ents lci) ∧
        aeFact src i (V i).cur.term prev pt ents lci ∈ S.msgs ∧ c ≤ lci ∧ c ≤ prev + ents.length ∧
        σ.leader (V i).cur.term = some src ∧ σ.acked i (V i).cur.term (prev + ents.length) ∧
        AEok σ (V i).cur.term prev pt ents lci ∧
        agree (V i).cur.log (σ.llog (V i).cur.term) (prev + ents.length))) →
    ∃ S', Takes S (atNode (nameOf i) (evApply idx e c)) S' ∧
      Sim cfg S' σ (upd V i { V i with applied := idx }) ∧ SimC S' σ (upd V i { V i with applied := idx }) ∧
      TokOk S' (.cidx (nameOf i) c)

end C

theorem updApplied_flight (V : SID → NodeV) (i : SID) (a : Nat) (j : SID) (m : Fact)
    (h : (upd V i { V i with applied := a } j).flight = some m) : (V j).flight = some m := by
  by_cases hj : j = i
  · subst hj; rw [upd_eq] at h; exact h
  · rw [upd_neq _ _ _ _ hj] at h; exact h

theorem updApplied_dur (V : SID → NodeV) (i : SID) (a : Nat) (j : SID) :
    (upd V i { V i with applied := a } j).dur = (V j).dur ∧ (upd V i { V i with applied := a } j).ann = (V j).ann ∧
      (upd V i { V i with applied := a } j).role = (V j).role := by
  by_cases hj : j = i
  · subst hj; rw [upd_eq]; exact ⟨rfl, rfl, rfl⟩
  · rw [upd_neq _ _ _ _ hj]; exact ⟨rfl, rfl, rfl⟩

/-- Every server's fields after an apply (the reporter's FSM position `idx`; maybe its pending request
cleared nowhere: `SeeCommit` keeps it). -/
theorem apply_nodes {cfg : Config} {S X : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} {k : Nat} (hk : SimNode S k i (V i)) (hN : NodeEqC S X) (idx : Nat)
    (hla : X.lastApplied = setInt S.lastApplied k idx) (hp : X.pending = S.pending) :
    ∀ x ∈ σ.srvs, ∃ k', SimNode X k' x (upd V i { V i with applied := idx } x) := by
  apply nodes_upd hS hk (fun x hx => upd_neq _ _ _ _ hx) ?_ hN.cfg hN.ready hN.currentTerm hN.voteTerm
    hN.voteFor hN.log hN.snap hN.base hN.junk hN.role (fun k' hk' => by rw [hla]; exact setInt_get?_ne _ _ hk')
    (fun k' _ => by rw [hp])
  rw [upd_eq]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hk
  exact ⟨by rw [hN.cfg]; exact a1, by rw [hN.ready]; exact a2, by rw [hN.currentTerm]; exact a3,
    by rw [hN.voteTerm]; exact a4, by rw [hN.voteFor]; exact a5, by rw [hN.log]; exact a6,
    by rw [hN.snap]; exact a7, by rw [hN.base]; exact a8, by rw [hN.junk]; exact a9, by rw [hN.role]; exact a10,
    by rw [hla]; exact setInt_get?_self a11, by rw [hp]; exact a12⟩

/-- `LedCommit` only gains from more facts (`GC` removes some): false at `S`, false at a `GC` state. -/
theorem ledCommit_mono {S S₁ : State} {k : Nat} {c : Int} (hcfg : S₁.cfg = S.cfg) (hlog : S₁.log = S.log)
    (hl : S₁.leaders = S.leaders) (hm : S₁.msgs ⊆ S.msgs) (h : S.ledCommit k c = .ok false) :
    S₁.ledCommit k c = .ok false := by
  have hname : S₁.name k = S.name k := by unfold State.name; rw [hcfg]
  have hq : ∀ t, S₁.isQuorum (S₁.acked k t c) = true → S.isQuorum (S.acked k t c) = true := by
    intro t hq1
    unfold State.isQuorum at hq1 ⊢
    rw [hcfg] at hq1
    have hsub : S₁.acked k t c ⊆ S.acked k t c := by
      intro y hy
      rcases ((acked_mem S₁ k t c y).2).1 hy with h1 | ⟨h1, h2, h3⟩
      · exact ((acked_mem S k t c y).2).2 (Or.inl (by rw [h1, hname]))
      · refine ((acked_mem S k t c y).2).2 (Or.inr ⟨by rw [← hcfg]; exact h1, by rw [← hname]; exact h2, ?_⟩)
        obtain ⟨a, ha, ha'⟩ := List.any_eq_true.1 h3
        rw [hname] at ha'
        exact List.any_eq_true.2 ⟨a, hm ha, ha'⟩
    have := List.Nodup.length_le_of_subset (acked_mem S₁ k t c "").1.nodup hsub
    simp only [decide_eq_true_eq] at hq1 ⊢
    omega
  unfold State.ledCommit at h ⊢
  rw [hlog, hl, hname]
  revert h
  split
  · intro h; exact h
  · cases ha : atE (S.log[k]!) c with
    | error e => intro h; simp [ha] at h
    | ok e =>
      simp only [ha, ev_ok_bind]
      split
      · intro h; exact h
      · intro h
        simp only [ev_pure] at h ⊢
        cases hq1 : S₁.isQuorum (S₁.acked k e.term c)
        · rfl
        · rw [hq e.term hq1] at h; cases h

theorem C.sim_fsmApply : C.sim_fsmApply.law := by
  intro cfg S σ V i idx c k0 e hS hC hP hR hi hready hk00 hap hic hent hcmd hnc hcd hwhy
  refine takes_of_step (fun S' => Sim cfg S' σ (upd V i { V i with applied := idx }) ∧
    SimC S' σ (upd V i { V i with applied := idx }) ∧ TokOk S' (.cidx (nameOf i) c)) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, ⟨l0, ms0, d0, hfr⟩, hpk⟩ := gc_reach hS hP hstar
  have hC1 := hS1.com
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hkk : k = k0 := by
    have h1 : S₁.cfg.server[k0]? = some (nameOf i) := by rw [hfr]; exact hk00
    have := (idx_node hS1 h1).symm.trans hk
    exact (Except.ok.inj this).symm
  subst hkk
  have he : (atNode (nameOf i) (evApply idx e c)).e_ = .ok go!"fsm.apply" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evApply idx e c)).node_ = .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hix : (atNode (nameOf i) (evApply idx e c)).index_ = .ok (idx : Int) := Event.index_of _ rfl (by bits)
  have hen : (atNode (nameOf i) (evApply idx e c)).entry_ = .ok (entOf e) := Event.entry_of _ rfl (by bits)
  have hcmt : (atNode (nameOf i) (evApply idx e c)).commit_ = .ok (c : Int) := Event.commit_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hready
  have hla0 : S₁.lastApplied[k]! = ((V i).applied : Int) := get!_of hnode.2.2.2.2.2.2.2.2.2.2.1
  have hlog : S₁.log[k]! = logOf (V i).cur.log := get!_of hnode.2.2.2.2.2.1
  obtain ⟨hcL, hcC, hLC⟩ := cur_take_C hP hi (hS1.log i hi) (hC1.curDur' hP hi (hS1.log i hi)) hcd
  have hidxL : idx ≤ (V i).cur.log.length := by omega
  have hlate : S₁.lateApply k (atNode (nameOf i) (evApply idx e c)) = .ok false :=
    lateApply_false hsnap hix (by omega)
  have hcond : (decide ((idx : Int) > S₁.lastApplied[k]! ∧ (idx : Int) ≤ ((S₁.log[k]!).length : Int))) = true := by
    rw [hla0, hlog, logOf_length]; simp; omega
  have htype : ((entOf e).type != go!"command") = false := by
    simp [entOf, hcmd, kindName]
  have hat : atE (S₁.log[k]!) idx = .ok (entOf e) := by rw [hlog]; exact atE_entOf hent
  have hsk : S₁.skipped k idx = .ok false := skipped_false hlog hla0 hidxL hnc
  obtain ⟨c0, hc0, hc0ch, hc0d⟩ := hC1.commitOk i hi k hk0
  have hci0 : S₁.commitIndex[k]! = (c0 : Int) := get!_of hc0
  obtain ⟨L0, hch0, hpre0⟩ := hS1.chain
  have hviol1 : violated S₁ = [] := violated_nil hS1
  have hlt : k < S₁.lastApplied.length := getElem?_lt hnode.2.2.2.2.2.2.2.2.2.2.1
  have hlaset : (setInt S₁.lastApplied k idx)[k]! = (idx : Int) := get!_of (setInt_get?_self hnode.2.2.2.2.2.2.2.2.2.2.1)
  have hla' : ¬ (setInt S₁.lastApplied k idx)[k]! < S₁.lastApplied[k]! := by rw [hlaset, hla0]; omega
  have htn : S₁.stepTn (nameOf i) go!"fsm.apply" (atNode (nameOf i) (evApply idx e c)) = .ok S₁.tn :=
    stepTn_same (by decide) (by decide) (by decide) (by decide)
  have hj : S₁.stepJunk (nameOf i) go!"fsm.apply" k (atNode (nameOf i) (evApply idx e c)) = .ok S₁.junk :=
    stepJunk_same he (by decide) (by decide) (fun h => absurd h (by decide))
  have hno : ∃ notes, S₁.notes (nameOf i) (atNode (nameOf i) (evApply idx e c)) = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, he, replaces_false he (by decide),
      str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, ↓reduceIte, decide_false, ite_ok, decide_true,
      andM_ok_ok]
    exact ⟨_, rfl⟩
  obtain ⟨notes, hno⟩ := hno
  have hlateD : (HraftCheck.andM (pure (S₁.ready.has (nameOf i)))
      (do S₁.lateApply (← S₁.idx (nameOf i)) (atNode (nameOf i) (evApply idx e c)))) = .ok false := by
    simp only [hrd, ev_pure, andM_true, hk, ev_ok_bind, hlate]
  by_cases hle : (c : Int) ≤ S₁.commitIndex[k]!
  · -- the commit already the node's: no commit
    have hb : S₁.bind (atNode (nameOf i) (evApply idx e c)) =
        .ok (some { S₁ with lastApplied := setInt S₁.lastApplied k idx }) := by
      have hq : decide ((idx : Int) ≤ S₁.commitIndex[k]!) = true := decide_eq_true (by omega)
      simp +decide only [State.bind, State.fsmApply, State.seeCommit, he, hn, hlateD, andM_true, hlate, hrd, hk, hix, hcond, hen,
        htype, hat, hsk, hcmt, hle, hq, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, bne_self_eq_false, decide_true]
    have hrec : S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evApply idx e c)) = .ok {} := by
      have hle' : decide ((c : Int) ≤ S₁.commitIndex[k]!) = true := decide_eq_true hle
      simp +decide only [State.commitRecOf, he, hlateD, andM_true, hlate, hk, hcmt, hle, hle', HraftCheck.andM, HraftCheck.orM, bind,
        Except.bind, pure, Except.pure, ↓reduceIte, hrd, hlate]
    have ht := track_apply0 (ns := { S₁ with lastApplied := setInt S₁.lastApplied k idx }) he (by decide) hrec hk
      (fun X hX => sms_ok he hix hen hent (L' := L0) (by rw [hch0, logOf_length] at hc0ch; omega) hpre0
        (take_eq_of_take_eq hLC (by omega)) X (by rw [hX, hch0]))
      rfl rfl (Int.lt_irrefl _) hsnap hsnap hbase hla'
    have hst := step_eq he (by decide) hb hn (replied_local he (by decide) (by decide) (by decide) (by decide))
      ht htn hk hj hno
    refine ⟨_, _, hst, ?_⟩
    obtain ⟨h1, h2, h3⟩ := nocommit_post (hown := hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)) (X := { { { S₁ with lastApplied := setInt S₁.lastApplied k idx } with
        chain := S₁.chain, termLen := S₁.termLen, srvLen := S₁.srvLen, viol := S₁.viol } with
        tn := S₁.tn, junk := S₁.junk, i := S₁.i + 1 }) (V' := upd V i { V i with applied := idx }) (hVf := updApplied_flight V i idx) hS1 hC1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun m hm => Or.inl hm) (fun m hm => hm)
      (fun j => updApplied_dur V i idx j)
      (by refine apply_nodes hS1 hnode ?_ idx ?_ ?_ <;>
          first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | rfl)
    exact ⟨h1, h2, h3, tokCidx_of hk rfl hle⟩
  -- the commit moved
  have hc0' : 0 < c := by rw [hci0] at hle; omega
  have hle' : decide ((c : Int) ≤ S₁.commitIndex[k]!) = false := decide_eq_false hle
  have hgt : decide ((c : Int) > S₁.commitIndex[k]!) = true := decide_eq_true (by omega)
  have hs1 : subSeq (S₁.log[k]!) 1 c = .ok (logOf (σ.C.take c)) := by
    rw [hlog, subSeq_logOf hc0' hcL, hLC]
  have hcp := cep_ok hS1 hC1 hP hi hnode hcd
  have hlen := logOf_C_take_length hcC
  obtain ⟨⟨L', hL', hpre'⟩, hge', hgc'⟩ := chainNext_ok hS1 hcC
  have hci_set : (setInt S₁.commitIndex k c)[k]! = (c : Int) := get!_of (setInt_get?_self hc0)
  -- the common tail: `Track` with the commit, then `Sim` and `SimC`
  have hmoved : ∀ (t : Int) (fl : Bool) (T0 k' p : Nat) (ns : State), (T0 : Int) ≤ t → t ≤ ((V i).cur.term : Int) →
      c ≤ k' → CommitW σ T0 k' p →
      (fl = true → c ≤ (ns.confirmed[k]!).index) →
      NodeEqC S₁ ns → ns.lastApplied = setInt S₁.lastApplied k idx → ns.pending = S₁.pending →
      ns.chain = S₁.chain → ns.termLen = S₁.termLen → ns.srvLen = S₁.srvLen → ns.leaders = S₁.leaders →
      ns.votes = S₁.votes → ns.ledLog = S₁.ledLog → ns.viol = S₁.viol → ns.tn = S₁.tn →
      ns.commitIndex = setInt S₁.commitIndex k c → ns.confirmed.length = S₁.confirmed.length →
      (∀ m ∈ ns.msgs, m ∈ S₁.msgs ∨ FactOk σ m) → S₁.msgs ⊆ ns.msgs → ns.junk = S₁.junk → ns.i = S₁.i →
      S₁.bind (atNode (nameOf i) (evApply idx e c)) = .ok (some ns) →
      S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evApply idx e c)) = .ok { c := c, t := t, follower := fl } →
      ∃ S' notes, S₁.step (atNode (nameOf i) (evApply idx e c)) = .ok (some (S', notes)) ∧ violated S' = [] ∧
        (Sim cfg S' σ (upd V i { V i with applied := idx }) ∧ SimC S' σ (upd V i { V i with applied := idx }) ∧
          TokOk S' (.cidx (nameOf i) c)) := by
    intro t fl T0 k' p ns hT0 htc hck hcom hb7 hN hla hp hch htl hsl hl hv hll hvi htn' hci hcf hms hsub hjk hii hb hrec
    obtain ⟨old, ht, hold1, hold0, hold2⟩ := track_commit (s := S₁) (ns := ns) (newC := logOf (σ.C.take c)) he (by decide)
      hrec hk (show ((c : Nat) : Int) > 0 by omega) (by rw [hN.log]; exact hs1)
      (by rw [hch0]; exact comparable_of_prefix (X := logOf σ.C) (hpre0.map _) ((List.take_prefix _ _).map _))
      (fun X hX => sms_ok he hix hen hent (L' := L') (by rw [hL', logOf_length] at hgc'; omega) hpre'
        (take_eq_of_take_eq hLC (by omega)) X (by rw [hX, hL']))
      (fun j' hj' hr' hlt' => by
        rw [hN.role] at hr'
        rw [hN.currentTerm] at hlt'
        rw [hN.log]
        exact lc_ok hS1 hC1 hP hcom hck hT0 j' hj' hr' hlt')
      (by rw [hN.role]) (by rw [hN.log]) (by rw [hN.log, hlog]; exact hcp.2) hcp.1
      (by rw [hN.currentTerm]; exact Int.lt_irrefl _) hb7 (by rw [hN.snap]; exact hsnap) hsnap
      (by rw [hN.base]; exact hbase) (by rw [hla]; exact hla')
    have hst := step_eq he (by decide) hb hn (replied_local he (by decide) (by decide) (by decide) (by decide))
      ht htn hk hj hno
    refine ⟨_, _, hst, ?_⟩
    have key : ∀ X : State, NodeEqC ns X → X.lastApplied = ns.lastApplied → X.pending = ns.pending →
        X.chain = chainNext S₁ (logOf (σ.C.take c)) →
        X.termLen = S₁.termLen.with t (imax old (logOf (σ.C.take c)).length) →
        X.srvLen = setInt S₁.srvLen k (imax (S₁.srvLen[k]!) (logOf (σ.C.take c)).length) →
        X.leaders = ns.leaders → X.votes = ns.votes → X.ledLog = ns.ledLog → X.viol = S₁.viol → X.tn = S₁.tn →
        X.msgs = ns.msgs → X.commitIndex = ns.commitIndex → X.confirmed = ns.confirmed →
        violated X = [] ∧ (Sim cfg X σ (upd V i { V i with applied := idx }) ∧
          SimC X σ (upd V i { V i with applied := idx }) ∧ TokOk X (.cidx (nameOf i) c)) := by
      intro X hX hXla hXp hXch hXtl hXsl hXl hXv hXll hXvi hXtn hXm hXci hXcf
      have hN' : NodeEqC S₁ X := ⟨hX.cfg.trans hN.cfg, hX.ready.trans hN.ready, hX.currentTerm.trans hN.currentTerm,
        hX.voteTerm.trans hN.voteTerm, hX.voteFor.trans hN.voteFor, hX.log.trans hN.log, hX.snap.trans hN.snap,
        hX.base.trans hN.base, hX.junk.trans hN.junk, hX.role.trans hN.role, hX.transfer.trans hN.transfer⟩
      have hpost := commit_post (X := X) (V' := upd V i { V i with applied := idx }) (hown := hS1.own.keep hN'.cfg hN'.transfer hXtn (upd_xt V i _ rfl rfl)) (hVf := updApplied_flight V i idx) (hfind := hold2) (hctk := by first | exact htc | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast hT') | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption))) hS1 hC1 hP hi hnode hc0' hcd
        hold1 hold0 ⟨T0, k', p, hT0, hck, hcom⟩ hN'.cfg hXch hXtl hXsl (hXl.trans hl) (hXv.trans hv)
        (hXll.trans hll) hXvi hXtn hN'.currentTerm (by rw [hXm]; exact hms) (by rw [hXm]; exact hsub)
        (fun j => updApplied_dur V i idx j)
        (apply_nodes hS1 hnode hN' idx (hXla.trans hla) (hXp.trans hp))
        ⟨c, by rw [hXci, hci]; exact setInt_get?_self hc0, Or.inl (Nat.le_refl _)⟩
        (fun k' hk' => by rw [hXci, hci]; exact setInt_get?_ne _ _ hk') (by rw [hXcf]; exact hcf)
      exact ⟨violated_keep hviol1 (hXl.trans hl) (hXv.trans hv) hXvi, hpost.1, hpost.2,
        tokCidx_of hk hN'.cfg (by rw [hXci, hci, hci_set]; exact Int.le_refl _)⟩
    exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hjk.symm, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rcases hwhy with hw | ⟨T', hT', hlo⟩ | ⟨src, prev, pt, ents, lci, hfl, hmsg, hcl, hcl2, hlsrc, hacked, hae, hag⟩
  · have hcieq : S₁.commitIndex = S.commitIndex := by rw [hfr]
    rw [hcieq] at hle; omega
  · -- a leader commit (`LedCommit`)
    obtain ⟨hl1, hl2, hl3, ⟨kc, pc, hkc', hcomc⟩, hack⟩ := hlo
    have hterm := termAt_C_led hP hl2 hl3 hkc' hcomc
    have hacks : AckIn S₁ σ i T' c := ackIn_of (hack.mono htok1) (fun m' hm' hge _ => by
      rw [posN_of_idx hk, hci0] at hge; rw [hci0] at hle; omega)
    obtain ⟨hlc', e', hae_, het⟩ := ledCommit_true hS1 hP hnode hc0' hcL hLC (by rw [hfr]; exact hl1) hterm hacks
    have hq : decide ((idx : Int) ≤ (setInt S₁.commitIndex k c)[k]!) = true := decide_eq_true (by rw [hci_set]; omega)
    let ns2 : State := { { S₁ with commitIndex := setInt S₁.commitIndex k c } with lastApplied := setInt S₁.lastApplied k idx }
    apply hmoved (T' : Int) false T' kc pc ns2 (Int.le_refl _) (by first | exact Int.le_refl _ | (rw [hcur, hTd]; exact Int.le_refl _) | exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption)) hkc' (CommitW.of_commits hP hcomc) (fun h => by cases h)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun m hm => Or.inl hm) (fun m hm => hm) rfl rfl
    · simp +decide only [State.bind, State.fsmApply, State.seeCommit, he, hn, hlateD, andM_true, hlate, hrd, hk, hix, hcond, hen,
        htype, hat, hsk, hcmt, hle, hlc', hq, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, bne_self_eq_false, decide_true]
      all_goals rfl
    · simp +decide only [State.commitRecOf, State.applyFollows, State.ledRec, he, hlateD, andM_true, hlate, hk, hcmt, hle', hgt, hlc',
        hae_, het, hle, HraftCheck.andM, HraftCheck.orM, HraftCheck.notM, bind, Except.bind, pure, Except.pure,
        ↓reduceIte, hrd, hlate]
  · -- a follower commit within the pending request (`SeeCommit`'s third arm)
    have hsubm : S₁.msgs ⊆ S.msgs := (gcStar_props hstar (named_of_sim hS hP)).2.2.2.1
    generalize hTd : (V i).cur.term = T at *
    obtain ⟨eL, heL, hlcases⟩ := ledCommit_cases (S := S₁) (k := k) hlog hc0' hcL
    rcases hlcases with hlcF1 | ⟨hlc', hlh, hqq⟩
    rotate_left
    · -- (helper fx) the binding's `LedCommit` holds: a commit of the entry's term, by `RunInv`
      have hself : σ.leader (github_com.hashicorp.raft.proto.termAt σ.C c) = some i →
          ∃ m, c ≤ m ∧ σ.acked i (github_com.hashicorp.raft.proto.termAt σ.C c) m := by
        intro hl
        generalize hte : github_com.hashicorp.raft.proto.termAt σ.C c = te at hl ⊢
        have h1 : te ≤ T := by have := leader_le_cur hS1 hC1 hP hi hl; rw [hTd] at this; exact this
        have h2 : T ≤ σ.term i := (hP.2.2.2.2.2.1 i T _ hacked).2.2.2.1
        have h3 := leader_le_term hP hl
        by_cases hlt : te < σ.term i
        · have hagC : agree σ.C (σ.llog te) c := by
            have := hP.2.2.1.2.2.2.1 c hc0' hcC
            rwa [hte] at this
          have htl : github_com.hashicorp.raft.proto.termAt (σ.llog te) c = te := by
            rw [← agree_termAt hagC (Nat.le_refl c), hte]
          have hlen0 : σ.len0 te < c := by
            apply Nat.lt_of_not_le
            intro hle0
            have := (hP.2.1.1 te i hl).2.2.2.2.2.1 c hc0' hle0
            omega
          exact ⟨_, hagC.2.1, hR.2 te i hl hlt (by have := hagC.2.1; omega)⟩
        · have : te = T := by omega
          subst this
          exact ⟨prev + ents.length, hcl2, hacked⟩
      obtain ⟨het, hlT, hcw⟩ := ledCommitW hS1 hP hR hnode hc0' hcL hLC heL hlh hqq hself
      have hq : decide ((idx : Int) ≤ (setInt S₁.commitIndex k c)[k]!) = true :=
        decide_eq_true (by rw [hci_set]; omega)
      let ns2 : State := { { S₁ with commitIndex := setInt S₁.commitIndex k c } with
        lastApplied := setInt S₁.lastApplied k idx }
      apply hmoved (github_com.hashicorp.raft.proto.termAt σ.C c : Int) false
        (github_com.hashicorp.raft.proto.termAt σ.C c) c 1 ns2 (Int.le_refl _)
        (by have := leader_le_cur hS1 hC1 hP hi hlT; rw [hTd] at this; exact_mod_cast this)
        (Nat.le_refl c) hcw (fun h => by cases h)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun m hm => Or.inl hm) (fun m hm => hm) rfl rfl
      · simp +decide only [State.bind, State.fsmApply, State.seeCommit, he, hn, hlateD, andM_true, hlate, hrd, hk, hix, hcond, hen,
          htype, hat, hsk, hcmt, hle, hlc', hq, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, bne_self_eq_false, decide_true]
        all_goals rfl
      · simp +decide only [State.commitRecOf, State.applyFollows, State.ledRec, he, hlateD, andM_true, hlate, hk, hcmt, hle', hgt, hlc',
          heL, het, hle, HraftCheck.andM, HraftCheck.orM, HraftCheck.notM, bind, Except.bind, pure, Except.pure,
          ↓reduceIte, hrd, hlate]
    let m := aeFact src i T prev pt ents lci
    have hpend1 : S₁.pending[k]! = some m := by rw [get!_of hnode.2.2.2.2.2.2.2.2.2.2.2, hfl]
    have hmsg1 : m ∈ S₁.msgs := by
      apply hpk m k hmsg rfl
      · show S.idx (nameOf i) = .ok k; exact idx_node hS hk00
      · rw [hfr] at hpend1; exact hpend1
    have hfh : factsHas S₁.msgs m = true := (ev_factsHas_iff _ _).2 hmsg1
    have hct : S₁.currentTerm[k]! = (T : Int) := by rw [get!_of hnode.2.2.1, hTd]
    have hctm : (S₁.currentTerm[k]! != m.term) = false := by rw [hct]; simp [m, aeFact]
    obtain ⟨hpm, hmu⟩ := agree_match hae hag
    have hpo : S₁.prevOk k m = .ok true := prevOk_true hlog rfl rfl hpm
    have hhf : S₁.hasFirst k m (m.entries.length : Int) = .ok true := by
      have : (m.entries.length : Int) = (ents.length : Int) := by simp [m, aeFact, logOf_length]
      rw [this]; exact hasFirst_true hlog rfl rfl hmu
    have hname : S₁.name k = nameOf i := get!_of hnode.1
    have hackeq : ({ type := go!"ack", src := S₁.name k, dst := m.src, term := m.term, index := m.prevLogIndex + m.entries.length } : Fact) = ackFactOf i src T (prev + ents.length) := by
      simp [ackFactOf, m, aeFact, hname, logOf_length]
    have hfo : FactOk σ (ackFactOf i src T (prev + ents.length)) :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, src, T, prev + ents.length, rfl, hlsrc, hacked⟩)))
    have hcm : decide ((c : Int) ≤ m.commit) = true := decide_eq_true (by simp [m, aeFact]; omega)
    have hkc : k < S₁.confirmed.length := by
      have := getElem?_lt hk0; have := hC1.confLen; omega
    obtain ⟨_, _, _, T0, k', p, hT0, hk', hcom⟩ := AEok.lci_C hP hae (by omega)
    have hq : decide ((idx : Int) ≤ (setInt S₁.commitIndex k c)[k]!) = true := decide_eq_true (by rw [hci_set]; omega)
    let M := factsAdd S₁.msgs (ackFactOf i src T (prev + ents.length))
    let Cf := S₁.confirmAck k m.term (m.prevLogIndex + m.entries.length)
    let ns3 : State := { { { S₁ with msgs := M, confirmed := Cf } with commitIndex := setInt S₁.commitIndex k c } with lastApplied := setInt S₁.lastApplied k idx }
    apply hmoved (T : Int) true T0 k' p ns3
      (by omega) (by first | exact Int.le_refl _ | (rw [hcur, hTd]; exact Int.le_refl _) | exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption)) (by omega) (CommitW.of_commits hP hcom)
      (fun _ => by
        have h1 := confirmAck_get (S := S₁) hkc m.term (m.prevLogIndex + m.entries.length)
        have : m.prevLogIndex + (m.entries.length : Int) = ((prev + ents.length : Nat) : Int) := by
          simp [m, aeFact, logOf_length]
        show (c : Int) ≤ ((S₁.confirmAck k m.term (m.prevLogIndex + m.entries.length))[k]!).index
        rw [this] at h1 ⊢; omega)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (confirmAck_length _ _ _ _)
      (by
        intro x hx
        rcases (mem_factsAdd _ _ _).mp hx with h | h
        · exact Or.inl h
        · rw [h]; exact Or.inr hfo)
      (fun x hx => (mem_factsAdd _ _ _).mpr (Or.inl hx)) rfl rfl
    · simp +decide only [State.bind, State.fsmApply, State.seeCommit, he, hn, hlateD, andM_true, hlate, hrd, hk, hix, hcond, hen,
        htype, hat, hsk, hcmt, hle, hlcF1, hpend1, hfh, hctm, hpo, hhf, hackeq, hcm, hq, bind, Except.bind, pure,
        Except.pure, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, bne_self_eq_false, decide_true]
      all_goals rfl
    · simp +decide only [State.commitRecOf, State.applyFollows, he, hlateD, andM_true, hlate, hk, hcmt, hle', hle, hgt, hlcF1, hpend1,
        HraftCheck.andM, HraftCheck.orM, HraftCheck.notM, bind, Except.bind, pure, Except.pure, ↓reduceIte, hrd,
        hlate]
      all_goals rfl

/-! ## rpc.reply of a vote or a pre-vote whose commit moved -/

namespace C

/-- **rpc.reply, a vote or pre-vote whose commit moved** (B 349-368, `LateCommit` at B 353; supersedes
`Sim/Defs.lean`'s `sim_replyVoteMoved.law`): as the unmoved laws (`sim_replyVote`, `sim_replyPrevote`), the
reported commit `cm` above the node's, within its durable prefix (`durLb`), a leader commit of a term `≤`
the node's (R4's leader `cidxProv`). (A follower commit of the node is reported, with its commit, by the
reply of the request that set it before any later reply: `flushReply`; the Report proof shows it.) The
reply's tokens: the grant's, and the pre-grant's given the pre-vote request's. -/
abbrev sim_replyVoteMoved.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i c : SID) (kind : Str)
    (T li lt rt cm k : Nat) (g : Bool),
    Sim cfg S σ V → SimC S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → c ∈ σ.srvs →
    S.cfg.server[k]? = some (nameOf i) → (kind = go!"vote" ∨ kind = go!"prevote") →
    (g = true → kind = go!"vote" → ⟨nameOf i, (T : Int), nameOf c⟩ ∈ S.votes ∧ ∃ L b, σ.votes i T = some (c, L, b)) →
    (g = true → kind = go!"prevote" → c ≠ i ∧ (V i).cur.term ≤ T ∧ upToDate li lt (V i).cur.log) →
    (g = false → kind = go!"vote" → rt ≤ (V i).cur.term) →
    S.commitIndex[k]! < cm → cm ≤ (σ.srv i).dur.1 → (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' cm) →
    ∃ S', Takes S (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧
      Sim cfg S' σ V ∧ SimC S' σ V ∧
      (g = true → kind = go!"vote" → TokOk S' (.fact (grantFactOf i c T))) ∧
      (g = true → kind = go!"prevote" → PvTok S c T li lt → TokOk S' (.fact (preGrantFactOf i c T))) ∧
      TokOk S' (.cidx (nameOf i) cm)

end C

theorem C.sim_replyVoteMoved : C.sim_replyVoteMoved.law := by
  intro cfg S σ V i c kind T li lt rt cm k0 g hS hC hP hi hready hc hk00 hkind hgv hgp hgf hmv hcd hwhy
  refine takes_of_step (fun S' => Sim cfg S' σ V ∧ SimC S' σ V ∧
      (g = true → kind = go!"vote" → TokOk S' (.fact (grantFactOf i c T))) ∧
      (g = true → kind = go!"prevote" → PvTok S c T li lt → TokOk S' (.fact (preGrantFactOf i c T))) ∧
      TokOk S' (.cidx (nameOf i) cm)) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, ⟨l0, ms0, d0, hfr⟩, -⟩ := gc_reach hS hP hstar
  have hC1 := hS1.com
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hkk : k = k0 := by
    have h1 : S₁.cfg.server[k0]? = some (nameOf i) := by rw [hfr]; exact hk00
    have := (idx_node hS1 h1).symm.trans hk
    exact (Except.ok.inj this).symm
  subst hkk
  have hmv1 : S₁.commitIndex[k]! < (cm : Int) := by
    have : S₁.commitIndex = S.commitIndex := by rw [hfr]
    rw [this]; exact hmv
  have he : (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).e_ =
      .ok go!"rpc.reply" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).node_ =
      .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).kind_ =
      .ok kind := Event.kind_of _ rfl (by bits)
  have hsr : (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).src_ =
      .ok (nameOf c) := Event.src_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).req_ =
      .ok (rvReqOf T li lt) := Event.req_of _ rfl (by bits)
  have hrs : (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).resp_ =
      .ok (rvRespOf rt g) := Event.resp_of _ rfl (by bits)
  have hcmt : (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).commit_ =
      .ok (cm : Int) := Event.commit_of _ rfl (by bits)
  have hrt : (rvReqOf T li lt).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrli : (rvReqOf T li lt).lastLogIndex_ = .ok (li : Int) := Req.lastLogIndex_of _ rfl (by bits)
  have hrlt : (rvReqOf T li lt).lastLogTerm_ = .ok (lt : Int) := Req.lastLogTerm_of _ rfl (by bits)
  have hgr : (rvRespOf rt g).granted_ = .ok g := Resp.granted_of _ rfl (by bits)
  have hrsT : (rvRespOf rt g).term_ = .ok (rt : Int) := Resp.term_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hready
  have hpv : preVoteFact (nameOf c) (rvReqOf T li lt) = .ok (pvFactOf c T li lt) := by
    simp only [preVoteFact, hrt, hrli, hrlt, ev_ok_bind, ev_pure]; rfl
  have hpg : preGrantFact (nameOf i) (nameOf c) (rvReqOf T li lt) = .ok (preGrantFactOf i c T) := by
    simp only [preGrantFact, hrt, ev_ok_bind, ev_pure]; rfl
  have hmvD : S₁.moved k (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) =
      .ok true := by
    unfold State.moved; rw [hcmt]; simp only [ev_ok_bind, ev_pure, decide_eq_true hmv1]
  have hct := getElem!_of_simNode_ct hnode
  have hlog : S₁.log[k]! = logOf (V i).cur.log := get!_of hnode.2.2.2.2.2.1
  obtain ⟨c0, hc0, hc0ch, hc0d⟩ := hC1.commitOk i hi k hk0
  have hci0 : S₁.commitIndex[k]! = (c0 : Int) := get!_of hc0
  have hc0' : 0 < cm := by rw [hci0] at hmv1; omega
  -- `LedCommit`
  obtain ⟨T', hT', hl1, hl2, hl3, ⟨kc, pc, hkc', hcomc⟩, hack⟩ := hwhy
  obtain ⟨hcL, hcC, hLC⟩ := cur_take_C hP hi (hS1.log i hi) (hC1.curDur' hP hi (hS1.log i hi)) hcd
  have hterm := termAt_C_led hP hl2 hl3 hkc' hcomc
  have hacks : AckIn S₁ σ i T' cm := ackIn_of (hack.mono htok1) (fun m' hm' hge _ => by
    rw [posN_of_idx hk, hci0] at hge; rw [hci0] at hmv1; omega)
  obtain ⟨hlc', e', hae_, het⟩ := ledCommit_true hS1 hP hnode hc0' hcL hLC (by rw [hfr]; exact hl1) hterm hacks
  -- the binding's successor: the facts it adds, the commit set
  have hbind : ∃ ms : List Fact, (∀ m ∈ ms, m ∈ S₁.msgs ∨ FactOk σ m) ∧ S₁.msgs ⊆ ms ∧
      S₁.bind (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) =
        .ok (some { S₁ with msgs := ms, commitIndex := setInt S₁.commitIndex k cm }) ∧
      (g = true → kind = go!"vote" → grantFactOf i c T ∈ ms) ∧
      (g = true → kind = go!"prevote" → PvTok S₁ c T li lt → ∀ X : State, X.msgs = ms → X.cfg = S₁.cfg →
        X.currentTerm = S₁.currentTerm → TokOk X (.fact (preGrantFactOf i c T))) := by
    rcases hkind with rfl | rfl
    · cases g with
      | true =>
        obtain ⟨hvm, L, b, hv⟩ := hgv rfl rfl
        have hvh : votesHas S₁.votes ⟨nameOf i, (T : Int), nameOf c⟩ = true :=
          List.any_eq_true.mpr ⟨_, by rw [hfr]; exact hvm, beq_self_eq_true _⟩
        refine ⟨factsAdd S₁.msgs (grantFactOf i c T), ?_, fun m hm => (mem_factsAdd _ _ _).mpr (Or.inl hm), ?_,
          (fun _ _ => (mem_factsAdd _ _ _).mpr (Or.inr rfl)), (fun _ h => absurd h (by decide))⟩
        · intro m hm
          rcases (mem_factsAdd _ _ _).mp hm with h | h
          · exact Or.inl h
          · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, c, T, rfl, L, b, hv⟩)))
        · simp +decide only [State.bind, State.reply, State.commitMove, State.lateCommit, he, hkd, hn, hk, hrd,
            hsr, hrq, hrs, hcmt, hrt, hgr, hvh, hmvD, hlc', bind, Except.bind, pure, Except.pure, ↓reduceIte,
            Bool.not_true, Bool.false_eq_true]
          all_goals rfl
      | false =>
        have hle : decide ((rt : Int) ≤ S₁.currentTerm[k]!) = true := by
          rw [hct]; have := hgf rfl rfl; simp; omega
        refine ⟨S₁.msgs, fun m hm => Or.inl hm, fun m hm => hm, ?_, (fun h => by cases h), (fun h => by cases h)⟩
        simp +decide only [State.bind, State.reply, State.commitMove, State.lateCommit, he, hkd, hn, hk, hrd,
          hsr, hrq, hrs, hcmt, hrt, hgr, hrsT, hle, hmvD, hlc', bind, Except.bind, pure, Except.pure, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true]
        all_goals rfl
    · cases g with
      | false =>
        refine ⟨S₁.msgs, fun m hm => Or.inl hm, fun m hm => hm, ?_, (fun h => by cases h), (fun h => by cases h)⟩
        simp +decide only [State.bind, State.reply, State.commitMove, State.lateCommit, he, hkd, hn, hk, hrd,
          hsr, hrq, hrs, hcmt, hrt, hgr, hmvD, hlc', bind, Except.bind, pure, Except.pure, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true]
        all_goals rfl
      | true =>
        obtain ⟨hci, hTg, hup⟩ := hgp rfl rfl
        have hne : (nameOf c != nameOf i) = true := by
          simp only [bne_iff_ne, ne_eq]; exact fun e => hci (nameOf_inj e)
        have hTge : decide ((pvFactOf c T li lt).term ≥ S₁.currentTerm[k]!) = true := by
          rw [hct]; simp [pvFactOf, voteFactOf]; omega
        have hutd : S₁.upToDate (pvFactOf c T li lt) k = true := upToDate_logOf hlog _ rfl rfl hup
        let ms := if factsHas S₁.msgs (pvFactOf c T li lt) then factsAdd S₁.msgs (preGrantFactOf i c T) else S₁.msgs
        refine ⟨ms, ?_, ?_, ?_, (fun _ h => absurd h (by decide)), ?_⟩
        · intro m hm
          by_cases hf : factsHas S₁.msgs (pvFactOf c T li lt) = true
          · simp only [ms, hf, ↓reduceIte] at hm
            rcases (mem_factsAdd _ _ _).mp hm with h | h
            · exact Or.inl h
            · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, c, T, rfl, hi, hc⟩))))))
          · simp only [ms, hf, Bool.false_eq_true, ↓reduceIte] at hm; exact Or.inl hm
        · intro m hm
          by_cases hf : factsHas S₁.msgs (pvFactOf c T li lt) = true
          · simp only [ms, hf, ↓reduceIte]; exact (mem_factsAdd _ _ _).mpr (Or.inl hm)
          · simp only [ms, hf, Bool.false_eq_true, ↓reduceIte]; exact hm
        · simp +decide only [State.bind, State.reply, State.commitMove, State.lateCommit, he, hkd, hn, hk, hrd,
            hsr, hrq, hrs, hcmt, hrt, hgr, hmvD, hlc', hpv, hpg, hne, hTge, hutd, bind, Except.bind, pure,
            Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false]
          cases hf : factsHas S₁.msgs (pvFactOf c T li lt) <;> simp [ms, hf]
        · intro _ _ hpv1 X hm hcfg hctX
          unfold TokOk preGrantFactOf
          simp +decide only [↓reduceIte]
          by_cases hf : factsHas S₁.msgs (pvFactOf c T li lt) = true
          · left; rw [hm]; simp only [ms, hf, ↓reduceIte]; exact (mem_factsAdd _ _ _).mpr (Or.inr rfl)
          · right
            rcases hpv1 with h | h
            · exact absurd ((ev_factsHas_iff _ _).2 h) hf
            · rw [posN_congr hcfg, hctX]; exact h
  obtain ⟨ms, hms, hsub, hb, htokG, htokP⟩ := hbind
  have hrec : S₁.commitRecOf (nameOf i) (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt)
      (rvRespOf rt g) cm)) = .ok { c := cm, t := (T' : Int), follower := false } := by
    have hnle : ¬ ((cm : Int) ≤ S₁.commitIndex[k]!) := by omega
    have hnleD : decide ((cm : Int) ≤ S₁.commitIndex[k]!) = false := decide_eq_false hnle
    rcases hkind with rfl | rfl <;>
    simp +decide only [State.commitRecOf, State.ledRec, he, hkd, hrd, hcmt, hk, hnleD, hnle, hae_, het,
      HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true]
  have hr : S₁.replied { S₁ with msgs := ms, commitIndex := setInt S₁.commitIndex k cm }
      (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) =
      .ok { S₁ with msgs := ms, commitIndex := setInt S₁.commitIndex k cm } := by
    rcases hkind with rfl | rfl <;>
    simp +decide only [State.replied, State.repliedDone, State.repliedPending, he, hkd,
      HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  have htn : S₁.stepTn (nameOf i) go!"rpc.reply" (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt)
      (rvRespOf rt g) cm)) = .ok S₁.tn := by
    rcases hkind with rfl | rfl <;>
    simp +decide only [State.stepTn, he, hkd, HraftCheck.andM, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  have hj : S₁.stepJunk (nameOf i) go!"rpc.reply" k (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt)
      (rvRespOf rt g) cm)) = .ok S₁.junk := by
    simp +decide only [State.stepJunk, State.replaces, he, HraftCheck.andM, bind, Except.bind, pure, Except.pure,
      ↓reduceIte]
  have hno : ∃ notes, S₁.notes (nameOf i) (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt)
      (rvRespOf rt g) cm)) = .ok notes := by
    rcases hkind with rfl | rfl <;>
    simp +decide only [State.notes, State.electing, he, hkd, HraftCheck.andM, bind, Except.bind,
      pure, Except.pure, ↓reduceIte] <;>
    exact ⟨_, rfl⟩
  obtain ⟨notes, hno⟩ := hno
  have hs1 : subSeq (S₁.log[k]!) 1 cm = .ok (logOf (σ.C.take cm)) := by
    rw [hlog, subSeq_logOf hc0' hcL, hLC]
  obtain ⟨L0, hch0, hpre0⟩ := hS1.chain
  have hcp := cep_ok hS1 hC1 hP hi hnode hcd
  have hlen := logOf_C_take_length hcC
  have hviol1 : violated S₁ = [] := violated_nil hS1
  obtain ⟨old, ht, hold1, hold0, hold2⟩ := track_commit (s := S₁)
    (ns := { S₁ with msgs := ms, commitIndex := setInt S₁.commitIndex k cm })
    (newC := logOf (σ.C.take cm)) he (by decide) hrec hk (show ((cm : Nat) : Int) > 0 by omega) hs1
    (by rw [hch0]; exact comparable_of_prefix (X := logOf σ.C) (hpre0.map _) ((List.take_prefix _ _).map _))
    (fun X _ => smsBad_off he (by decide) X)
    (fun j' hj' hr' hlt' => lc_ok hS1 hC1 hP (CommitW.of_commits hP hcomc) hkc' (Int.le_refl _) j' hj' hr' hlt')
    rfl rfl (by show (do isPrefix (← subSeq _ 1 _) (S₁.log[k]!)) = _; rw [hlog]; exact hcp.2) hcp.1
    (Int.lt_irrefl _) (fun h => by cases h) hsnap hsnap hbase (Int.lt_irrefl _)
  have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
  refine ⟨_, _, hst, ?_⟩
  have key : ∀ X : State, X.transfer = S₁.transfer → X.cfg = S₁.cfg → X.chain = chainNext S₁ (logOf (σ.C.take cm)) →
      X.termLen = S₁.termLen.with (T' : Int) (imax old (logOf (σ.C.take cm)).length) →
      X.srvLen = setInt S₁.srvLen k (imax (S₁.srvLen[k]!) (logOf (σ.C.take cm)).length) →
      X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.viol = S₁.viol → X.tn = S₁.tn →
      X.currentTerm = S₁.currentTerm → X.msgs = ms → X.commitIndex = setInt S₁.commitIndex k cm →
      X.confirmed = S₁.confirmed → (∀ x ∈ σ.srvs, ∃ k, SimNode X k x (V x)) →
      violated X = [] ∧ (Sim cfg X σ V ∧ SimC X σ V ∧
        (g = true → kind = go!"vote" → TokOk X (.fact (grantFactOf i c T))) ∧
        (g = true → kind = go!"prevote" → PvTok S c T li lt → TokOk X (.fact (preGrantFactOf i c T))) ∧
        TokOk X (.cidx (nameOf i) cm)) := by
    intro X htrX hcfg hch htl hsl hl hv hll hvi htn' hctX hm hci hcf hnodes
    have hpost := commit_post (X := X) (V' := V) (hown := hS1.own.keep hcfg htrX htn' (fun _ => ⟨rfl, rfl⟩)) (hVf := fun _ _ h => h) (hfind := hold2) (hctk := by first | exact htc | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast hT') | (show ((_ : Nat) : Int) ≤ _; exact_mod_cast leader_le_cur hS1 hC1 hP hi (by assumption))) hS1 hC1 hP hi hnode hc0' hcd hold1 hold0
      ⟨T', kc, pc, Int.le_refl _, hkc', CommitW.of_commits hP hcomc⟩ hcfg hch htl hsl hl hv hll hvi htn' hctX
      (by rw [hm]; exact hms) (by rw [hm]; exact hsub) (fun _ => ⟨rfl, rfl, rfl⟩) hnodes
      ⟨cm, by rw [hci]; exact setInt_get?_self hc0, Or.inl (Nat.le_refl _)⟩
      (fun k' hk' => by rw [hci]; exact setInt_get?_ne _ _ hk') (by rw [hcf])
    refine ⟨violated_keep hviol1 hl hv hvi, hpost.1, hpost.2, ?_, ?_,
      tokCidx_of hk hcfg (by rw [hci, get!_of (setInt_get?_self (v := (cm : Int)) hc0)]; exact Int.le_refl _)⟩
    · intro h1 h2
      unfold TokOk grantFactOf
      simp +decide only [↓reduceIte]
      left; rw [hm]; exact htokG h1 h2
    · intro h1 h2 hpvt
      apply htokP h1 h2 (PvTok.gcStar hpvt hstar) X hm hcfg hctX
  exact key _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx => hS1.nodes x hx)

end HraftSim
end EtcdGrove
end Perennial
