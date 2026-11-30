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

The commit invariants `Sim` does not have are `SimC` (this file's own structure, kept apart from
`Sim` so that the other helpers' laws need not change: every one of them keeps the commit indexes,
`chain` and `termLen`, and `SimC.keep` is their frame): every checker commit index is within
`chain` and the node's durable prefix (`IDur`), an announced write never cuts the durable prefix
(raft's `pendPre`), a node reported leader announces no truncation, and a recorded leadership not
over has its leader log.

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

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-! ## The commit invariants -/

/-- **The commit invariants** (helper sd, beside `Sim`):
- `commitOk`: a server's checker commit index is a number within `chain` and within raft's durable
  prefix of its log (`dur.1`, which agrees with the committed log, `IDur`), so `chain[1..c]` is in
  its log (`StateMachineSafety`, `SeeCommit`'s first arm);
- `curDur`: the announced write keeps the durable prefix (a store at `|log| + 1`, a delete above
  `dur.1`: raft's `pendPre`);
- `leadAnn`: a node reported leader announces no truncation, and appends at the end of its log
  (`LeaderCompleteness`: its log holds its leader log; helper sc's `LogInv.annLead` implies it);
- `ledHas`: a recorded leadership whose term is not over has its leader log (`FromLed`; `GC` drops
  only the leader logs of terms over). -/
structure SimC (S : State) (σ : PState) (V : SID → NodeV) : Prop where
  commitOk : ∀ j ∈ σ.srvs, ∀ k : Nat, S.cfg.server[k]? = some (nameOf j) →
    ∃ c : Nat, S.commitIndex[k]? = some (c : Int) ∧ c ≤ S.chain.length ∧ c ≤ (σ.srv j).dur.1
  curDur : ∀ j ∈ σ.srvs, agree (V j).cur.log (V j).dur.log (σ.srv j).dur.1
  leadAnn : ∀ j ∈ σ.srvs, (V j).role = leader → ∀ w, (V j).ann = some w →
    (∀ mn mx, w ≠ .del mn mx) ∧ (∀ f es, w = .store f es → f = (V j).dur.log.length + 1)
  ledHas : ∀ l ∈ S.leaders, S.over l.term = false → S.ledLog.has l.term = true

/-- **A commit recorded** (the token of a report that carried the commit `c` in term `T`: the
`rpc.send` of a request with `LeaderCommitIndex = c`, which `FromLed` checked recorded or recorded
itself): `chain` covers it and a commit summary of a term `≤ T` does. Stable (`chain` and `termLen`
only grow). -/
def RecOk (S : State) (T c : Nat) : Prop :=
  c ≤ S.chain.length ∧ ∃ p ∈ S.termLen, p.1 ≤ (T : Int) ∧ (c : Int) ≤ p.2

/-- **A leader commit, with what the binding's `LedCommit` reads** (R4's leader `cidxProv`: `i` led
`T`, its commitment counted a quorum whose acks are reported, `AckQuorum`, and recorded the commit,
past the election-time log): the leadership reported (`leaders`), raft's leader, the commit past
`len0 T` (so the entry at `c` is of term `T`), recorded by raft (`σ.commits`). -/
def LedOk (S : State) (σ : PState) (i : SID) (T c : Nat) : Prop :=
  ⟨nameOf i, (T : Int)⟩ ∈ S.leaders ∧ σ.leader T = some i ∧ σ.len0 T < c ∧
    (∃ k p, c ≤ k ∧ σ.commits T k p) ∧ AckQuorum S σ i T c

/-! ## `SimC` kept -/

/-- `over` reads only the terms. -/
theorem over_congr {S S' : State} (h : S'.currentTerm = S.currentTerm) (t : Int) : S'.over t = S.over t := by
  unfold State.over; rw [h]

/-- **`SimC` kept** by a step that keeps the commit indexes, `chain`, the leaders, the leader logs
and the terms, the views' stores, announced writes and roles (the bookkeeping of a reply, a
`pending` update). -/
theorem SimC.congr {S S' : State} {σ : PState} {V V' : SID → NodeV} (h : SimC S σ V)
    (hcfg : S'.cfg = S.cfg) (hci : S'.commitIndex = S.commitIndex) (hch : S'.chain = S.chain)
    (hl : S'.leaders = S.leaders) (hll : S'.ledLog = S.ledLog) (hct : S'.currentTerm = S.currentTerm)
    (hd : ∀ j, (V' j).dur = (V j).dur) (ha : ∀ j, (V' j).ann = (V j).ann)
    (hr : ∀ j, (V' j).role = (V j).role) : SimC S' σ V' where
  commitOk := by
    intro j hj k hk; rw [hcfg] at hk; rw [hci, hch]; exact h.commitOk j hj k hk
  curDur := by
    intro j hj
    have hc : (V' j).cur = (V j).cur := by unfold NodeV.cur; rw [hd j, ha j]
    rw [hc, hd j]; exact h.curDur j hj
  leadAnn := by
    intro j hj hrole w hw
    rw [hr j] at hrole; rw [ha j] at hw; rw [hd j]
    exact h.leadAnn j hj hrole w hw
  ledHas := by
    intro l hlm ho
    rw [hl] at hlm; rw [over_congr hct] at ho; rw [hll]
    exact h.ledHas l hlm ho

/-- `staleLed` holds only terms that are over. -/
theorem mem_staleLed {S : State} {t : Int} (h : intsHas S.staleLed t = true) : S.over t = true := by
  unfold intsHas at h
  obtain ⟨y, hy, hyt⟩ := List.any_eq_true.1 h
  unfold State.staleLed at hy
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.1 hy
  have hyt' : y = t := by simpa using hyt
  by_cases ho : S.over p.1 = true
  · simp only [ho, ↓reduceIte, Option.some.injEq] at hp
    rw [← hyt', ← hp]; exact ho
  · simp [ho] at hp

/-- **`SimC` kept by a `GC` step** (it drops only facts and the leader logs of terms over). -/
theorem SimC.gc {S S' : State} {σ : PState} {V : SID → NodeV} (h : SimC S σ V) (hgc : S.gc = .ok S') :
    SimC S' σ V := by
  have hfr := gc_frame S S' hgc
  obtain ⟨_, _, hct, _, _, _, hci, hch, _, _, hcfg⟩ := gc_keeps S S' hgc
  have hl' : S'.leaders = S.leaders := (gc_keeps S S' hgc).1
  refine ⟨?_, h.curDur, h.leadAnn, ?_⟩
  · intro j hj k hk; rw [hcfg] at hk; rw [hci, hch]; exact h.commitOk j hj k hk
  · intro l hlm ho
    rw [hl'] at hlm; rw [over_congr hct] at ho
    have hh := h.ledHas l hlm ho
    unfold State.gc at hgc
    cases hg : S.garbage with
    | error e => rw [hg] at hgc; cases hgc
    | ok g =>
      rw [hg] at hgc
      simp only [bind, Except.bind, pure, Except.pure] at hgc
      cases hgc
      unfold TermFn.has at hh ⊢
      obtain ⟨p, hp, hpt⟩ := List.any_eq_true.1 hh
      refine List.any_eq_true.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, hpt⟩
      have hpt' : p.1 = l.term := by simpa using hpt
      cases hs : intsHas S.staleLed p.1
      · rfl
      · have := mem_staleLed hs; rw [hpt', ho] at this; cases this

theorem SimC.gcStar {S S₁ : State} {σ : PState} {V : SID → NodeV} (h : SimC S σ V) (hs : GcStar S S₁) :
    SimC S₁ σ V := by
  revert h
  induction hs with
  | refl => exact id
  | step S S₁ S₂ hgc _ ih => intro h; exact ih (h.gc hgc)

/-- **`SimC` kept by the steps of the other laws** (helpers sa, sb, sc: none moves a commit index,
`chain`, a leadership not over or its leader log), given the new view's announced write keeps the
durable prefix and a node reported leader announces no truncation. -/
theorem SimC.keep {S S' : State} {σ : PState} {V V' : SID → NodeV} (h : SimC S σ V)
    (hcfg : S'.cfg = S.cfg) (hci : S'.commitIndex = S.commitIndex) (hch : S'.chain = S.chain)
    (hled : ∀ l ∈ S'.leaders, S'.over l.term = false → S'.ledLog.has l.term = true)
    (hcur : ∀ j ∈ σ.srvs, agree (V' j).cur.log (V' j).dur.log (σ.srv j).dur.1)
    (hlead : ∀ j ∈ σ.srvs, (V' j).role = leader → ∀ w, (V' j).ann = some w →
      (∀ mn mx, w ≠ .del mn mx) ∧ (∀ f es, w = .store f es → f = (V' j).dur.log.length + 1)) :
    SimC S' σ V' where
  commitOk := by
    intro j hj k hk; rw [hcfg] at hk; rw [hci, hch]; exact h.commitOk j hj k hk
  curDur := hcur
  leadAnn := hlead
  ledHas := hled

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

/-- **Leader completeness, for a recorded commit**: the leader log of a later term with a leader
agrees with `C` up to the commit, and its election-time log holds it. -/
theorem commits_later {σ : PState} (hP : PInv σ) {T k p T' : Nat} (h : σ.commits T k p) (hT : T < T')
    (hl : σ.leader T' ≠ none) :
    k ≤ σ.len0 T' ∧ k ≤ (σ.llog T').length ∧ (σ.llog T').take k = σ.C.take k := by
  obtain ⟨hcomm, hadm, hag⟩ := hP.2.2.2.2.2.2.2.2.1.1 T k p h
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

/-- **rpc.reply, an append's failure** (B 406-407, then `Replied`: the pending request cleared): the
response's term is at most the node's (R5's freshness: the stored term), and the commit reported is
not above the node's (`cm`, a commit not moved; a moved one is the binding's `LateCommit`, which a
failure reply never carries: the handler answers before it sets a commit). -/
abbrev sim_replyAppendFail.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (T prev pt : Nat) (ents : RLog) (lci rt cm k : Nat),
    Sim cfg S σ V → SimC S σ V → PInv σ → i ∈ σ.srvs → S.cfg.server[k]? = some (nameOf i) →
    rt ≤ (V i).cur.term → (cm : Int) ≤ S.commitIndex[k]! →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf rt false) cm)) S' ∧
      Sim cfg S' σ (upd V i { V i with flight := none }) ∧ SimC S' σ (upd V i { V i with flight := none })

/-- The pre-vote request's fact (B 41-43). -/
def pvFactOf (c : SID) (T li lt : Nat) : Fact := { voteFactOf c T li lt with type := go!"prevote" }

/-- **rpc.reply, a pre-vote** (B 358-368), the commit not moved: granted, the request is from another
node, of a term at least the node's, and up to date against its log (raft's `requestPreVote` check,
R5's freshness); the pre-grant fact is added iff the request is a fact. The reply's token: the
pre-grant's (`TokOk`), given the request's (its fact, or the candidate past its term: `Garbage`'s
condition). -/
abbrev sim_replyPrevote.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i c : SID) (T li lt rt cm k : Nat)
    (g : Bool),
    Sim cfg S σ V → SimC S σ V → PInv σ → i ∈ σ.srvs → c ∈ σ.srvs → S.cfg.server[k]? = some (nameOf i) →
    (cm : Int) ≤ S.commitIndex[k]! →
    (g = true → c ≠ i ∧ (V i).cur.term ≤ T ∧ upToDate li lt (V i).cur.log) →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧
      Sim cfg S' σ V ∧ SimC S' σ V ∧
      (g = true → (pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!) →
        TokOk S' (.fact (preGrantFactOf i c T)))

/-- The view with the flight cleared keeps the stores, announced writes and roles. -/
theorem updFlight_dur (V : SID → NodeV) (i : SID) (f : Option Fact) (j : SID) :
    (upd V i { V i with flight := f } j).dur = (V j).dur ∧ (upd V i { V i with flight := f } j).ann = (V j).ann ∧
      (upd V i { V i with flight := f } j).role = (V j).role := by
  by_cases hj : j = i
  · subst hj; rw [upd_eq]; exact ⟨rfl, rfl, rfl⟩
  · rw [upd_neq _ _ _ _ hj]; exact ⟨rfl, rfl, rfl⟩

theorem sim_replyAppendFail : sim_replyAppendFail.law := by
  intro cfg S σ V i src T prev pt ents lci rt cm k0 hS hC hP hi hk00 hrt hcm
  refine takes_of_step (fun S' => Sim cfg S' σ (upd V i { V i with flight := none }) ∧
    SimC S' σ (upd V i { V i with flight := none })) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, ⟨l, ms0, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  have hC1 := hC.gcStar hstar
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
  have hrd := readyHas hnode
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
      X.viol = S₁.viol → X.tn = S₁.tn → X.commitIndex = S₁.commitIndex →
      violated X = [] ∧ Sim cfg X σ (upd V i { V i with flight := none }) ∧
        SimC X σ (upd V i { V i with flight := none }) := by
    intro X hN hp hm hl hv hll hch hvi htn hci
    obtain ⟨hv', hsim⟩ := sim_pend hS1 hi hnode hN (f := none)
      (by rw [hp]; exact setAt_get_self S₁.pending k _ hlt)
      (fun k' h => by rw [hp]; exact setAt_get_ne _ _ _ _ h) hm hl hv hll hch hvi htn
    exact ⟨hv', hsim, hC1.congr hN.cfg hci hch hl hll hN.currentTerm (fun j => (updFlight_dur V i none j).1)
      (fun j => (updFlight_dur V i none j).2.1) (fun j => (updFlight_dur V i none j).2.2)⟩
  exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### The pre-vote reply -/

theorem isGarbage_prevote_true {S : State} {m : Fact} (ht : m.type = go!"prevote")
    (h : S.isGarbage m = .ok true) : S.currentTerm[posN S m.src]! ≥ m.term := by
  unfold State.isGarbage at h
  simp +decide only [ht, ↓reduceIte] at h
  obtain ⟨k, hk, h2⟩ := ebind_ok h
  rw [posN_of_idx hk]
  injection h2 with h2
  exact of_decide_eq_true h2

/-- A pre-vote request's token: its fact, or its candidate past its term (`Garbage`'s condition). -/
def PvTok (S : State) (c : SID) (T li lt : Nat) : Prop :=
  pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!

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

theorem sim_replyPrevote : sim_replyPrevote.law := by
  intro cfg S σ V i c T li lt rt cm k0 g hS hC hP hi hc hk00 hcm hg
  refine takes_of_step (fun S' => Sim cfg S' σ V ∧ SimC S' σ V ∧
    (g = true → (pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!) →
      TokOk S' (.fact (preGrantFactOf i c T)))) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, ⟨l, ms0, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  have hC1 := hC.gcStar hstar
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
  have hrd := readyHas hnode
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
      X.commitIndex = S₁.commitIndex →
      violated X = [] ∧ Sim cfg X σ V ∧ SimC X σ V ∧
        (g = true → (pvFactOf c T li lt ∈ S.msgs ∨ (T : Int) ≤ S.currentTerm[posN S (nameOf c)]!) →
          TokOk X (.fact (preGrantFactOf i c T))) := by
    intro X hN hm hl hv hll hch hvi htn' hci
    have hpost := post_msgs hS1 hN (by rw [hm]; exact hms) (by rw [hm]; exact hsub) hl hv hll hch hvi htn'
    exact ⟨hpost.1, hpost.2, hC1.congr hN.cfg hci hch hl hll hN.currentTerm (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl), fun h1 h2 => htok h1 h2 X hm hN.currentTerm hN.cfg⟩
  exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl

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
      (s.termLen.has rec_.t = true → (rec_.t, old) ∈ s.termLen) ∧ (s.termLen.has rec_.t = false → old = 0) := by
  have hold : ∃ old : Int, (if s.termLen.has rec_.t = true then s.termLen.get rec_.t else Except.ok 0 : EvalM Int) = .ok old ∧
      (s.termLen.has rec_.t = true → (rec_.t, old) ∈ s.termLen) ∧ (s.termLen.has rec_.t = false → old = 0) := by
    cases hh : s.termLen.has rec_.t with
    | false => exact ⟨0, rfl, (fun h => by cases h), fun _ => rfl⟩
    | true =>
      obtain ⟨v, hv, hm⟩ := termFn_get_of_has _ _ hh
      exact ⟨v, by rw [if_pos rfl, hv], (fun _ => hm), (fun h => by cases h)⟩
  obtain ⟨old, hold, hmem, hmem0⟩ := hold
  refine ⟨old, ?_, hmem, hmem0⟩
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
      (∀ l ∈ S.leaders, l.server = nameOf i → l.term ≥ T → S.over l.term = true) → False) :
    AckIn S σ i T c := by
  obtain ⟨Q, hnd, hQ, hlen⟩ := h
  refine ⟨Q, hnd, fun j hj => ?_, hlen⟩
  obtain ⟨hjs, hji, m, hcm, htok⟩ := hQ j hj
  refine ⟨hjs, hji, ?_⟩
  simp (config := { decide := true }) only [TokOk, ackFactOf, ↓reduceIte] at htok
  rcases htok with ⟨a, ha, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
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

end HraftSim
end EtcdGrove
end Perennial
