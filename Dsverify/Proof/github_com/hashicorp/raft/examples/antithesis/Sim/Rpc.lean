/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the RPCs' laws

The `sim_<kind>` laws of the RPC reports (`rpc.send`, `rpc.recv`, `rpc.reply`, `rpc.return`,
`rpc.fail`) whose step commits nothing (`CommitRec = {}`: no `Track` property is tested beyond the
node's own unchanged fields). Each is `Sim/Step.lean`'s `takes_of_step` with the event's step
computed. The design note is `notes/hraft-antithesis-h2-refinement.md` (§2's table); the premises
each law takes are what raft's hooks give at the report point (`/shared/tmp/i68h2/rt/PLUMBING.md`),
noted at each law.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Step

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-! ## A step that changes no node field -/

/-- `S'` has `S`'s per-node fields (what `SimNode` reads). -/
structure NodeEq (S S' : State) : Prop where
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
  lastApplied : S'.lastApplied = S.lastApplied
  pending : S'.pending = S.pending
  termLen : S'.termLen = S.termLen
  srvLen : S'.srvLen = S.srvLen
  /-- (helper se) the commit indexes and `confirmed` (`Sim.com`). -/
  commitIndex : S'.commitIndex = S.commitIndex
  confirmed : S'.confirmed = S.confirmed
  /-- (helper sg) the TimeoutNow flags (`Sim.own`). -/
  transfer : S'.transfer = S.transfer

theorem simNode_of_eq {S S' : State} (h : NodeEq S S') {k : Nat} {i : SID} {v : NodeV}
    (hn : SimNode S k i v) : SimNode S' k i v := by
  unfold SimNode at *
  rw [h.cfg, h.ready, h.currentTerm, h.voteTerm, h.voteFor, h.log, h.snap, h.base, h.junk, h.role,
    h.lastApplied, h.pending]
  exact hn

/-- `Sim` after a step that changes no node field and keeps the leaders, votes, leader logs,
`chain` and `viol`: its facts true of `σ`, its `tn` each with a TimeoutNow fact. -/
theorem sim_post {cfg : Config} {S S' : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hN : NodeEq S S') (hfacts : ∀ m ∈ S'.msgs, FactOk σ m) (hl : S'.leaders = S.leaders)
    (hv : S'.votes = S.votes) (hll : S'.ledLog = S.ledLog) (hch : S'.chain = S.chain)
    (hvi : S'.viol = S.viol)
    (htn : ∀ n ∈ S'.tn, ∃ m ∈ S'.msgs, m.type = go!"timeoutnow" ∧ m.dst = n)
    (hsub : ∀ m ∈ S.msgs, m ∈ S'.msgs) (hown : OwnOk S' σ V) : Sim cfg S' σ V where
  own := hown
  cfg := by rw [hN.cfg]; exact hS.cfg
  nodes := fun i hi => by
    obtain ⟨k, hk⟩ := hS.nodes i hi
    exact ⟨k, simNode_of_eq hN hk⟩
  log := hS.log
  term := hS.term
  facts := hfacts
  leaders := by rw [hl]; exact hS.leaders
  votes := by rw [hv]; exact hS.votes
  ledLog := by rw [hll]; exact hS.ledLog
  chain := by rw [hch]; exact hS.chain
  termLen := by rw [hN.termLen, hch]; exact hS.termLen
  viol := by rw [hvi]; exact hS.viol
  leaderOk := by rw [hl]; exact hS.leaderOk
  srvLen := by rw [hN.srvLen, hN.cfg, hch]; exact hS.srvLen
  voteRec := by rw [hv]; exact hS.voteRec
  tn := htn
  logs := hS.logs.ledLog_sub (by rw [hll]; exact List.Sublist.refl _)
  com := hS.com.congr hN.cfg hN.commitIndex (by rw [hN.confirmed]) hch hl hll hN.currentTerm (fun _ => rfl)
    (fun _ => rfl) hsub (fun _ => rfl) hN.termLen

/-- As `sim_post`, with the views moved only in their TimeoutNow state and `transfer` free (the TimeoutNow
reports: `rpc.recv` of a TimeoutNow, its reply). (Helper sg.) -/
theorem sim_postV {cfg : Config} {S S' : State} {σ : PState} {V V' : SID → NodeV} (hS : Sim cfg S σ V)
    (hN : NodeEq S { S' with transfer := S.transfer }) (hfacts : ∀ m ∈ S'.msgs, FactOk σ m)
    (hl : S'.leaders = S.leaders) (hv : S'.votes = S.votes) (hll : S'.ledLog = S.ledLog)
    (hch : S'.chain = S.chain) (hvi : S'.viol = S.viol)
    (htn : ∀ n ∈ S'.tn, ∃ m ∈ S'.msgs, m.type = go!"timeoutnow" ∧ m.dst = n)
    (hsub : ∀ m ∈ S.msgs, m ∈ S'.msgs)
    (hV : ∀ j, (V' j).dur = (V j).dur ∧ (V' j).ann = (V j).ann ∧ (V' j).role = (V j).role ∧
      (V' j).applied = (V j).applied ∧ (V' j).flight = (V j).flight)
    (hown : OwnOk S' σ V') : Sim cfg S' σ V' := by
  have hcfg : S'.cfg = S.cfg := hN.cfg
  have hcur : ∀ j, (V' j).cur = (V j).cur := fun j => NodeV.cur_congr (hV j).2.1 (hV j).1
  have hci : S'.commitIndex = S.commitIndex := hN.commitIndex
  have hcf : S'.confirmed = S.confirmed := hN.confirmed
  have hct : S'.currentTerm = S.currentTerm := hN.currentTerm
  have htl : S'.termLen = S.termLen := hN.termLen
  have hsl : S'.srvLen = S.srvLen := hN.srvLen
  exact {
    cfg := by rw [hcfg]; exact hS.cfg
    nodes := fun j hj => by
      obtain ⟨k, hk⟩ := hS.nodes j hj
      have h1 : SimNode { S' with transfer := S.transfer } k j (V j) := simNode_of_eq hN hk
      exact ⟨k, SimNode.congrV h1 (hV j).1 (hV j).2.1 (hV j).2.2.1 (hV j).2.2.2.1 (hV j).2.2.2.2⟩
    log := fun j hj => by rw [(hV j).1]; exact hS.log j hj
    term := fun j hj => by rw [(hV j).1]; exact hS.term j hj
    facts := hfacts
    leaders := by rw [hl]; exact hS.leaders
    votes := by
      rw [hv]
      intro vr hvr
      obtain ⟨j, c, T, h1, h2⟩ := hS.votes vr hvr
      exact ⟨j, c, T, h1, by rw [(hV j).2.1, (hV j).1]; exact h2⟩
    ledLog := by
      rw [hll]
      intro p hp
      obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp
      refine ⟨ℓ, T, h1, h2, ?_⟩
      rcases h3 with h3 | ⟨f, es, ha, hla, ht, he⟩
      · exact Or.inl h3
      · exact Or.inr ⟨f, es, by rw [(hV ℓ).2.1]; exact ha, hla.congr (hV ℓ).2.1 (hV ℓ).1,
          by rw [(hV ℓ).1]; exact ht, he⟩
    chain := by rw [hch]; exact hS.chain
    termLen := by rw [htl, hch]; exact hS.termLen
    viol := by rw [hvi]; exact hS.viol
    leaderOk := fun j hj hr => by
      rw [(hV j).2.2.1] at hr; rw [hcur j, (hV j).1, hl]; exact hS.leaderOk j hj hr
    srvLen := by rw [hsl, hcfg, hch]; exact hS.srvLen
    voteRec := fun j hj => by rw [hcur j, hv]; exact hS.voteRec j hj
    tn := htn
    logs := hS.logs.keep (fun j => (hV j).1) (fun j => (hV j).2.1)
      (fun j hr => Or.inl (by rw [← (hV j).2.2.1]; exact hr)) (fun p hp => Or.inl (hll ▸ hp))
      (hll ▸ hS.logs.ledSorted)
    com := hS.com.congr hcfg hci (by rw [hcf]) hch hl hll hct (fun j => (hV j).1) (fun j => (hV j).2.1) hsub
      (fun j => (hV j).2.2.2.2) htl
    own := hown }

theorem getElem!_of {α : Type} [Inhabited α] {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l[k]! = x := by
  simp [h]

/-- `Sim` and no violation after a step that changes only bookkeeping (`i`, `done`, `confirmed`,
`commitIndex`, `transfer`, ...). -/
theorem post_same {cfg : Config} {S X : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hN : NodeEq S X) (hm : X.msgs = S.msgs) (hl : X.leaders = S.leaders) (hv : X.votes = S.votes)
    (hll : X.ledLog = S.ledLog) (hch : X.chain = S.chain) (hvi : X.viol = S.viol) (htn : X.tn = S.tn) :
    violated X = [] ∧ Sim cfg X σ V := by
  have h : Sim cfg X σ V := sim_post hS hN (by rw [hm]; exact hS.facts) hl hv hll hch hvi
    (by rw [htn, hm]; exact hS.tn) (by rw [hm]; exact fun _ h => h)
    (hS.own.keep hN.cfg hN.transfer htn (fun _ => ⟨rfl, rfl⟩))
  exact ⟨violated_nil h, h⟩

/-- As `post_same`, with `tn` changed. -/
theorem post_tn {cfg : Config} {S X : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hN : NodeEq S X) (hm : X.msgs = S.msgs) (hl : X.leaders = S.leaders) (hv : X.votes = S.votes)
    (hll : X.ledLog = S.ledLog) (hch : X.chain = S.chain) (hvi : X.viol = S.viol)
    (htn : ∀ n ∈ X.tn, ∃ m ∈ X.msgs, m.type = go!"timeoutnow" ∧ m.dst = n) (hown : OwnOk X σ V) :
    violated X = [] ∧ Sim cfg X σ V := by
  have h : Sim cfg X σ V := sim_post hS hN (by rw [hm]; exact hS.facts) hl hv hll hch hvi htn
    (by rw [hm]; exact fun _ h => h) hown
  exact ⟨violated_nil h, h⟩

/-- As `post_same`, the step adding true facts. -/
theorem post_msgs {cfg : Config} {S X : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hN : NodeEq S X) (hm : ∀ m ∈ X.msgs, FactOk σ m) (hsub : S.msgs ⊆ X.msgs)
    (hl : X.leaders = S.leaders) (hv : X.votes = S.votes)
    (hll : X.ledLog = S.ledLog) (hch : X.chain = S.chain) (hvi : X.viol = S.viol) (htn : X.tn = S.tn) :
    violated X = [] ∧ Sim cfg X σ V := by
  have h : Sim cfg X σ V := sim_post hS hN hm hl hv hll hch hvi (by
    rw [htn]
    intro n hn
    obtain ⟨m, hm, h1, h2⟩ := hS.tn n hn
    exact ⟨m, hsub hm, h1, h2⟩) (fun _ h => hsub h) (hS.own.keep hN.cfg hN.transfer htn (fun _ => ⟨rfl, rfl⟩))
  exact ⟨violated_nil h, h⟩

/-- The node's snapshot and base, from `Sim`. -/
theorem node_snap {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) :
    ∃ k, S.cfg.server[k]? = some (nameOf i) ∧ S.idx (nameOf i) = .ok k ∧ S.snap[k]! = [] ∧
      S.base[k]! = 0 ∧ SimNode S k i (V i) := by
  obtain ⟨k, hk⟩ := hS.nodes i hi
  refine ⟨k, hk.1, idx_node hS hk.1, ?_, ?_, hk⟩
  · exact getElem!_of hk.2.2.2.2.2.2.1
  · exact getElem!_of hk.2.2.2.2.2.2.2.1

/-! ## rpc.return, rpc.fail: no field read but the event's -/

/-- The parts of the step of an `rpc.return` or `rpc.fail` (`replied`, `CommitRec`, `tn`, `junk`,
the notes): nothing. -/
theorem quiet_parts {S ns : State} {ev : Event} {e n : Str} {k : Nat} (he : ev.e_ = .ok e)
    (he' : e = go!"rpc.return" ∨ e = go!"rpc.fail") :
    S.replied ns ev = .ok ns ∧ S.commitRecOf n ev = .ok {} ∧ S.stepTn n e ev = .ok S.tn ∧
      S.stepJunk n e k ev = .ok S.junk ∧ S.notes n ev = .ok [] := by
  rcases he' with rfl | rfl <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp +decide only [State.replied, State.repliedDone, State.repliedPending, State.commitRecOf,
    State.stepTn, State.stepJunk, State.replaces, State.notes, State.electing, he,
    HraftCheck.andM, bind, Except.bind, pure, Except.pure, ↓reduceIte]

/-- The parts of the step of an `rpc.send` of a vote or a pre-vote: nothing (notes aside). -/
theorem send_parts {S ns : State} {ev : Event} {e n kd : Str} {k : Nat} (he : ev.e_ = .ok e)
    (he' : e = go!"rpc.send") (hkd : ev.kind_ = .ok kd)
    (hkd' : kd = go!"vote" ∨ kd = go!"prevote" ∨ kd = go!"timeoutnow") (hk : S.idx n = .ok k) :
    S.replied ns ev = .ok ns ∧ S.commitRecOf n ev = .ok {} ∧ S.stepTn n e ev = .ok S.tn ∧
      S.stepJunk n e k ev = .ok S.junk ∧ ∃ notes, S.notes n ev = .ok notes := by
  subst he'
  rcases hkd' with rfl | rfl | rfl <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp +decide only [State.replied, State.repliedDone, State.repliedPending, State.commitRecOf,
    State.stepTn, State.stepJunk, State.replaces, State.notes, State.electing, he, hkd, hk,
    HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte] <;>
  first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)

/-- **A step that changes no node field** (an `rpc.return`, an `rpc.fail`, an `rpc.send` of a vote
or a pre-vote), its binding at most adding true facts: the successor is related by `Sim`. -/
theorem quiet_step {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} {ev : Event} {e n : Str}
    {k : Nat} {ms : List Fact} (hS : Sim cfg S σ V) (he : ev.e_ = .ok e)
    (hne : e ≠ go!"fsm.apply" ∧ e ≠ go!"boot" ∧ e ≠ go!"End")
    (hparts : S.replied { S with msgs := ms } ev = .ok { S with msgs := ms } ∧ S.commitRecOf n ev = .ok {} ∧
      S.stepTn n e ev = .ok S.tn ∧ S.stepJunk n e k ev = .ok S.junk ∧ ∃ notes, S.notes n ev = .ok notes)
    (hb : S.bind ev = .ok (some { S with msgs := ms })) (hms : ∀ m ∈ ms, FactOk σ m)
    (hsub : S.msgs ⊆ ms) (hn : ev.node_ = .ok n) (hk : S.idx n = .ok k)
    (hsnap : S.snap[k]! = []) (hbase : S.base[k]! = 0) :
    ∃ S' notes, S.step ev = .ok (some (S', notes)) ∧ violated S' = [] ∧ Sim cfg S' σ V := by
  obtain ⟨hr, hrec, htn, hj, notes, hno⟩ := hparts
  have ht := track_quiet (ns := { S with msgs := ms }) hrec hk he hne.1 hne.2.1 rfl rfl rfl hsnap hsnap
    hbase rfl
  have hst := step_eq he hne.2.2 hb hn hr ht htn hk hj hno
  refine ⟨_, _, hst, ?_⟩
  exact post_msgs hS ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hms hsub rfl rfl rfl rfl
    rfl rfl

theorem quiet_ne_ret : go!"rpc.return" ≠ go!"fsm.apply" ∧ go!"rpc.return" ≠ go!"boot" ∧
    go!"rpc.return" ≠ go!"End" := by decide
theorem quiet_ne_send : go!"rpc.send" ≠ go!"fsm.apply" ∧ go!"rpc.send" ≠ go!"boot" ∧
    go!"rpc.send" ≠ go!"End" := by decide
theorem quiet_ne_fail : go!"rpc.fail" ≠ go!"fsm.apply" ∧ go!"rpc.fail" ≠ go!"boot" ∧
    go!"rpc.fail" ≠ go!"End" := by decide

/-- `{ S with msgs := S.msgs }` is `S`. -/
theorem with_msgs_self (S : State) : { S with msgs := S.msgs } = S := rfl

/-- The `GC` states reachable from `S`, with `Sim` and the tokens. -/
theorem gc_reach {cfg : Config} {S S₁ : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) (h : GcStar S S₁) :
    Sim cfg S₁ σ V ∧ (∀ t, TokOk S t → TokOk S₁ t) ∧
    (∃ l ms d, S₁ = { S with ledLog := l, msgs := ms, done := d }) ∧
    (∀ m k, m ∈ S.msgs → m.type = go!"append" → S.idx m.dst = .ok k → S.pending[k]! = some m →
      m ∈ S₁.msgs) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := gcStar_props h (named_of_sim hS hP)
  exact ⟨h1 cfg σ V hS, h2 cfg σ V hS hP, h3, h5⟩

/-- The reporting node is ready (its boot report taken, the law's premise), after `GC`. -/
theorem readyHas {cfg : Config} {S S₁ : State} {σ : PState} {V : SID → NodeV} {i : SID}
    (hS : Sim cfg S σ V) (hP : PInv σ) (hstar : GcStar S S₁) (h : nameOf i ∈ S.ready) :
    S₁.ready.has (nameOf i) = true := by
  obtain ⟨-, -, ⟨l, ms, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  rw [hfr]; unfold SSet.has; simpa using h

/-! ### The laws -/

/-- **`sim_returnVote.law` holds.** -/
theorem sim_returnVote : sim_returnVote.law := by
  intro cfg S σ V i j T li lt rt hS hP hi _hj htok
  refine takes_of_step (fun S' => Sim cfg S' σ V) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, -, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, -, hk, hsnap, hbase, -⟩ := node_snap hS1 hi
  have htk := htok1 _ htok
  have he : (atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true))).e_ =
      .ok go!"rpc.return" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true))).node_ =
      .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true))).kind_ =
      .ok go!"vote" := Event.kind_of _ rfl (by bits)
  have hpe : (atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true))).peer_ =
      .ok (nameOf j) := Event.peer_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true))).req_ =
      .ok (rvReqOf T li lt) := Event.req_of _ rfl (by bits)
  have hrs : (atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true))).resp_ =
      .ok (rvRespOf rt true) := Event.resp_of _ rfl (by bits)
  have hrt : (rvReqOf T li lt).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hg : (rvRespOf rt true).granted_ = .ok true := Resp.granted_of _ rfl (by bits)
  have hguard : (factsHas S₁.msgs (grantFactOf j i T) ||
      decide (S₁.currentTerm[k]! > (T : Int))) = true := by
    unfold TokOk at htk
    simp +decide only [grantFactOf, ↓reduceIte] at htk
    rw [posN_of_idx hk] at htk
    rcases htk with h | h
    · have h' : grantFactOf j i T ∈ S₁.msgs := h
      rw [(factsHas_iff _ _).mpr h']
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr h
  have hparts := quiet_parts (S := S₁) (ns := S₁) (n := nameOf i) (k := k) he (Or.inl rfl)
  refine quiet_step (ms := S₁.msgs) hS1 he quiet_ne_ret ⟨hparts.1, hparts.2.1, hparts.2.2.1,
    hparts.2.2.2.1, _, hparts.2.2.2.2⟩ ?_ hS1.facts (fun _ h => h) hn hk hsnap hbase
  show _ = Except.ok (some S₁)
  unfold State.bind State.return_
  simp +decide only [he, hkd, hrs, hg, hpe, hn, hrq, hrt, hk, bind, Except.bind, pure, Except.pure,
    ↓reduceIte]
  unfold grantFactOf at hguard
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem andM_ok (a b : Bool) : HraftCheck.andM (.ok a) (.ok b) = .ok (a && b) := by
  cases a <;> rfl

theorem foldlM_if {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (b : Bool),
      xs.foldlM (fun (a : Bool) m => if p m = true then Except.ok true else Except.ok a) b =
        (.ok (b || xs.any p) : EvalM Bool) := by
  intro xs
  induction xs with
  | nil => intro b; simp; rfl
  | cons x xs ih =>
    intro b
    rw [List.foldlM_cons]
    cases hx : p x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or]
      exact ih b
    · simp only [hx, ↓reduceIte, List.any_cons, Bool.true_or, Bool.or_true]
      show List.foldlM _ true xs = _
      rw [ih]

theorem over_lt {S : State} {t : Int} (h : S.over t = true) {k : Nat} {x : Int}
    (hk : S.currentTerm[k]? = some x) : S.currentTerm[k]! > t := by
  unfold State.over at h
  rw [getElem!_of hk]
  exact of_decide_eq_true (List.all_eq_true.mp h x (List.mem_of_getElem? hk))

/-- **`sim_returnAppend.law` holds.** -/
theorem sim_returnAppend : sim_returnAppend.law := by
  intro cfg S σ V i j kind T prev pt ents lci rt hS hP hi _hj hkind htok hled
  refine takes_of_step (fun S' => Sim cfg S' σ V) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, ⟨l, ms, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, -, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have htk := htok1 _ htok
  have hled1 : ⟨nameOf i, (T : Int)⟩ ∈ S₁.leaders := by rw [hfr]; exact hled
  have he : (atNode (nameOf i) (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true))).e_ =
      .ok go!"rpc.return" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true))).node_ =
      .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true))).kind_ =
      .ok kind := Event.kind_of _ rfl (by bits)
  have hpe : (atNode (nameOf i) (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true))).peer_ =
      .ok (nameOf j) := Event.peer_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true))).req_ =
      .ok (aeReqOf T prev pt ents lci) := Event.req_of _ rfl (by bits)
  have hrs : (atNode (nameOf i) (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true))).resp_ =
      .ok (aeRespOf rt true) := Event.resp_of _ rfl (by bits)
  have hrt : (aeReqOf T prev pt ents lci).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrp : (aeReqOf T prev pt ents lci).prevLogIndex_ = .ok (prev : Int) := Req.prevLogIndex_of _ rfl (by bits)
  have hre : (aeReqOf T prev pt ents lci).entries_ = .ok (logOf ents) := Req.entries_of _ rfl (by bits)
  have hsu : (aeRespOf rt true).success_ = .ok true := Resp.success_of _ rfl (by bits)
  have hlen : (logOf ents).length = ents.length := List.length_map ..
  -- the guard: an ack of the request's term covering it, or the node past the term with its commit
  have hguard : (S₁.msgs.any (fun m => m.type == go!"ack" && (m.src == nameOf j && (m.dst == nameOf i &&
        (m.term == (T : Int) && decide (m.index ≥ (prev : Int) + ((logOf ents).length : Int)))))) ||
      (decide (S₁.currentTerm[k]! > (T : Int)) &&
        decide (S₁.commitIndex[k]! ≥ (prev : Int) + ((logOf ents).length : Int)))) = true := by
    unfold TokOk at htk
    simp +decide only [ackFactOf, ↓reduceIte] at htk
    rw [posN_of_idx hk] at htk
    rw [hlen]
    rcases htk with ⟨-, ⟨a, ha, h1, h2, h3, h4, h5⟩ | ⟨hct, hc, -, -⟩⟩
    · have : S₁.msgs.any (fun m => m.type == go!"ack" && (m.src == nameOf j && (m.dst == nameOf i &&
          (m.term == (T : Int) && decide (m.index ≥ (prev : Int) + (ents.length : Int)))))) = true := by
        rw [List.any_eq_true]
        refine ⟨a, ha, ?_⟩
        simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
        push_cast at h5 ⊢
        omega
      rw [this]
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right
      push_cast at hc ⊢
      exact ⟨hct, hc⟩
  have hparts := quiet_parts (S := S₁) (ns := S₁) (n := nameOf i) (k := k) he (Or.inl rfl)
  refine quiet_step (ms := S₁.msgs) hS1 he quiet_ne_ret ⟨hparts.1, hparts.2.1, hparts.2.2.1,
    hparts.2.2.2.1, _, hparts.2.2.2.2⟩ ?_ hS1.facts (fun _ h => h) hn hk hsnap hbase
  show _ = Except.ok (some S₁)
  have hk2 : (kind == go!"vote") = false ∧ ((kind == go!"append") || (kind == go!"heartbeat")) = true := by
    rcases hkind with rfl | rfl <;> decide
  unfold State.bind State.return_
  simp +decide only [he, hkd, hrs, hsu, hpe, hn, hrq, hrt, hrp, hre, hk, hk2, bind, Except.bind, pure,
    Except.pure, ↓reduceIte, andM_ok]
  rw [foldlM_if]
  simp only [Bool.false_or, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **`sim_returnFree.law` holds.** -/
theorem sim_returnFree : sim_returnFree.law := by
  intro cfg S σ V i kind peer req resp hS hP hi hkind
  refine takes_of_step (fun S' => Sim cfg S' σ V) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, -, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, -, hk, hsnap, hbase, -⟩ := node_snap hS1 hi
  have he : (atNode (nameOf i) (evReturn kind peer req resp)).e_ = .ok go!"rpc.return" :=
    Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReturn kind peer req resp)).node_ = .ok (nameOf i) :=
    Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReturn kind peer req resp)).kind_ = .ok kind :=
    Event.kind_of _ rfl (by bits)
  have hrs : (atNode (nameOf i) (evReturn kind peer req resp)).resp_ = .ok resp :=
    Event.resp_of _ rfl (by bits)
  have hparts := quiet_parts (S := S₁) (ns := S₁) (n := nameOf i) (k := k) he (Or.inl rfl)
  refine quiet_step (ms := S₁.msgs) hS1 he quiet_ne_ret ⟨hparts.1, hparts.2.1, hparts.2.2.1,
    hparts.2.2.2.1, _, hparts.2.2.2.2⟩ ?_ hS1.facts (fun _ h => h) hn hk hsnap hbase
  show _ = Except.ok (some S₁)
  unfold State.bind State.return_
  rcases hkind with rfl | rfl | ⟨rfl, rt, rfl⟩ | ⟨hk', rt, rfl⟩
  · simp +decide only [he, hkd, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  · simp +decide only [he, hkd, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  · have hg : (rvRespOf rt false).granted_ = .ok false := Resp.granted_of _ rfl (by bits)
    simp +decide only [he, hkd, hrs, hg, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  · have hs : (aeRespOf rt false).success_ = .ok false := Resp.success_of _ rfl (by bits)
    have hk2 : (kind == go!"vote") = false ∧ ((kind == go!"append") || (kind == go!"heartbeat")) = true := by
      rcases hk' with rfl | rfl <;> decide
    simp +decide only [he, hkd, hrs, hs, hk2, bind, Except.bind, pure, Except.pure, ↓reduceIte]

/-- **`sim_sendVote.law` holds.** -/
theorem sim_sendVote : sim_sendVote.law := by
  intro cfg S σ V i j T li lt hS hP hi hrdy htok
  refine takes_of_step (fun S' => Sim cfg S' σ V) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, -, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, -, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have htk := htok1 _ htok
  have he : (atNode (nameOf i) (evSend go!"vote" (nameOf j) (rvReqOf T li lt))).e_ = .ok go!"rpc.send" :=
    Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evSend go!"vote" (nameOf j) (rvReqOf T li lt))).node_ = .ok (nameOf i) :=
    Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evSend go!"vote" (nameOf j) (rvReqOf T li lt))).kind_ = .ok go!"vote" :=
    Event.kind_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evSend go!"vote" (nameOf j) (rvReqOf T li lt))).req_ =
      .ok (rvReqOf T li lt) := Event.req_of _ rfl (by bits)
  have hrt : (rvReqOf T li lt).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hri : (rvReqOf T li lt).lastLogIndex_ = .ok (li : Int) := Req.lastLogIndex_of _ rfl (by bits)
  have hrl : (rvReqOf T li lt).lastLogTerm_ = .ok (lt : Int) := Req.lastLogTerm_of _ rfl (by bits)
  have hrd : S₁.ready.has (nameOf i) = true := readyHas hS hP hstar hrdy
  have hguard : (factsHas S₁.msgs (voteFactOf i T li lt) || S₁.over (T : Int)) = true := by
    unfold TokOk at htk
    simp +decide only [voteFactOf, ↓reduceIte] at htk
    rcases htk with h | h
    · have h' : voteFactOf i T li lt ∈ S₁.msgs := h
      rw [(factsHas_iff _ _).mpr h']
    · simp only [Bool.or_eq_true]; exact Or.inr h
  have hparts := send_parts (S := S₁) (ns := S₁) (n := nameOf i) (k := k) he rfl hkd (Or.inl rfl) hk
  refine quiet_step (ms := S₁.msgs) hS1 he quiet_ne_send ⟨hparts.1, hparts.2.1, hparts.2.2.1,
    hparts.2.2.2.1, hparts.2.2.2.2⟩ ?_ hS1.facts (fun _ h => h) hn hk hsnap hbase
  show _ = Except.ok (some S₁)
  unfold State.bind State.send voteFact
  unfold voteFactOf at hguard
  simp +decide only [he, hkd, hn, hrq, hrt, hri, hrl, hk, hrd, hguard, bind, Except.bind, pure,
    Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]

theorem testBit_of_and_ne {x j : Nat} (h : x &&& (1 <<< j) ≠ 0) : x.testBit j = true := by
  cases hx : x.testBit j
  · exfalso
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_shl, Nat.zero_testBit]
    by_cases hij : j = i
    · subst hij; rw [hx]
    · simp [hij]
  · rfl

/-- **`sim_noStep.law` holds.** -/
theorem sim_noStep : sim_noStep.law := by
  intro cfg S σ V i ev hS hP hi hcase hE hbad hK
  have hE' : (atNode (nameOf i) ev).has.testBit 0 = true := by
    simp only [atNode, Nat.testBit_or, testBit_fNode]
    rw [testBit_of_and_ne (j := 0) hE]
  have hK' : (atNode (nameOf i) ev).has.testBit 17 = true := by
    simp only [atNode, Nat.testBit_or, testBit_fNode]
    rw [testBit_of_and_ne (j := 17) hK]
  have hN' : (atNode (nameOf i) ev).has.testBit 1 = true := by
    simp only [atNode, Nat.testBit_or, testBit_fNode]; simp
  have he := Event.e_of (atNode (nameOf i) ev) hbad hE'
  have hkd := Event.kind_of (atNode (nameOf i) ev) hbad hK'
  have hn : (atNode (nameOf i) ev).node_ = .ok (nameOf i) := Event.node_of _ hbad hN'
  refine takes_of_step (fun S' => Sim cfg S' σ (if ev.e = go!"rpc.recv" then upd V i { V i with tnIn := true } else V))
    hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, -, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, hk0, hk, hsnap, hbase, -⟩ := node_snap hS1 hi
  rcases hcase with hf | ⟨hr, hkind, htok⟩
  · rw [if_neg (by rw [hf]; decide)]
    have he2 : (atNode (nameOf i) ev).e_ = .ok go!"rpc.fail" := by rw [he]; exact congrArg _ hf
    have hparts := quiet_parts (S := S₁) (ns := S₁) (n := nameOf i) (k := k) he2 (Or.inr rfl)
    refine quiet_step (ms := S₁.msgs) hS1 he2 quiet_ne_fail ⟨hparts.1, hparts.2.1, hparts.2.2.1,
      hparts.2.2.2.1, _, hparts.2.2.2.2⟩ ?_ hS1.facts (fun _ h => h) hn hk hsnap hbase
    show _ = Except.ok (some S₁)
    unfold State.bind
    simp +decide only [he2, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  · have he2 : (atNode (nameOf i) ev).e_ = .ok go!"rpc.recv" := by rw [he]; exact congrArg _ hr
    have hkd2 : (atNode (nameOf i) ev).kind_ = .ok go!"timeoutnow" := by
      rw [hkd]; exact congrArg _ hkind
    have htk := htok1 _ htok
    unfold TokOk at htk
    simp +decide only [↓reduceIte] at htk
    have hb : S₁.bind (atNode (nameOf i) ev) = .ok (some S₁) := by
      unfold State.bind
      simp +decide only [he2, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    have hrp : S₁.replied S₁ (atNode (nameOf i) ev) = .ok S₁ := by
      simp +decide only [State.replied, State.repliedDone, State.repliedPending, he2, hkd2,
        HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    have hrec : S₁.commitRecOf (nameOf i) (atNode (nameOf i) ev) = .ok {} := by
      simp +decide only [State.commitRecOf, he2, hkd2, HraftCheck.andM, HraftCheck.orM, bind,
        Except.bind, pure, Except.pure, ↓reduceIte]
    have htn : S₁.stepTn (nameOf i) go!"rpc.recv" (atNode (nameOf i) ev) =
        .ok (setAdd S₁.tn (nameOf i)) := by
      simp +decide only [State.stepTn, he2, hkd2, HraftCheck.andM, bind, Except.bind, pure,
        Except.pure, ↓reduceIte]
    have hj : S₁.stepJunk (nameOf i) go!"rpc.recv" k (atNode (nameOf i) ev) = .ok S₁.junk := by
      simp +decide only [State.stepJunk, State.replaces, he2, hkd2, HraftCheck.andM, bind, Except.bind,
        pure, Except.pure, ↓reduceIte]
    have hno : ∃ notes, S₁.notes (nameOf i) (atNode (nameOf i) ev) = .ok notes := by
      simp +decide only [State.notes, State.electing, he2, hkd2, HraftCheck.andM, bind, Except.bind,
        pure, Except.pure, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨notes, hno⟩ := hno
    have ht := track_quiet (ns := S₁) hrec hk he2 (by decide) (by decide) rfl rfl rfl hsnap hsnap
      hbase rfl
    have hst := step_eq he2 (by decide) hb hn hrp ht htn hk hj hno
    refine ⟨_, _, hst, ?_⟩
    rw [if_pos hr]
    refine (fun h => ⟨violated_nil h, h⟩) ?_
    refine sim_postV hS1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hS1.facts rfl rfl rfl rfl rfl ?_ (fun _ h => h)
      (fun j => by
        unfold upd
        split
        · rename_i h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
    · intro n hn
      change n ∈ setAdd S₁.tn (nameOf i) at hn
      rcases (mem_setAdd _ _ _).mp hn with rfl | hn
      · exact ⟨_, htk, rfl, rfl⟩
      · exact hS1.tn n hn
    · exact OwnOk.set hS1.own (server_nodup hS1) rfl hk0 (fun _ _ => rfl)
        (fun n hn => mem_setAdd_ne _ _ _ hn) (hS1.own i hi k hk0).1
        (by show nameOf i ∈ setAdd S₁.tn (nameOf i) ↔ _; simp [mem_setAdd])

theorem upd_eq {α : Type} (f : SID → α) (i : SID) (a : α) : upd f i a i = a := by
  unfold upd; simp

theorem upd_neq {α : Type} (f : SID → α) (i j : SID) (a : α) (h : j ≠ i) : upd f i a j = f j := by
  unfold upd; simp [h]


theorem name_k {S : State} {k : Nat} {i : SID} {v : NodeV} (hnode : SimNode S k i v) :
    S.name k = nameOf i := by
  unfold State.name; exact getElem!_of hnode.1

/-- **`sim_sendPrevote.law` holds.** -/
theorem sim_sendPrevote : sim_sendPrevote.law := by
  intro cfg S σ V i j T li lt hS hP hi hrdy hpv
  refine takes_of_step (fun S' => Sim cfg S' σ V) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, -, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, -, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have he : (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))).e_ = .ok go!"rpc.send" :=
    Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))).node_ = .ok (nameOf i) :=
    Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))).kind_ =
      .ok go!"prevote" := Event.kind_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))).req_ =
      .ok (rvReqOf T li lt) := Event.req_of _ rfl (by bits)
  have hrt : (rvReqOf T li lt).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hri : (rvReqOf T li lt).lastLogIndex_ = .ok (li : Int) := Req.lastLogIndex_of _ rfl (by bits)
  have hrl : (rvReqOf T li lt).lastLogTerm_ = .ok (lt : Int) := Req.lastLogTerm_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hrdy
  have hcfg : S₁.cfg.preVote = true := by rw [hS1.cfg.1]; exact hpv
  have hm : FactOk σ { voteFactOf i T li lt with type := go!"prevote" } :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, T, li, lt, rfl, hi⟩)))))
  have hbind : ∃ ms, S₁.bind (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))) =
      .ok (some { S₁ with msgs := ms }) ∧ (∀ m ∈ ms, FactOk σ m) ∧ S₁.msgs ⊆ ms := by
    unfold State.bind State.send preVoteFact
    simp +decide only [he, hkd, hn, hrq, hrt, hri, hrl, hk, hrd, hcfg, bind, Except.bind, pure,
      Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨-, hrole⟩, heq⟩ := hc
      rw [Fact.equal_iff] at heq
      unfold State.sendPreVote
      simp only [hcfg, bne, hrole, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_⟩
      · intro m hm'
        rcases (mem_factsAdd _ _ _).mp hm' with h | h
        · exact hS1.facts m h
        · rw [h, ← heq]; exact hm
      · intro m hm'; exact (mem_factsAdd _ _ _).mpr (Or.inl hm')
    · exact ⟨S₁.msgs, rfl, hS1.facts, fun _ h => h⟩
  obtain ⟨ms, hb, hms, hsub⟩ := hbind
  have hparts := send_parts (S := S₁) (ns := { S₁ with msgs := ms }) (n := nameOf i) (k := k) he rfl hkd
    (Or.inr (Or.inl rfl)) hk
  exact quiet_step hS1 he quiet_ne_send hparts hb hms hsub hn hk hsnap hbase

/-- **`sim_sendTimeoutNow.law` holds.** -/
theorem sim_sendTimeoutNow : sim_sendTimeoutNow.law := by
  intro cfg S σ V i j T hS hP hi hrdy hj hji hled
  refine takes_of_step (fun S' => Sim cfg S' σ V ∧ TokOk S' (.fact (timeoutNowFact (nameOf i) (nameOf j))))
    hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, ⟨l, ms0, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, -, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hled1 : ⟨nameOf i, T⟩ ∈ S₁.leaders := by rw [hfr]; exact hled
  have he : (atNode (nameOf i) (evSend go!"timeoutnow" (nameOf j) {})).e_ = .ok go!"rpc.send" :=
    Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evSend go!"timeoutnow" (nameOf j) {})).node_ = .ok (nameOf i) :=
    Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evSend go!"timeoutnow" (nameOf j) {})).kind_ = .ok go!"timeoutnow" :=
    Event.kind_of _ rfl (by bits)
  have hpe : (atNode (nameOf i) (evSend go!"timeoutnow" (nameOf j) {})).peer_ = .ok (nameOf j) :=
    Event.peer_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hrdy
  have hname := name_k hnode
  have hm : FactOk σ (timeoutNowFact (nameOf i) (nameOf j)) := by
    obtain ⟨ℓ, T', heq, hT'⟩ := hS1.leaders _ hled1
    have hℓ : ℓ = i := (nameOf_inj (congrArg LeaderRec.server heq)).symm
    subst hℓ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, j, rfl, hj, T', hT'⟩))))
  have hledany : S₁.leaders.any (fun l => l.server == nameOf i) = true :=
    List.any_eq_true.mpr ⟨_, hled1, by simp⟩
  have hji' : (nameOf j == nameOf i) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hji (nameOf_inj h)
  have hbind : S₁.bind (atNode (nameOf i) (evSend go!"timeoutnow" (nameOf j) {})) =
      .ok (some { S₁ with msgs := factsAdd S₁.msgs (timeoutNowFact (nameOf i) (nameOf j)) }) := by
    unfold State.bind State.send
    simp +decide only [he, hkd, hn, hpe, hk, hrd, bind, Except.bind, pure, Except.pure, ↓reduceIte,
      Bool.not_true, Bool.false_eq_true]
    split
    · rename_i hc
      have hc' := (factsHas_iff _ _).mp hc
      have : factsAdd S₁.msgs (timeoutNowFact (nameOf i) (nameOf j)) = S₁.msgs := by unfold factsAdd; rw [(factsHas_iff _ _).mpr hc']; rfl
      rw [this]
    · unfold State.sendTimeoutNow
      simp only [hname, hledany, hji', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      try rfl
  have hparts := send_parts (S := S₁) (ns := { S₁ with msgs := factsAdd S₁.msgs (timeoutNowFact (nameOf i) (nameOf j)) }) (n := nameOf i)
    (k := k) he rfl hkd (Or.inr (Or.inr rfl)) hk
  have hms : ∀ m ∈ factsAdd S₁.msgs (timeoutNowFact (nameOf i) (nameOf j)), FactOk σ m := by
    intro m hm'
    rcases (mem_factsAdd _ _ _).mp hm' with h | h
    · exact hS1.facts m h
    · rw [h]; exact hm
  have hsub : S₁.msgs ⊆ factsAdd S₁.msgs (timeoutNowFact (nameOf i) (nameOf j)) := fun m hm' => (mem_factsAdd _ _ _).mpr (Or.inl hm')
  obtain ⟨hr, hrec, htn, hj', notes, hno⟩ := hparts
  have ht := track_quiet (ns := { S₁ with msgs := factsAdd S₁.msgs (timeoutNowFact (nameOf i) (nameOf j)) }) hrec hk he (by decide)
    (by decide) rfl rfl rfl hsnap hsnap hbase rfl
  have hst := step_eq he (by decide) hbind hn hr ht htn hk hj' hno
  refine ⟨_, _, hst, ?_⟩
  have key : ∀ X : State, NodeEq S₁ X → X.msgs = factsAdd S₁.msgs (timeoutNowFact (nameOf i) (nameOf j)) → X.leaders = S₁.leaders →
      X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.chain = S₁.chain → X.viol = S₁.viol →
      X.tn = S₁.tn → violated X = [] ∧ Sim cfg X σ V ∧ TokOk X (.fact (timeoutNowFact (nameOf i) (nameOf j))) := by
    intro X hN hm hl hv hll hch hvi htn
    have hpost := post_msgs hS1 hN (by rw [hm]; exact hms) (by rw [hm]; exact hsub) hl hv hll hch hvi htn
    refine ⟨hpost.1, hpost.2, ?_⟩
    unfold TokOk timeoutNowFact
    simp +decide only [↓reduceIte]
    rw [hm]
    exact (mem_factsAdd _ _ _).mpr (Or.inr rfl)
  exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl

/-! ### The pending request -/

/-- `S'` has `S`'s per-node fields but `pending`. -/
structure NodeEqP (S S' : State) : Prop where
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
  lastApplied : S'.lastApplied = S.lastApplied
  termLen : S'.termLen = S.termLen
  srvLen : S'.srvLen = S.srvLen
  /-- (helper se) the commit indexes and `confirmed` (`Sim.com`). -/
  commitIndex : S'.commitIndex = S.commitIndex
  confirmed : S'.confirmed = S.confirmed
  /-- (helper sg) the TimeoutNow flags (`Sim.own`). -/
  transfer : S'.transfer = S.transfer

theorem simNode_pend {S S' : State} (h : NodeEqP S S') {k : Nat} {i : SID} {v : NodeV}
    (hn : SimNode S k i v) {f : Option Fact} (hp : S'.pending[k]? = some f) :
    SimNode S' k i { v with flight := f } := by
  unfold SimNode at *
  rw [h.cfg, h.ready, h.currentTerm, h.voteTerm, h.voteFor, h.log, h.snap, h.base, h.junk, h.role,
    h.lastApplied, hp]
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1,
    hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.2.1, rfl⟩

/-- `Sim` after a step that sets node `i`'s pending request to `f` (at its position `k`), its view's
`flight` with it, and changes nothing else `Sim` reads. -/
theorem sim_pend {cfg : Config} {S X : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hk : SimNode S k i (V i)) {f : Option Fact}
    (hN : NodeEqP S X) (hpk : X.pending[k]? = some f)
    (hpo : ∀ k', k' ≠ k → X.pending[k']? = S.pending[k']?) (hm : X.msgs = S.msgs)
    (hl : X.leaders = S.leaders) (hv : X.votes = S.votes) (hll : X.ledLog = S.ledLog)
    (hch : X.chain = S.chain) (hvi : X.viol = S.viol) (htn : X.tn = S.tn)
    (hf : ∀ m, f = some m →
      m.type = go!"append" ∧ m.dst = nameOf i ∧ (m ∈ X.msgs ∨ m.term < ((V i).cur.term : Int))) :
    violated X = [] ∧ Sim cfg X σ (upd V i { V i with flight := f }) := by
  have hdur : ∀ x, (upd V i { V i with flight := f } x).dur = (V x).dur := by
    intro x; by_cases hx : x = i
    · subst hx; rw [upd_eq]
    · rw [upd_neq _ _ _ _ hx]
  have hann : ∀ x, (upd V i { V i with flight := f } x).ann = (V x).ann := by
    intro x; by_cases hx : x = i
    · subst hx; rw [upd_eq]
    · rw [upd_neq _ _ _ _ hx]
  have hnd := server_nodup hS
  have h : Sim cfg X σ (upd V i { V i with flight := f }) := {
    cfg := by rw [hN.cfg]; exact hS.cfg
    nodes := fun x hx => by
      by_cases hxi : x = i
      · subst hxi
        refine ⟨k, ?_⟩
        rw [upd_eq]
        exact simNode_pend hN hk hpk
      · obtain ⟨k', hk'⟩ := hS.nodes x hx
        refine ⟨k', ?_⟩
        rw [upd_neq _ _ _ _ hxi]
        have hkk : k' ≠ k := by
          intro hkk; subst hkk
          have := hk'.1.symm.trans hk.1
          exact hxi (nameOf_inj (Option.some.inj this))
        have := simNode_pend hN hk' (f := (V x).flight) (by rw [hpo k' hkk]; exact hk'.2.2.2.2.2.2.2.2.2.2.2)
        exact this
    log := fun x hx => by rw [hdur]; exact hS.log x hx
    term := fun x hx => by rw [hdur]; exact hS.term x hx
    facts := by rw [hm]; exact hS.facts
    leaders := by rw [hl]; exact hS.leaders
    votes := by
      rw [hv]
      intro vr hvr
      obtain ⟨j, c, T, h1, h2⟩ := hS.votes vr hvr
      exact ⟨j, c, T, h1, by rw [hann, hdur]; exact h2⟩
    ledLog := by
      rw [hll]
      intro p hp
      obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp
      refine ⟨ℓ, T, h1, h2, ?_⟩
      rcases h3 with h3 | ⟨f, es, ha, hla, ht, he⟩
      · exact Or.inl h3
      · exact Or.inr ⟨f, es, by rw [hann]; exact ha, hla.congr (hann ℓ) (hdur ℓ), by rw [hdur]; exact ht, he⟩
    chain := by rw [hch]; exact hS.chain
    termLen := by rw [hN.termLen, hch]; exact hS.termLen
    viol := by rw [hvi]; exact hS.viol
    leaderOk := fun x hx hr => by
      by_cases hxi : x = i
      · subst hxi; rw [upd_eq] at hr ⊢; rw [hl]; exact hS.leaderOk x hx hr
      · rw [upd_neq _ _ _ _ hxi] at hr ⊢; rw [hl]; exact hS.leaderOk x hx hr
    srvLen := by rw [hN.srvLen, hN.cfg, hch]; exact hS.srvLen
    voteRec := fun x hx => by
      by_cases hxi : x = i
      · subst hxi; rw [upd_eq, hv]; exact hS.voteRec x hx
      · rw [upd_neq _ _ _ _ hxi, hv]; exact hS.voteRec x hx
    tn := by rw [htn, hm]; exact hS.tn
    logs := by
      refine hS.logs.keep hdur hann (fun x hx => Or.inl ?_) (fun p hp => Or.inl (hll ▸ hp))
        (hll ▸ hS.logs.ledSorted)
      by_cases hxi : x = i
      · subst hxi; rw [upd_eq] at hx; exact hx
      · rw [upd_neq _ _ _ _ hxi] at hx; exact hx
    com := hS.com.keep (htl := hN.termLen) (hctm := fun _ => by rw [hN.currentTerm]; exact Int.le_refl _)
      hN.cfg hN.commitIndex hch
      (fun l hlm ho => by
        rw [hl] at hlm; rw [over_congr hN.currentTerm] at ho; rw [hll]; exact hS.com.ledHas l hlm ho)
      (fun x hx => (hS.com.annCut x hx).congr (hann x) (hdur x)) (by rw [hN.confirmed])
      (fun x hx m hmx => by
        by_cases hxi : x = i
        · subst hxi; rw [upd_eq] at hmx ⊢; exact hf m hmx
        · rw [upd_neq _ _ _ _ hxi] at hmx ⊢
          obtain ⟨h1, h2, h3⟩ := hS.com.flightOk x hx m hmx
          exact ⟨h1, h2, by rw [hm]; exact h3⟩)
      (hS.com.curTerm_congr hdur hann)
    own := hS.own.keep hN.cfg hN.transfer htn (upd_xt V i _ rfl rfl) }
  exact ⟨violated_nil h, h⟩

/-- `S` with node `k`'s pending request `m`. -/
def withPend (S : State) (k : Nat) (f : Option Fact) : State :=
  { S with pending := setPending S.pending k f }

theorem setAt_get_self {α : Type} (l : List α) (k : Nat) (v : α) (hk : k < l.length) :
    (setAt l (k : Int) v)[k]? = some v := by
  unfold setAt
  rw [if_neg (by omega)]
  simp [hk]

theorem setAt_get_ne {α : Type} (l : List α) (k k' : Nat) (v : α) (h : k' ≠ k) :
    (setAt l (k : Int) v)[k']? = l[k']? := by
  unfold setAt
  simp only [Int.natCast_nonneg, Int.not_lt.mpr, ↓reduceIte, Int.toNat_natCast]
  simp [List.getElem?_set, Ne.symm h]

/-- **`sim_recvAppend.law` holds.** -/
theorem sim_recvAppend : sim_recvAppend.law := by
  intro cfg S σ V i src T prev pt ents lci hS hP hi hcp
  refine takes_of_step (fun S' => Sim cfg S' σ (upd V i { V i with flight := some (aeFact src i T prev pt ents lci) }))
    hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, -, -⟩ := gc_reach hS hP hstar
  -- the request is still a fact after `GC` (it has a copy in flight), or of a term the node left
  have hf1 : aeFact src i T prev pt ents lci ∈ S₁.msgs ∨ (T : Int) < (V i).cur.term := by
    rcases hcp with h | ⟨hm, hc⟩
    · exact Or.inr h
    · by_cases hlt : (T : Int) < (V i).cur.term
      · exact Or.inr hlt
      · left
        obtain ⟨k0, hN0⟩ := hS.nodes i hi
        have hpos0 : posN S (nameOf i) = k0 := by
          unfold posN; rw [pos_of_getElem? (server_nodup hS) hN0.1]; rfl
        rw [hpos0] at hc
        refine gcStar_keeps_counted hstar rfl (idx_node hS hN0.1) ?_ hm hc
        rw [getElem!_of hN0.2.2.1]
        show ((V i).cur.term : Int) ≤ (T : Int)
        omega
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have he : (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))).e_ =
      .ok go!"rpc.recv" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))).node_ =
      .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))).kind_ =
      .ok go!"append" := Event.kind_of _ rfl (by bits)
  have hsr : (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))).src_ =
      .ok (nameOf src) := Event.src_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))).req_ =
      .ok (aeReqOf T prev pt ents lci) := Event.req_of _ rfl (by bits)
  have hrt : (aeReqOf T prev pt ents lci).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrp : (aeReqOf T prev pt ents lci).prevLogIndex_ = .ok (prev : Int) := Req.prevLogIndex_of _ rfl (by bits)
  have hrpt : (aeReqOf T prev pt ents lci).prevLogTerm_ = .ok (pt : Int) := Req.prevLogTerm_of _ rfl (by bits)
  have hre : (aeReqOf T prev pt ents lci).entries_ = .ok (logOf ents) := Req.entries_of _ rfl (by bits)
  have hrc : (aeReqOf T prev pt ents lci).commit_ = .ok (lci : Int) := Req.commit_of _ rfl (by bits)
  have hpos : S₁.pos (nameOf i) = k := pos_of_getElem? (server_nodup hS1) hk0
  have hb : S₁.bind (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) =
      .ok (some S₁) := by
    unfold State.bind
    simp +decide only [he, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  have hrp' : S₁.replied S₁ (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) =
      .ok (withPend S₁ k (some (aeFact src i T prev pt ents lci))) := by
    simp +decide only [State.replied, State.repliedDone, State.repliedPending, appendFact, he, hkd, hn,
      hsr, hrq, hrt, hrp, hrpt, hre, hrc, hpos, HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte, Int.natCast_nonneg, decide_true]
    rfl
  have hrec : S₁.commitRecOf (nameOf i)
      (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) = .ok {} := by
    simp +decide only [State.commitRecOf, he, HraftCheck.andM, HraftCheck.orM, bind,
      Except.bind, pure, Except.pure, ↓reduceIte]
  have htn : S₁.stepTn (nameOf i) go!"rpc.recv"
      (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) = .ok S₁.tn := by
    simp +decide only [State.stepTn, hkd, HraftCheck.andM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte]
  have hj : S₁.stepJunk (nameOf i) go!"rpc.recv" k
      (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) = .ok S₁.junk := by
    simp +decide only [State.stepJunk, State.replaces, he, HraftCheck.andM, bind, Except.bind,
      pure, Except.pure, ↓reduceIte]
  have hno : ∃ notes, S₁.notes (nameOf i)
      (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) = .ok notes := by
    simp +decide only [State.notes, State.electing, he, HraftCheck.andM, bind, Except.bind,
      pure, Except.pure, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨notes, hno⟩ := hno
  have ht := track_quiet (ns := withPend S₁ k (some (aeFact src i T prev pt ents lci))) hrec hk he
    (by decide) (by decide) rfl rfl rfl hsnap hsnap hbase rfl
  have hst := step_eq he (by decide) hb hn hrp' ht htn hk hj hno
  refine ⟨_, _, hst, ?_⟩
  have hlt : k < S₁.pending.length := (List.getElem?_eq_some_iff.mp hnode.2.2.2.2.2.2.2.2.2.2.2).1
  exact sim_pend hS1 hi hnode ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (setAt_get_self S₁.pending k _ hlt) (fun k' h => setAt_get_ne _ _ _ _ h) rfl rfl rfl rfl rfl rfl rfl
    (fun m hm => by cases hm; exact ⟨rfl, rfl, hf1⟩)

/-! ### rpc.reply -/

theorem setAt_self {α : Type} (l : List α) (k : Nat) (v : α) (h : l[k]? = some v) :
    setAt l (k : Int) v = l := by
  unfold setAt
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast]
  apply List.ext_getElem?
  intro j
  by_cases hj : j = k
  · subst hj; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1, h]
  · rw [List.getElem?_set_ne (Ne.symm hj)]

/-- The parts of the step of an `rpc.reply` of a vote, a pre-vote or a TimeoutNow, the commit not
moved: nothing but `tn` (a TimeoutNow's). -/
theorem reply_parts {S ns : State} {ev : Event} {n kd : Str} {k : Nat}
    (he : ev.e_ = .ok go!"rpc.reply") (hkd : ev.kind_ = .ok kd)
    (hkd' : kd = go!"vote" ∨ kd = go!"prevote" ∨ kd = go!"timeoutnow") (hk : S.idx n = .ok k)
    (hrd : S.ready.has n = true)
    (hcm : kd = go!"timeoutnow" ∨ ∃ cm, ev.commit_ = .ok cm ∧ cm ≤ S.commitIndex[k]!) :
    S.replied ns ev = .ok ns ∧ S.commitRecOf n ev = .ok {} ∧
      S.stepTn n go!"rpc.reply" ev = .ok (if kd = go!"timeoutnow" then setRemove S.tn n else S.tn) ∧
      S.stepJunk n go!"rpc.reply" k ev = .ok S.junk ∧ ∃ notes, S.notes n ev = .ok notes := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hkd' with rfl | rfl | rfl <;>
    simp +decide only [State.replied, State.repliedDone, State.repliedPending, he, hkd,
      HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  · rcases hcm with rfl | ⟨cm, hc, hle⟩
    · simp +decide only [State.commitRecOf, he, hkd, hrd, HraftCheck.andM, HraftCheck.orM, bind,
        Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true]
    · have hle' : decide (cm ≤ S.commitIndex[k]!) = true := decide_eq_true hle
      rcases hkd' with rfl | rfl | rfl <;>
      simp +decide only [State.commitRecOf, he, hkd, hrd, hc, hk, hle', HraftCheck.andM, HraftCheck.orM,
        bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true]
  · rcases hkd' with rfl | rfl | rfl <;>
    simp +decide only [State.stepTn, he, hkd, HraftCheck.andM, bind, Except.bind, pure, Except.pure,
      ↓reduceIte]
  · simp +decide only [State.stepJunk, State.replaces, he, HraftCheck.andM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte]
  · rcases hkd' with rfl | rfl | rfl <;>
    simp +decide only [State.notes, State.electing, he, hkd, HraftCheck.andM, bind, Except.bind,
      pure, Except.pure, ↓reduceIte] <;>
    exact ⟨_, rfl⟩

/-- **`sim_replyTimeoutNow.law` holds.** -/
theorem sim_replyTimeoutNow : sim_replyTimeoutNow.law := by
  intro cfg S σ V i src hS hP hi hrdy hcand
  refine takes_of_step (fun S' => Sim cfg S' σ (upd V i { V i with xfer := (V i).xfer || (V i).tnIn, tnIn := false }))
    hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, ⟨l, ms0, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have he : (atNode (nameOf i) (evReplyTN src)).e_ = .ok go!"rpc.reply" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReplyTN src)).node_ = .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReplyTN src)).kind_ = .ok go!"timeoutnow" := Event.kind_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hrdy
  obtain ⟨hr, hrec, htn, hj, notes, hno⟩ := reply_parts (S := S₁)
    (ns := if S₁.tn.has (nameOf i) = true then { S₁ with transfer := setBool S₁.transfer k true } else S₁)
    he hkd (Or.inr (Or.inr rfl)) hk hrd (Or.inl rfl)
  have hb : S₁.bind (atNode (nameOf i) (evReplyTN src)) =
      .ok (some (if S₁.tn.has (nameOf i) = true then { S₁ with transfer := setBool S₁.transfer k true }
        else S₁)) := by
    unfold State.bind State.reply
    simp +decide only [he, hkd, hn, hk, hrd, bind, Except.bind, pure, Except.pure, ↓reduceIte,
      Bool.not_true, Bool.false_eq_true]
    split
    · rename_i htn1
      have hin : nameOf i ∈ S₁.tn := by unfold SSet.has at htn1; simpa using htn1
      have hrole : (V i).role = candidate := hcand ((hS1.own i hi k hk0).2.mp hin)
      obtain ⟨m, hm, hmt, hmd⟩ := hS1.tn _ hin
      have hfound : S₁.msgs.any (fun m => m.type == go!"timeoutnow" && m.dst == S₁.name k) = true :=
        List.any_eq_true.mpr ⟨m, hm, by simp [hmt, hmd, name_k hnode]⟩
      have hset : setStr S₁.role k candidate = S₁.role :=
        setAt_self _ _ _ (by rw [hnode.2.2.2.2.2.2.2.2.2.1, hrole])
      unfold State.timeoutNow
      simp only [hfound, hset, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · rfl
  have ht := track_quiet (ns := if S₁.tn.has (nameOf i) = true then
      { S₁ with transfer := setBool S₁.transfer k true } else S₁) hrec hk he (by decide) (by decide)
    (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> exact hsnap) hsnap
    (by split <;> exact hbase) (by split <;> rfl)
  have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
  refine ⟨_, _, hst, ?_⟩
  refine (fun h => ⟨violated_nil h, h⟩) ?_
  have htnF : ∀ n ∈ setRemove S₁.tn (nameOf i), ∃ m ∈ S₁.msgs, m.type = go!"timeoutnow" ∧ m.dst = n :=
    fun n hn' => hS1.tn n ((mem_setRemove_iff _ _ _).mp hn').1
  have hV : ∀ j, (upd V i { V i with xfer := (V i).xfer || (V i).tnIn, tnIn := false } j).dur = (V j).dur ∧
      (upd V i { V i with xfer := (V i).xfer || (V i).tnIn, tnIn := false } j).ann = (V j).ann ∧
      (upd V i { V i with xfer := (V i).xfer || (V i).tnIn, tnIn := false } j).role = (V j).role ∧
      (upd V i { V i with xfer := (V i).xfer || (V i).tnIn, tnIn := false } j).applied = (V j).applied ∧
      (upd V i { V i with xfer := (V i).xfer || (V i).tnIn, tnIn := false } j).flight = (V j).flight :=
    fun j => by
      unfold upd
      split
      · rename_i h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hown0 := hS1.own i hi k hk0
  have hklt : k < S₁.transfer.length := by
    have := hown0.1; exact (List.getElem?_eq_some_iff.mp this).1
  have hrm : nameOf i ∈ setRemove S₁.tn (nameOf i) ↔
      ({ V i with xfer := (V i).xfer || (V i).tnIn, tnIn := false } : NodeV).tnIn = true := by
    simp [mem_setRemove_iff]
  split
  · rename_i htn1
    have hin : nameOf i ∈ S₁.tn := by unfold SSet.has at htn1; simpa using htn1
    have hT : (V i).tnIn = true := hown0.2.mp hin
    refine sim_postV hS1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hS1.facts rfl rfl rfl rfl rfl htnF (fun _ h => h) hV ?_
    refine OwnOk.set hS1.own (server_nodup hS1) rfl hk0 (fun k' hk' => setBool_get_ne _ _ _ _ hk')
      (fun n hn => mem_setRemove_ne _ _ _ hn) ?_ hrm
    show (setBool S₁.transfer k true)[k]? = some ((V i).xfer || (V i).tnIn)
    rw [hT, Bool.or_true]; exact setBool_get_self _ _ _ hklt
  · rename_i htn1
    have hin : nameOf i ∉ S₁.tn := by unfold SSet.has at htn1; simpa using htn1
    have hT : (V i).tnIn = false := by
      cases h : (V i).tnIn
      · rfl
      · exact absurd (hown0.2.mpr h) hin
    refine sim_postV hS1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hS1.facts rfl rfl rfl rfl rfl htnF (fun _ h => h) hV ?_
    refine OwnOk.set hS1.own (server_nodup hS1) rfl hk0 (fun k' _ => rfl)
      (fun n hn => mem_setRemove_ne _ _ _ hn) ?_ hrm
    show S₁.transfer[k]? = some ((V i).xfer || (V i).tnIn)
    rw [hT, Bool.or_false]; exact hown0.1

theorem getElem!_of_simNode_ct {S : State} {k : Nat} {i : SID} {v : NodeV} (hn : SimNode S k i v) :
    S.currentTerm[k]! = (v.cur.term : Int) := getElem!_of hn.2.2.1

/-- **`sim_replyVote.law` holds.** -/
theorem sim_replyVote : sim_replyVote.law := by
  intro cfg S σ V i c T li lt rt cm k0 g hS hP hi hrdy hk00 hcm hgv hgf
  refine takes_of_step (fun S' => Sim cfg S' σ V ∧ (g = true → TokOk S' (.fact (grantFactOf i c T))))
    hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, -, ⟨l, ms0, d, hfr⟩, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hkk : k = k0 := by
    have h1 : S₁.cfg.server[k0]? = some (nameOf i) := by rw [hfr]; exact hk00
    have := (idx_node hS1 h1).symm.trans hk
    exact (Except.ok.inj this).symm
  subst hkk
  have hcm1 : (cm : Int) ≤ S₁.commitIndex[k]! := by rw [hfr]; exact hcm
  have he : (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).e_ =
      .ok go!"rpc.reply" := Event.e_of _ rfl (by bits)
  have hn : (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).node_ =
      .ok (nameOf i) := Event.node_of _ rfl (by bits)
  have hkd : (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).kind_ =
      .ok go!"vote" := Event.kind_of _ rfl (by bits)
  have hsr : (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).src_ =
      .ok (nameOf c) := Event.src_of _ rfl (by bits)
  have hrq : (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).req_ =
      .ok (rvReqOf T li lt) := Event.req_of _ rfl (by bits)
  have hrs : (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).resp_ =
      .ok (rvRespOf rt g) := Event.resp_of _ rfl (by bits)
  have hcmt : (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)).commit_ =
      .ok (cm : Int) := Event.commit_of _ rfl (by bits)
  have hrt : (rvReqOf T li lt).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hgr : (rvRespOf rt g).granted_ = .ok g := Resp.granted_of _ rfl (by bits)
  have hrsT : (rvRespOf rt g).term_ = .ok (rt : Int) := Resp.term_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hrdy
  have hmv : decide ((cm : Int) > S₁.commitIndex[k]!) = false := decide_eq_false (Int.not_lt.mpr hcm1)
  cases g with
  | true =>
    have hvm : ⟨nameOf i, (T : Int), nameOf c⟩ ∈ S₁.votes := by rw [hfr]; exact (hgv rfl).1
    have hvh : votesHas S₁.votes ⟨nameOf i, (T : Int), nameOf c⟩ = true :=
      List.any_eq_true.mpr ⟨_, hvm, beq_self_eq_true _⟩
    have hfo : FactOk σ (grantFactOf i c T) := by
      obtain ⟨L, b, hv⟩ := (hgv rfl).2
      exact Or.inr (Or.inr (Or.inl ⟨i, c, T, rfl, L, b, hv⟩))
    have hb : S₁.bind (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt)
        (rvRespOf rt true) cm)) = .ok (some { S₁ with msgs := factsAdd S₁.msgs (grantFactOf i c T) }) := by
      unfold State.bind State.reply State.commitMove State.moved
      simp +decide only [he, hkd, hn, hk, hrd, hsr, hrq, hrs, hcmt, hrt, hgr, hvh, hmv, bind,
        Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rfl
    obtain ⟨hr, hrec, htn, hj, notes, hno⟩ := reply_parts (S := S₁)
      (ns := { S₁ with msgs := factsAdd S₁.msgs (grantFactOf i c T) }) he hkd (Or.inl rfl) hk hrd
      (Or.inr ⟨_, hcmt, hcm1⟩)
    have ht := track_quiet (ns := { S₁ with msgs := factsAdd S₁.msgs (grantFactOf i c T) }) hrec hk he
      (by decide) (by decide) rfl rfl rfl hsnap hsnap hbase rfl
    have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
    refine ⟨_, _, hst, ?_⟩
    have hms : ∀ m ∈ factsAdd S₁.msgs (grantFactOf i c T), FactOk σ m := by
      intro m hm'
      rcases (mem_factsAdd _ _ _).mp hm' with h | h
      · exact hS1.facts m h
      · rw [h]; exact hfo
    have hsub : S₁.msgs ⊆ factsAdd S₁.msgs (grantFactOf i c T) :=
      fun m hm' => (mem_factsAdd _ _ _).mpr (Or.inl hm')
    have key : ∀ X : State, NodeEq S₁ X → X.msgs = factsAdd S₁.msgs (grantFactOf i c T) →
        X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.chain = S₁.chain →
        X.viol = S₁.viol → X.tn = S₁.tn →
        violated X = [] ∧ Sim cfg X σ V ∧ (true = true → TokOk X (.fact (grantFactOf i c T))) := by
      intro X hN hm hl hv hll hch hvi htn
      have hpost := post_msgs hS1 hN (by rw [hm]; exact hms) (by rw [hm]; exact hsub) hl hv hll hch
        hvi htn
      refine ⟨hpost.1, hpost.2, fun _ => ?_⟩
      unfold TokOk grantFactOf
      simp +decide only [↓reduceIte]
      left
      rw [hm]
      exact (mem_factsAdd _ _ _).mpr (Or.inr rfl)
    exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  | false =>
    obtain ⟨hann, hrt'⟩ := hgf rfl
    have hct := getElem!_of_simNode_ct hnode
    have hle : decide ((rt : Int) ≤ S₁.currentTerm[k]!) = true := by
      rw [hct]; unfold NodeV.cur; rw [hann]; simp [Dur.after]; omega
    have hb : S₁.bind (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt)
        (rvRespOf rt false) cm)) = .ok (some { S₁ with msgs := S₁.msgs }) := by
      unfold State.bind State.reply State.commitMove State.moved
      simp +decide only [he, hkd, hn, hk, hrd, hsr, hrq, hrs, hcmt, hrt, hgr, hrsT, hmv, hle, bind,
        Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    obtain ⟨hr, hrec, htn, hj, notes, hno⟩ := reply_parts (S := S₁)
      (ns := { S₁ with msgs := S₁.msgs }) he hkd (Or.inl rfl) hk hrd (Or.inr ⟨_, hcmt, hcm1⟩)
    have ht := track_quiet (ns := { S₁ with msgs := S₁.msgs }) hrec hk he
      (by decide) (by decide) rfl rfl rfl hsnap hsnap hbase rfl
    have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
    refine ⟨_, _, hst, ?_⟩
    have key : ∀ X : State, NodeEq S₁ X → X.msgs = S₁.msgs → X.leaders = S₁.leaders →
        X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.chain = S₁.chain → X.viol = S₁.viol →
        X.tn = S₁.tn → violated X = [] ∧ Sim cfg X σ V ∧ (false = true → TokOk X (.fact (grantFactOf i c T))) := by
      intro X hN hm hl hv hll hch hvi htn
      have hpost := post_same hS1 hN hm hl hv hll hch hvi htn
      exact ⟨hpost.1, hpost.2, fun h => absurd h (by decide)⟩
    exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl

end HraftSim
end EtcdGrove
end Perennial
