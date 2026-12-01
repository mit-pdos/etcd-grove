/-
Lean-first (no Rocq counterpart).

# #68 H2b: a pre-vote request's `rpc.send` with its token (helper hn, 2026-12-01;
`notes/hraft-antithesis-h2-refinement.md` §12.6.1, row R11's P5)

The binding's `Send` of a pre-vote (B 317-321, `State.send`'s `prevote` arm) adds the request's fact (`SendPreVote`,
M 124-128) iff it is not yet in `msgs`, the sender is reported `candidate`, and the request is the sender's
`PreVoteRequest` for `currentTerm + 1` (its log's last entry). So when the sender's view is a candidate at `T - 1`
with last entry `(li, lt)`, the fact is in `msgs` after the send (added, or there already); when the view's term is
`T` or past it, the request's token holds by `Garbage`'s condition. Either way the send mints `TokOk`'s pre-vote
token (`PvTok`), which the replier's grant needs (`sim_replyPrevote`'s premise). `sim_sendPrevote.law` (no token)
is unchanged. Defs tier.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Commit

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-- **The pre-vote request's token is `PvTok`** (`TokOk`'s `prevote` arm). -/
theorem tokOk_pv {S : State} {c : SID} {T li lt : Nat} :
    TokOk S (.fact (pvFactOf c T li lt)) ↔ PvTok S c T li lt := by
  have h : (pvFactOf c T li lt).type = go!"prevote" := rfl
  unfold TokOk PvTok
  simp +decide only [h, ↓reduceIte]
  exact Iff.rfl

/-- **What the sender's view satisfies at a pre-vote's `rpc.send`** for the send to mint the request's token: a
reported candidate at `T - 1` whose log's last entry is `(li, lt)` (the binding then adds the fact), or at `T` or
past it (the fact is garbage, its token holds). What raft must give the sending goroutine (§12.6.1). -/
def PvSendOk (v : NodeV) (T li lt : Nat) : Prop :=
  (v.role = candidate ∧ T = v.cur.term + 1 ∧ li = v.cur.log.length ∧
    lt = github_com.hashicorp.raft.proto.lastTerm v.cur.log) ∨ T ≤ v.cur.term

/-- **rpc.send, a pre-vote request, with its token** (B 317-321): as `sim_sendPrevote.law`, and, the sender's view
satisfying `PvSendOk`, the request's token (`TokOk`'s pre-vote arm, `PvTok`). -/
abbrev sim_sendPrevoteF.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (T li lt : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → cfg.preVote = true → PvSendOk (V i) T li lt →
    ∃ S', Takes S (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))) S' ∧
      Sim cfg S' σ V ∧ TokOk S' (.fact (pvFactOf i T li lt))

/-- **`sim_sendPrevoteF.law` holds**: `sim_sendPrevote`'s step, the fact in `msgs` after it when the view is the
candidate's (added by `SendPreVote`, or there already: the guard's other conjuncts hold), the term past `T` else. -/
theorem sim_sendPrevoteF_ok : sim_sendPrevoteF.law := by
  intro cfg S σ V i j T li lt hS hP hi hrdy hpv hok
  refine takes_of_step (fun S' => Sim cfg S' σ V ∧ TokOk S' (.fact (pvFactOf i T li lt))) hS hP ?_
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
  have hm : FactOk σ (pvFactOf i T li lt) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, T, li, lt, rfl, hi⟩)))))
  have hname := name_k hnode
  have hct : S₁.currentTerm[k]! = ((V i).cur.term : Int) := getElem!_of hnode.2.2.1
  have hlog : S₁.log[k]! = logOf (V i).cur.log := getElem!_of hnode.2.2.2.2.2.1
  have hrole : S₁.role[k]! = (V i).role := getElem!_of hnode.2.2.2.2.2.2.2.2.2.1
  -- the candidate's case: the request is the binding's `PreVoteRequest`
  have hreq : ∀ (h1 : (V i).role = candidate ∧ T = (V i).cur.term + 1 ∧ li = (V i).cur.log.length ∧
      lt = github_com.hashicorp.raft.proto.lastTerm (V i).cur.log),
      S₁.preVoteRequest k (S₁.currentTerm[k]! + 1) = pvFactOf i T li lt := by
    rintro ⟨-, hT, hli, hlt⟩
    subst hT hli hlt
    unfold State.preVoteRequest State.lastTerm pvFactOf voteFactOf
    rw [hname, hlog, lastTerm_logOf, hct]
    simp [logOf]
  have hbind : ∃ ms, S₁.bind (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))) =
      .ok (some { S₁ with msgs := ms }) ∧ (∀ m ∈ ms, FactOk σ m) ∧ S₁.msgs ⊆ ms ∧
      (((V i).role = candidate ∧ T = (V i).cur.term + 1 ∧ li = (V i).cur.log.length ∧
        lt = github_com.hashicorp.raft.proto.lastTerm (V i).cur.log) → pvFactOf i T li lt ∈ ms) := by
    unfold State.bind State.send preVoteFact
    simp +decide only [he, hkd, hn, hrq, hrt, hri, hrl, hk, hrd, hcfg, bind, Except.bind, pure,
      Except.pure, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨-, hrole'⟩, heq⟩ := hc
      rw [Fact.equal_iff] at heq
      unfold State.sendPreVote
      simp only [hcfg, bne, hrole', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · intro m hm'
        rcases (mem_factsAdd _ _ _).mp hm' with h | h
        · exact hS1.facts m h
        · rw [h, ← heq]; exact hm
      · intro m hm'; exact (mem_factsAdd _ _ _).mpr (Or.inl hm')
      · intro _; exact (mem_factsAdd _ _ _).mpr (Or.inr heq)
    · rename_i hc
      refine ⟨S₁.msgs, rfl, hS1.facts, fun _ h => h, ?_⟩
      intro h1
      have hr := hreq h1
      refine Classical.byContradiction fun hnot => ?_
      apply hc
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Bool.not_eq_true']
        cases hf : factsHas S₁.msgs _
        · rfl
        · exact absurd ((factsHas_iff _ _).mp hf) hnot
      · rw [hrole, h1.1]; exact beq_self_eq_true _
      · rw [Fact.equal_iff, hr]; rfl
  obtain ⟨ms, hb, hms, hsub, hadd⟩ := hbind
  have hparts := send_parts (S := S₁) (ns := { S₁ with msgs := ms }) (n := nameOf i) (k := k) he rfl hkd
    (Or.inr (Or.inl rfl)) hk
  obtain ⟨hr, hrec, htn, hj', notes, hno⟩ := hparts
  have ht := track_quiet (ns := { S₁ with msgs := ms }) hrec hk he (by decide)
    (by decide) rfl rfl rfl hsnap hsnap hbase rfl
  have hst := step_eq he (by decide) hb hn hr ht htn hk hj' hno
  refine ⟨_, _, hst, ?_⟩
  have key : ∀ X : State, NodeEq S₁ X → X.msgs = ms → X.leaders = S₁.leaders →
      X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.chain = S₁.chain → X.viol = S₁.viol →
      X.tn = S₁.tn → violated X = [] ∧ Sim cfg X σ V ∧ TokOk X (.fact (pvFactOf i T li lt)) := by
    intro X hN hm' hl hv hll hch hvi htn'
    have hpost := post_msgs hS1 hN (by rw [hm']; exact hms) (by rw [hm']; exact hsub) hl hv hll hch hvi htn'
    refine ⟨hpost.1, hpost.2, ?_⟩
    rw [tokOk_pv]
    unfold PvTok
    rcases hok with h1 | h2
    · left; rw [hm']; exact hadd h1
    · right
      rw [posN_congr hN.cfg, posN_of_idx hk, hN.currentTerm, hct]
      exact_mod_cast h2
  exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl rfl

end HraftSim
end EtcdGrove
end Perennial
