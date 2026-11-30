/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Return`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Return
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__resp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__granted
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__success
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__req
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__entries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__peer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__node
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.OkP

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- The step of `State.return_`'s fold over `msgs` for an append (or heartbeat) reply. -/
def State.Return_appStep (ev : Event) (n : Str) (a : Bool) (m : Fact) : EvalM Bool := do
  if (← andM (pure (m.type == go!"ack")) <| andM (do pure (m.src == (← ev.peer_))) <|
        andM (pure (m.dst == n)) <| andM (do pure (m.term == (← (← ev.req_).term_)))
        (do pure (decide (m.index ≥ (← (← ev.req_).prevLogIndex_) +
          (← (← ev.req_).entries_).length)))) then
    return true
  return a

/-- The step of `State.return_`'s fold over `msgs` for a snapshot reply. -/
def State.Return_snapStep (ev : Event) (n : Str) (a : Bool) (m : Fact) : EvalM Bool := do
  if (← andM (pure (m.type == go!"ack")) <| andM (do pure (m.src == (← ev.peer_))) <|
        andM (pure (m.dst == n)) <| andM (do pure (m.term == (← (← ev.req_).term_)))
        (do pure (decide (m.index ≥ (← (← ev.req_).index_))))) then
    return true
  return a

/-- A fold that evaluates: its prefix one element longer evaluates, through the step's value. -/
theorem foldlM_take_step {α β : Type} {f : β → α → EvalM β} {b r acc : β} {l : List α} {i : Nat} {x : α}
    (h : l.foldlM f b = .ok r) (hx : l[i]? = some x) (hi : (l.take i).foldlM f b = .ok acc) :
    ∃ acc', f acc x = .ok acc' ∧ (l.take (i + 1)).foldlM f b = .ok acc' := by
  rw [← List.take_append_drop (i + 1) l, List.foldlM_append] at h
  obtain ⟨r1, h1, -⟩ := bind_ok h
  refine ⟨r1, ?_, h1⟩
  rw [List.take_add_one, hx, Option.toList_some, List.foldlM_append, hi] at h1
  simp only [ok_bind, List.foldlM_cons, List.foldlM_nil] at h1
  obtain ⟨y, hy, h2⟩ := bind_ok h1
  cases h2; exact hy

/-- What a step of the append fold evaluated, condition by condition (Go's `&&`, short-circuit). -/
theorem State.Return_appStep_cases {ev : Event} {n : Str} {a r : Bool} {m : Fact}
    (h : State.Return_appStep ev n a m = .ok r) :
    (m.type ≠ go!"ack" → r = a) ∧
    (m.type = go!"ack" → ∃ pe, ev.peer_ = .ok pe ∧ (m.src ≠ pe → r = a) ∧
      (m.src = pe → m.dst ≠ n → r = a) ∧
      (m.src = pe → m.dst = n → ∃ rq t, ev.req_ = .ok rq ∧ rq.term_ = .ok t ∧ (m.term ≠ t → r = a) ∧
        (m.term = t → ∃ pl es, rq.prevLogIndex_ = .ok pl ∧ rq.entries_ = .ok es ∧
          r = (if m.index ≥ pl + es.length then true else a)))) := by
  unfold State.Return_appStep at h
  by_cases h1 : m.type = go!"ack"
  · have e1 : (m.type == go!"ack") = true := beq_iff_eq.mpr h1
    refine ⟨fun h' => absurd h1 h', fun _ => ?_⟩
    cases hp : ev.peer_ with
    | error e => simp only [e1, hp, pure_ok, ok_bind, error_bind, andM_ok_true] at h; cases h
    | ok pe =>
      refine ⟨pe, rfl, fun h2 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_⟩
      · have e2 : (m.src == pe) = false := beq_eq_false_iff_ne.mpr h2
        simp only [e1, hp, e2, pure_ok, ok_bind, andM_ok_true, andM_ok_false, Bool.false_eq_true,
          if_false] at h
        cases h; rfl
      · have e2 : (m.src == pe) = true := beq_iff_eq.mpr h2
        have e3 : (m.dst == n) = false := beq_eq_false_iff_ne.mpr h3
        simp only [e1, hp, e2, e3, pure_ok, ok_bind, andM_ok_true, andM_ok_false, Bool.false_eq_true,
          if_false] at h
        cases h; rfl
      · have e2 : (m.src == pe) = true := beq_iff_eq.mpr h2
        have e3 : (m.dst == n) = true := beq_iff_eq.mpr h3
        cases hq : ev.req_ with
        | error e => simp only [e1, hp, e2, e3, hq, pure_ok, ok_bind, error_bind, andM_ok_true] at h; cases h
        | ok rq =>
          cases ht : rq.term_ with
          | error e =>
            simp only [e1, hp, e2, e3, hq, ht, pure_ok, ok_bind, error_bind, andM_ok_true] at h; cases h
          | ok t =>
            refine ⟨rq, t, rfl, ht, fun h4 => ?_, fun h4 => ?_⟩
            · have e4 : (m.term == t) = false := beq_eq_false_iff_ne.mpr h4
              simp only [e1, hp, e2, e3, hq, ht, e4, pure_ok, ok_bind, andM_ok_true, andM_ok_false,
                Bool.false_eq_true, if_false] at h
              cases h; rfl
            · have e4 : (m.term == t) = true := beq_iff_eq.mpr h4
              cases hpl : rq.prevLogIndex_ with
              | error e =>
                simp only [e1, hp, e2, e3, hq, ht, e4, hpl, pure_ok, ok_bind, error_bind, andM_ok_true] at h
                cases h
              | ok pl =>
                cases hes : rq.entries_ with
                | error e =>
                  simp only [e1, hp, e2, e3, hq, ht, e4, hpl, hes, pure_ok, ok_bind, error_bind,
                    andM_ok_true] at h
                  cases h
                | ok es =>
                  refine ⟨pl, es, rfl, rfl, ?_⟩
                  simp only [e1, hp, e2, e3, hq, ht, e4, hpl, hes, pure_ok, ok_bind, andM_ok_true] at h
                  by_cases h5 : m.index ≥ pl + es.length
                  · simp only [h5, decide_true, if_true] at h ⊢; cases h; rfl
                  · simp only [h5, decide_false, Bool.false_eq_true, if_false] at h ⊢; cases h; rfl
  · have e1 : (m.type == go!"ack") = false := beq_eq_false_iff_ne.mpr h1
    refine ⟨fun _ => ?_, fun h' => absurd h' h1⟩
    simp only [e1, pure_ok, ok_bind, andM_ok_false, Bool.false_eq_true, if_false] at h
    cases h; rfl

/-- What a step of the snapshot fold evaluated, condition by condition. -/
theorem State.Return_snapStep_cases {ev : Event} {n : Str} {a r : Bool} {m : Fact}
    (h : State.Return_snapStep ev n a m = .ok r) :
    (m.type ≠ go!"ack" → r = a) ∧
    (m.type = go!"ack" → ∃ pe, ev.peer_ = .ok pe ∧ (m.src ≠ pe → r = a) ∧
      (m.src = pe → m.dst ≠ n → r = a) ∧
      (m.src = pe → m.dst = n → ∃ rq t, ev.req_ = .ok rq ∧ rq.term_ = .ok t ∧ (m.term ≠ t → r = a) ∧
        (m.term = t → ∃ ix, rq.index_ = .ok ix ∧ r = (if m.index ≥ ix then true else a)))) := by
  unfold State.Return_snapStep at h
  by_cases h1 : m.type = go!"ack"
  · have e1 : (m.type == go!"ack") = true := beq_iff_eq.mpr h1
    refine ⟨fun h' => absurd h1 h', fun _ => ?_⟩
    cases hp : ev.peer_ with
    | error e => simp only [e1, hp, pure_ok, ok_bind, error_bind, andM_ok_true] at h; cases h
    | ok pe =>
      refine ⟨pe, rfl, fun h2 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_⟩
      · have e2 : (m.src == pe) = false := beq_eq_false_iff_ne.mpr h2
        simp only [e1, hp, e2, pure_ok, ok_bind, andM_ok_true, andM_ok_false, Bool.false_eq_true,
          if_false] at h
        cases h; rfl
      · have e2 : (m.src == pe) = true := beq_iff_eq.mpr h2
        have e3 : (m.dst == n) = false := beq_eq_false_iff_ne.mpr h3
        simp only [e1, hp, e2, e3, pure_ok, ok_bind, andM_ok_true, andM_ok_false, Bool.false_eq_true,
          if_false] at h
        cases h; rfl
      · have e2 : (m.src == pe) = true := beq_iff_eq.mpr h2
        have e3 : (m.dst == n) = true := beq_iff_eq.mpr h3
        cases hq : ev.req_ with
        | error e => simp only [e1, hp, e2, e3, hq, pure_ok, ok_bind, error_bind, andM_ok_true] at h; cases h
        | ok rq =>
          cases ht : rq.term_ with
          | error e =>
            simp only [e1, hp, e2, e3, hq, ht, pure_ok, ok_bind, error_bind, andM_ok_true] at h; cases h
          | ok t =>
            refine ⟨rq, t, rfl, ht, fun h4 => ?_, fun h4 => ?_⟩
            · have e4 : (m.term == t) = false := beq_eq_false_iff_ne.mpr h4
              simp only [e1, hp, e2, e3, hq, ht, e4, pure_ok, ok_bind, andM_ok_true, andM_ok_false,
                Bool.false_eq_true, if_false] at h
              cases h; rfl
            · have e4 : (m.term == t) = true := beq_iff_eq.mpr h4
              cases hix : rq.index_ with
              | error e =>
                simp only [e1, hp, e2, e3, hq, ht, e4, hix, pure_ok, ok_bind, error_bind, andM_ok_true] at h
                cases h
              | ok ix =>
                refine ⟨ix, rfl, ?_⟩
                simp only [e1, hp, e2, e3, hq, ht, e4, hix, pure_ok, ok_bind, andM_ok_true] at h
                by_cases h5 : m.index ≥ ix
                · simp only [h5, decide_true, if_true] at h ⊢; cases h; rfl
                · simp only [h5, decide_false, Bool.false_eq_true, if_false] at h ⊢; cases h; rfl
  · have e1 : (m.type == go!"ack") = false := beq_eq_false_iff_ne.mpr h1
    refine ⟨fun _ => ?_, fun h' => absurd h' h1⟩
    simp only [e1, pure_ok, ok_bind, andM_ok_false, Bool.false_eq_true, if_false] at h
    cases h; rfl

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

set_option maxHeartbeats 1600000 in
set_option goose.wp.extras false in
theorem State.Return.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_resp : Event.resp.spec (GF := GF) (hG := hG))
    (wp_gr : Resp.granted.spec (GF := GF) (hG := hG))
    (wp_succ : Resp.success.spec (GF := GF) (hG := hG))
    (wp_req : Event.req.spec (GF := GF) (hG := hG))
    (wp_rt : Req.term.spec (GF := GF) (hG := hG))
    (wp_rpl : Req.prevLogIndex.spec (GF := GF) (hG := hG))
    (wp_ren : Req.entries.spec (GF := GF) (hG := hG))
    (wp_ri : Req.index.spec (GF := GF) (hG := hG))
    (wp_peer : Event.peer.spec (GF := GF) (hG := hG))
    (wp_node : Event.node.spec (GF := GF) (hG := hG))
    (wp_fh : factsHas.spec (GF := GF) (hG := hG)) :
    State.Return.spec (GF := GF) (hG := hG) := by
  intro p s e ev o
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, Ho⟩ := Hpre
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  have hN := numBound_eq
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.return_ at Ho
  obtain ⟨kd, hkd, Ho⟩ := bind_ok (m := ev.kind_) Ho
  wpx
  wp_apply wp_kind e ev kd $$ [He]
  · iframe He; ipureintro; exact hkd
  wpx
  wp_if_destruct
  · -- vote
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨rs, hrs, Ho⟩ := bind_ok (m := ev.resp_) Ho
    obtain ⟨gr, hgr, Ho⟩ := bind_ok (m := rs.granted_) Ho
    wpx
    wp_apply wp_resp e ev rs $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrs
    wpx
    wp_apply wp_gr rp rs gr $$ [Hrp]
    · iframe Hrp; ipureintro; exact hgr
    wpx
    cases gr
    · simp only [Bool.false_eq_true, if_false] at Ho
      cases Ho
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
    simp only [if_true] at Ho
    obtain ⟨pe, hpe, Ho⟩ := bind_ok (m := ev.peer_) Ho
    obtain ⟨nd, hnd, Ho⟩ := bind_ok (m := ev.node_) Ho
    obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
    obtain ⟨t, ht, Ho⟩ := bind_ok (m := rq.term_) Ho
    obtain ⟨nd2, hnd2, Ho⟩ := bind_ok (m := ev.node_) Ho
    rw [hnd] at hnd2; cases hnd2
    obtain ⟨k, hk, Ho⟩ := bind_ok (m := s.idx nd) Ho
    obtain ⟨rq2, hrq2, Ho⟩ := bind_ok (m := ev.req_) Ho
    rw [hrq] at hrq2; cases hrq2
    obtain ⟨t2, ht2, Ho⟩ := bind_ok (m := rq.term_) Ho
    rw [ht] at ht2; cases ht2
    wpx
    wp_apply wp_peer e ev pe $$ [He]
    · iframe He; ipureintro; exact hpe
    wpx
    wp_apply wp_node e ev nd $$ [He]
    · iframe He; ipureintro; exact hnd
    wpx
    wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
    · iframe He; ipureintro; exact hrq
    wpx
    wp_apply wp_rt rp2 rq t $$ [Hrp2] as %wt %Hwt
    · iframe Hrp2; ipureintro; exact ht
    wpx
    wp_apply wp_fh g.Msgs' s.msgs _ { type := go!"grant", src := pe, dst := nd, term := t } $$ [HMsgs]
    · iframe HMsgs
      iunfold factRO
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Hwt, rfl, rfl, rfl, rfl, rfl, rfl⟩
      iapply logRO_nil
    wpx
    wp_apply wp_node e ev nd $$ [He]
    · iframe He; ipureintro; exact hnd
    wpx
    wp_apply wp_idx p s nd k $$ [Hs] as %wk %Hwk
    · iframe Hs; ipureintro; exact hk
    obtain ⟨Hwk1, Hwk2⟩ := Hwk
    have Hk0 : 0 ≤ sint.Z wk := by omega
    have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
    subst hkn
    have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
    icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact ⟨Hk0, Hk1⟩) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
    wpx
    wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
    · iexact Hct
    wpx
    wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
    · iframe He; ipureintro; exact hrq
    wpx
    wp_apply wp_rt rp3 rq t $$ [Hrp3] as %wt3 %Hwt3
    · iframe Hrp3; ipureintro; exact ht
    wpx
    by_cases hb : s.currentTerm[sint.nat wk]! > t
    · rw [decide_eq_true (show sint.Z wct > sint.Z wt3 by rw [Hctv, Hwt3]; exact hb)]
      simp only [decide_eq_true hb, Bool.or_true, Bool.not_true, Bool.false_eq_true, if_false] at Ho
      cases Ho
      wpx
      cases factsHas s.msgs { type := go!"grant", src := pe, dst := nd, term := t } <;> wpx
      all_goals
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
    · rw [decide_eq_false (show ¬ sint.Z wct > sint.Z wt3 by rw [Hctv, Hwt3]; exact hb)]
      cases ha : factsHas s.msgs { type := go!"grant", src := pe, dst := nd, term := t }
      · simp only [ha, decide_eq_false hb, Bool.or_false, Bool.not_false, if_true] at Ho
        cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      · simp only [ha, Bool.true_or, Bool.not_true, Bool.false_eq_true, if_false] at Ho
        cases Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  by_cases hha : (kd = go!"append") ∨ (kd = go!"heartbeat")
  · have hc : ((kd == go!"append") || (kd == go!"heartbeat")) = true := by rcases hha with h | h <;> simp [h]
    rw [if_pos hc] at Ho
    rcases hha with h | h
    rw [decide_eq_true h]
    rotate_left
    rw [decide_eq_false (show ¬ kd = go!"append" by rw [h]; decide)]
    wpx
    rw [decide_eq_true h]
    rotate_left
    all_goals
      wpx
      obtain ⟨rs, hrs, Ho⟩ := bind_ok (m := ev.resp_) Ho
      obtain ⟨sc, hsc, Ho⟩ := bind_ok (m := rs.success_) Ho
      wp_apply wp_resp e ev rs $$ [He] as %rp #Hrp
      · iframe He; ipureintro; exact hrs
      wpx
      wp_apply wp_succ rp rs sc $$ [Hrp]
      · iframe Hrp; ipureintro; exact hsc
      wpx
      cases sc
      · simp only [Bool.false_eq_true, if_false] at Ho
        cases Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
      simp only [if_true] at Ho
      obtain ⟨nd, hnd, Ho⟩ := bind_ok (m := ev.node_) Ho
      obtain ⟨a, ha, Ho⟩ := bind_ok Ho
      change s.msgs.foldlM (State.Return_appStep ev nd) false = .ok a at ha
      wpx
      wp_apply wp_node e ev nd $$ [He]
      · iframe He; ipureintro; exact hnd
      wpx
      ihave #HM := HMsgs
      iunfold factsRO at HM
      icases HM with ⟨%gs, #Hgs, #Hrel⟩
      ihave %Hlen := ownSlice_len $$ Hgs
      ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
      have hrqe : ∀ rq, ev.req_ = .ok rq → rq = ev.req := fun rq h => WOps.Event.req__eq h
      have hplb : numOk ev.req.prevLogIndex := hnums.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
      have helb : (ev.req.entries.length : Int) < numBound := by
        have : ev.req.entries.length ≤ ev.weight := by unfold Event.weight Event.size; omega
        omega
      unfold numOk at hplb
      ihave IH : iprop(∃ (iv : w64) (y : G.Fact) (av : Bool),
          "i" ∷ i_ptr ↦ iv ∗ "m" ∷ m_ptr ↦ y ∗ "a" ∷ a_ptr ↦ av ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z g.Msgs'.len ∧
            (s.msgs.take (sint.nat iv)).foldlM (State.Return_appStep ev nd) false = .ok av⌝)
          $$ [i m a]
      · iexists _, _, _
        iframe
        ipureintro
        refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; rfl⟩
      wp_for IH
      wp_if_destruct
      · have Hlt : sint.nat iv < gs.length := by rw [Hlen.1]; word
        have Hlt' : sint.nat iv < s.msgs.length := Hl ▸ Hlt
        have hn1' : sint.nat (iv + W64 1) = sint.nat iv + 1 := by word
        obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat iv]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
        obtain ⟨x, Hx⟩ : ∃ x, s.msgs[sint.nat iv]? = some x := ⟨_, List.getElem?_eq_getElem Hlt'⟩
        ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => factRO (GF := GF) g x) Hy Hx $$ Hrel
        iunfold factRO at Hyx
        icases Hyx with ⟨%Hyr, #-⟩
        obtain ⟨acc', hst, htk⟩ := foldlM_take_step ha Hx Hn.2.2
        obtain ⟨hc1, hc2⟩ := State.Return_appStep_cases hst
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z g.Msgs'.len from ⟨Hn.1, Hif⟩))]
        wp_apply wp_load_slice_index g.Msgs' (sint.Z iv) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
        · isplitr
          · iexact Hgs
          ipureintro; exact Hy
        wpx
        by_cases h1 : x.type = go!"ack"
        · obtain ⟨pe, hpe, hc2a, hc2b, hc2c⟩ := hc2 h1
          rw [decide_eq_true (show y0.Type' = go!"ack" by rw [Hyr.1]; exact h1)]
          wpx
          wp_apply wp_peer e ev pe $$ [He]
          · iframe He; ipureintro; exact hpe
          wpx
          by_cases h2 : x.src = pe
          · rw [decide_eq_true (show y0.Src' = pe by rw [Hyr.2.1]; exact h2)]
            wpx
            by_cases h3 : x.dst = nd
            · obtain ⟨rq, t, hrq, ht, hc3a, hc3b⟩ := hc2c h2 h3
              rw [decide_eq_true (show y0.Dst' = nd by rw [Hyr.2.2.1]; exact h3)]
              wpx
              wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
              · iframe He; ipureintro; exact hrq
              wpx
              wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
              · iframe Hrp; ipureintro; exact ht
              wpx
              by_cases h4 : x.term = t
              · obtain ⟨pl, es, hpl, hes, hr⟩ := hc3b h4
                rw [decide_eq_true (show y0.Term' = wt by rw [sint_eq_iff, Hyr.2.2.2.1, Hwt]; exact h4)]
                wpx
                wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
                · iframe He; ipureintro; exact hrq
                wpx
                wp_apply wp_rpl rp2 rq pl $$ [Hrp2] as %wpl %Hwpl
                · iframe Hrp2; ipureintro; exact hpl
                wpx
                wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
                · iframe He; ipureintro; exact hrq
                wpx
                wp_apply wp_ren rp3 rq es $$ [Hrp3] as %u #Hu
                · iframe Hrp3; ipureintro; exact hes
                ihave %Hul := logRO_len _ _ $$ Hu
                have hpl' : pl = ev.req.prevLogIndex := by rw [WOps.Req.prevLogIndex__eq hpl, hrqe rq hrq]
                have hes' : es = ev.req.entries := by rw [WOps.Req.entries__eq hes, hrqe rq hrq]
                have hsum : sint.Z (wpl + u.len) = pl + es.length := by
                  rw [sint_add (by rw [Hwpl, Hul, hpl', hes']; omega) (by rw [Hwpl, Hul, hpl', hes']; omega), Hwpl, Hul]
                wpx
                by_cases h5 : x.index ≥ pl + es.length
                · rw [decide_eq_true (show sint.Z (wpl + u.len) ≤ sint.Z y0.Index' by rw [hsum, Hyr.2.2.2.2.2.2.2.2.2]; exact h5)]
                  rw [if_pos h5] at hr
                  wpx
                  wp_for_post
                  iframe
                  iexists _, _, _
                  iframe
                  ipureintro
                  refine ⟨by word, by word, ?_⟩
                  rw [hn1', ← hr]; exact htk
                · rw [decide_eq_false (show ¬ sint.Z (wpl + u.len) ≤ sint.Z y0.Index' by rw [hsum, Hyr.2.2.2.2.2.2.2.2.2]; exact h5)]
                  rw [if_neg h5] at hr
                  wpx
                  wp_for_post
                  iframe
                  iexists _, _, _
                  iframe
                  ipureintro
                  refine ⟨by word, by word, ?_⟩
                  rw [hn1', ← hr]; exact htk
              · rw [decide_eq_false (show ¬ y0.Term' = wt by rw [sint_eq_iff, Hyr.2.2.2.1, Hwt]; exact h4)]
                have hr := hc3a h4
                wpx
                wp_for_post
                iframe
                iexists _, _, _
                iframe
                ipureintro
                refine ⟨by word, by word, ?_⟩
                rw [hn1', ← hr]; exact htk
            · rw [decide_eq_false (show ¬ y0.Dst' = nd by rw [Hyr.2.2.1]; exact h3)]
              have hr := hc2b h2 h3
              wpx
              wp_for_post
              iframe
              iexists _, _, _
              iframe
              ipureintro
              refine ⟨by word, by word, ?_⟩
              rw [hn1', ← hr]; exact htk
          · rw [decide_eq_false (show ¬ y0.Src' = pe by rw [Hyr.2.1]; exact h2)]
            have hr := hc2a h2
            wpx
            wp_for_post
            iframe
            iexists _, _, _
            iframe
            ipureintro
            refine ⟨by word, by word, ?_⟩
            rw [hn1', ← hr]; exact htk
        · rw [decide_eq_false (show ¬ y0.Type' = go!"ack" by rw [Hyr.1]; exact h1)]
          have hr := hc1 h1
          wpx
          wp_for_post
          iframe
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [hn1', ← hr]; exact htk
      · have h1 : sint.Z iv = sint.Z g.Msgs'.len := by have := Hn.2.1; omega
        have hnx : sint.nat iv = s.msgs.length := by
          rw [← Hl, Hlen.1, show sint.nat iv = (sint.Z iv).toNat from rfl, h1]
        have hav := Hn.2.2
        rw [hnx, List.take_length, ha] at hav
        cases hav
        wpx
        obtain ⟨k, hk, Ho⟩ := bind_ok (m := s.idx nd) Ho
        wp_apply wp_idx p s nd k $$ [Hs] as %wk %Hwk
        · iframe Hs; ipureintro; exact hk
        obtain ⟨Hwk1, Hwk2⟩ := Hwk
        have Hk0 : 0 ≤ sint.Z wk := by omega
        have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
        subst hkn
        have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
        icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact ⟨Hk0, Hk1⟩) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
        wpx
        wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
        · iexact Hct
        wpx
        icases intsRO_at _ _ wk (by rw [HWf.len_commitIndex]; exact ⟨Hk0, Hk1⟩) $$ HCommitIndex with ⟨%wci, #Hci, %Hciv⟩
        obtain ⟨b, hb, Ho⟩ := bind_ok Ho
        unfold andM at hb
        obtain ⟨c1, hc1, hb⟩ := bind_ok hb
        obtain ⟨rq, hrq, hc1⟩ := bind_ok hc1
        obtain ⟨t, ht, hc1⟩ := bind_ok hc1
        cases hc1
        wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
        · iframe Hrp; ipureintro; exact ht
        wpx
        by_cases hgt : s.currentTerm[sint.nat wk]! > t
        · rw [decide_eq_true (show sint.Z wct > sint.Z wt by rw [Hctv, Hwt]; exact hgt)]
          simp only [decide_eq_true hgt, if_true] at hb
          obtain ⟨rq2, hrq2, hb⟩ := bind_ok (m := ev.req_) hb
          rw [hrq] at hrq2; cases hrq2
          obtain ⟨pl, hpl, hb⟩ := bind_ok (m := rq.prevLogIndex_) hb
          obtain ⟨rq3, hrq3, hb⟩ := bind_ok (m := ev.req_) hb
          rw [hrq] at hrq3; cases hrq3
          obtain ⟨es, hes, hb⟩ := bind_ok (m := rq.entries_) hb
          cases hb
          wpx
          wp_apply wp_load_at g.CommitIndex' wk wci Hk0 $$ [Hci]
          · iexact Hci
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_rpl rp2 rq pl $$ [Hrp2] as %wpl %Hwpl
          · iframe Hrp2; ipureintro; exact hpl
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_ren rp3 rq es $$ [Hrp3] as %u #Hu
          · iframe Hrp3; ipureintro; exact hes
          ihave %Hul := logRO_len _ _ $$ Hu
          have hpl' : pl = ev.req.prevLogIndex := by rw [WOps.Req.prevLogIndex__eq hpl, hrqe rq hrq]
          have hes' : es = ev.req.entries := by rw [WOps.Req.entries__eq hes, hrqe rq hrq]
          have hsum : sint.Z (wpl + u.len) = pl + es.length := by
            rw [sint_add (by rw [Hwpl, Hul, hpl', hes']; omega) (by rw [Hwpl, Hul, hpl', hes']; omega), Hwpl, Hul]
          wpx
          by_cases hge : s.commitIndex[sint.nat wk]! ≥ pl + es.length
          · rw [decide_eq_true (show sint.Z (wpl + u.len) ≤ sint.Z wci by rw [hsum, Hciv]; exact hge)]
            rw [decide_eq_true hge] at Ho
            wpx
            cases a
            · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
              cases Ho
              wpx
              wp_apply wp_clone p s $$ [Hs] as %q Hq
              · iexact Hs
              wpx
              iapply HΦ; iunfold succOwn; isplitr
              · ipureintro; rfl
              iexact Hq
            · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
              cases Ho
              wpx
              wp_apply wp_clone p s $$ [Hs] as %q Hq
              · iexact Hs
              wpx
              iapply HΦ; iunfold succOwn; isplitr
              · ipureintro; rfl
              iexact Hq
          · rw [decide_eq_false (show ¬ sint.Z (wpl + u.len) ≤ sint.Z wci by rw [hsum, Hciv]; exact hge)]
            rw [decide_eq_false hge] at Ho
            wpx
            cases a
            · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
              cases Ho
              wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
            · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
              cases Ho
              wpx
              wp_apply wp_clone p s $$ [Hs] as %q Hq
              · iexact Hs
              wpx
              iapply HΦ; iunfold succOwn; isplitr
              · ipureintro; rfl
              iexact Hq
        · rw [decide_eq_false (show ¬ sint.Z wct > sint.Z wt by rw [Hctv, Hwt]; exact hgt)]
          simp only [decide_eq_false hgt, Bool.false_eq_true, if_false] at hb
          cases hb
          wpx
          cases a
          · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
            cases Ho
            wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
          · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
            cases Ho
            wpx
            wp_apply wp_clone p s $$ [Hs] as %q Hq
            · iexact Hs
            wpx
            iapply HΦ; iunfold succOwn; isplitr
            · ipureintro; rfl
            iexact Hq
  have hc : ((kd == go!"append") || (kd == go!"heartbeat")) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => hha (.inl h), fun h => hha (.inr h)⟩
  rw [if_neg (by simp [hc])] at Ho
  rw [decide_eq_false (fun h => hha (.inl h))]
  wpx
  rw [decide_eq_false (fun h => hha (.inr h))]
  wpx
  wp_if_destruct
  · -- snapshot
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨rs, hrs, Ho⟩ := bind_ok (m := ev.resp_) Ho
    obtain ⟨sc, hsc, Ho⟩ := bind_ok (m := rs.success_) Ho
    wpx
    wp_apply wp_resp e ev rs $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrs
    wpx
    wp_apply wp_succ rp rs sc $$ [Hrp]
    · iframe Hrp; ipureintro; exact hsc
    wpx
    cases sc
    · simp only [Bool.false_eq_true, if_false] at Ho
      cases Ho
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
    simp only [if_true] at Ho
    obtain ⟨nd, hnd, Ho⟩ := bind_ok (m := ev.node_) Ho
    obtain ⟨a, ha, Ho⟩ := bind_ok Ho
    change s.msgs.foldlM (State.Return_snapStep ev nd) false = .ok a at ha
    wpx
    wp_apply wp_node e ev nd $$ [He]
    · iframe He; ipureintro; exact hnd
    wpx
    ihave #HM := HMsgs
    iunfold factsRO at HM
    icases HM with ⟨%gs, #Hgs, #Hrel⟩
    ihave %Hlen := ownSlice_len $$ Hgs
    ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
    have hrqe : ∀ rq, ev.req_ = .ok rq → rq = ev.req := fun rq h => WOps.Event.req__eq h
    have hplb : numOk ev.req.prevLogIndex := hnums.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
    have helb : (ev.req.entries.length : Int) < numBound := by
      have : ev.req.entries.length ≤ ev.weight := by unfold Event.weight Event.size; omega
      omega
    unfold numOk at hplb
    ihave IH : iprop(∃ (iv : w64) (y : G.Fact) (av : Bool),
        "i" ∷ i_ptr ↦ iv ∗ "m" ∷ m_ptr ↦ y ∗ "a" ∷ a_ptr ↦ av ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z g.Msgs'.len ∧
          (s.msgs.take (sint.nat iv)).foldlM (State.Return_snapStep ev nd) false = .ok av⌝)
        $$ [i m a]
    · iexists _, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; rfl⟩
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.nat iv < gs.length := by rw [Hlen.1]; word
      have Hlt' : sint.nat iv < s.msgs.length := Hl ▸ Hlt
      have hn1' : sint.nat (iv + W64 1) = sint.nat iv + 1 := by word
      obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat iv]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
      obtain ⟨x, Hx⟩ : ∃ x, s.msgs[sint.nat iv]? = some x := ⟨_, List.getElem?_eq_getElem Hlt'⟩
      ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => factRO (GF := GF) g x) Hy Hx $$ Hrel
      iunfold factRO at Hyx
      icases Hyx with ⟨%Hyr, #-⟩
      obtain ⟨acc', hst, htk⟩ := foldlM_take_step ha Hx Hn.2.2
      obtain ⟨hc1, hc2⟩ := State.Return_snapStep_cases hst
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z g.Msgs'.len from ⟨Hn.1, Hif⟩))]
      wp_apply wp_load_slice_index g.Msgs' (sint.Z iv) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
      · isplitr
        · iexact Hgs
        ipureintro; exact Hy
      wpx
      by_cases h1 : x.type = go!"ack"
      · obtain ⟨pe, hpe, hc2a, hc2b, hc2c⟩ := hc2 h1
        rw [decide_eq_true (show y0.Type' = go!"ack" by rw [Hyr.1]; exact h1)]
        wpx
        wp_apply wp_peer e ev pe $$ [He]
        · iframe He; ipureintro; exact hpe
        wpx
        by_cases h2 : x.src = pe
        · rw [decide_eq_true (show y0.Src' = pe by rw [Hyr.2.1]; exact h2)]
          wpx
          by_cases h3 : x.dst = nd
          · obtain ⟨rq, t, hrq, ht, hc3a, hc3b⟩ := hc2c h2 h3
            rw [decide_eq_true (show y0.Dst' = nd by rw [Hyr.2.2.1]; exact h3)]
            wpx
            wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
            · iframe He; ipureintro; exact hrq
            wpx
            wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
            · iframe Hrp; ipureintro; exact ht
            wpx
            by_cases h4 : x.term = t
            · obtain ⟨ix, hix, hr⟩ := hc3b h4
              rw [decide_eq_true (show y0.Term' = wt by rw [sint_eq_iff, Hyr.2.2.2.1, Hwt]; exact h4)]
              wpx
              wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
              · iframe He; ipureintro; exact hrq
              wpx
              wp_apply wp_ri rp2 rq ix $$ [Hrp2] as %wix %Hwix
              · iframe Hrp2; ipureintro; exact hix
              wpx
              by_cases h5 : x.index ≥ ix
              · rw [decide_eq_true (show sint.Z wix ≤ sint.Z y0.Index' by rw [Hwix, Hyr.2.2.2.2.2.2.2.2.2]; exact h5)]
                rw [if_pos h5] at hr
                wpx
                wp_for_post
                iframe
                iexists _, _, _
                iframe
                ipureintro
                refine ⟨by word, by word, ?_⟩
                rw [hn1', ← hr]; exact htk
              · rw [decide_eq_false (show ¬ sint.Z wix ≤ sint.Z y0.Index' by rw [Hwix, Hyr.2.2.2.2.2.2.2.2.2]; exact h5)]
                rw [if_neg h5] at hr
                wpx
                wp_for_post
                iframe
                iexists _, _, _
                iframe
                ipureintro
                refine ⟨by word, by word, ?_⟩
                rw [hn1', ← hr]; exact htk
            · rw [decide_eq_false (show ¬ y0.Term' = wt by rw [sint_eq_iff, Hyr.2.2.2.1, Hwt]; exact h4)]
              have hr := hc3a h4
              wpx
              wp_for_post
              iframe
              iexists _, _, _
              iframe
              ipureintro
              refine ⟨by word, by word, ?_⟩
              rw [hn1', ← hr]; exact htk
          · rw [decide_eq_false (show ¬ y0.Dst' = nd by rw [Hyr.2.2.1]; exact h3)]
            have hr := hc2b h2 h3
            wpx
            wp_for_post
            iframe
            iexists _, _, _
            iframe
            ipureintro
            refine ⟨by word, by word, ?_⟩
            rw [hn1', ← hr]; exact htk
        · rw [decide_eq_false (show ¬ y0.Src' = pe by rw [Hyr.2.1]; exact h2)]
          have hr := hc2a h2
          wpx
          wp_for_post
          iframe
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [hn1', ← hr]; exact htk
      · rw [decide_eq_false (show ¬ y0.Type' = go!"ack" by rw [Hyr.1]; exact h1)]
        have hr := hc1 h1
        wpx
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [hn1', ← hr]; exact htk
    · have h1 : sint.Z iv = sint.Z g.Msgs'.len := by have := Hn.2.1; omega
      have hnx : sint.nat iv = s.msgs.length := by
        rw [← Hl, Hlen.1, show sint.nat iv = (sint.Z iv).toNat from rfl, h1]
      have hav := Hn.2.2
      rw [hnx, List.take_length, ha] at hav
      cases hav
      wpx
      obtain ⟨k, hk, Ho⟩ := bind_ok (m := s.idx nd) Ho
      wp_apply wp_idx p s nd k $$ [Hs] as %wk %Hwk
      · iframe Hs; ipureintro; exact hk
      obtain ⟨Hwk1, Hwk2⟩ := Hwk
      have Hk0 : 0 ≤ sint.Z wk := by omega
      have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
      subst hkn
      have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
      icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact ⟨Hk0, Hk1⟩) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
      wpx
      wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
      · iexact Hct
      wpx
      obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rq.term_) Ho
      wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
      · iframe Hrp; ipureintro; exact ht
      wpx
      by_cases hgt : s.currentTerm[sint.nat wk]! > t
      · rw [decide_eq_true (show sint.Z wct > sint.Z wt by rw [Hctv, Hwt]; exact hgt)]
        simp only [decide_eq_true hgt] at Ho
        wpx
        cases a
        · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
          cases Ho
          wpx
          wp_apply wp_clone p s $$ [Hs] as %q Hq
          · iexact Hs
          wpx
          iapply HΦ; iunfold succOwn; isplitr
          · ipureintro; rfl
          iexact Hq
        · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
          cases Ho
          wpx
          wp_apply wp_clone p s $$ [Hs] as %q Hq
          · iexact Hs
          wpx
          iapply HΦ; iunfold succOwn; isplitr
          · ipureintro; rfl
          iexact Hq
      · rw [decide_eq_false (show ¬ sint.Z wct > sint.Z wt by rw [Hctv, Hwt]; exact hgt)]
        simp only [decide_eq_false hgt] at Ho
        wpx
        cases a
        · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
          cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        · simp only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at Ho
          cases Ho
          wpx
          wp_apply wp_clone p s $$ [Hs] as %q Hq
          · iexact Hs
          wpx
          iapply HΦ; iunfold succOwn; isplitr
          · ipureintro; rfl
          iexact Hq
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  by_cases hpt : (kd = go!"prevote") ∨ (kd = go!"timeoutnow")
  · have hc2 : ((kd == go!"prevote") || (kd == go!"timeoutnow")) = true := by rcases hpt with h | h <;> simp [h]
    rw [if_pos hc2] at Ho; cases Ho
    rcases hpt with h | h
    rw [decide_eq_true h]
    rotate_left
    rw [decide_eq_false (show ¬ kd = go!"prevote" by rw [h]; decide)]
    wpx
    rw [decide_eq_true h]
    rotate_left
    all_goals
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
  · have hc2 : ((kd == go!"prevote") || (kd == go!"timeoutnow")) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => hpt (.inl h), fun h => hpt (.inr h)⟩
    rw [if_neg (by simp [hc2])] at Ho; cases Ho
    rw [decide_eq_false (fun h => hpt (.inl h))]
    wpx
    rw [decide_eq_false (fun h => hpt (.inr h))]
    wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial
