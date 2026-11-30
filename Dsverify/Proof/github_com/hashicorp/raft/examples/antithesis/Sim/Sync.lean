/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): `Sim` follows the protocol's growth (helper se, 2026-11-30)

The invariant's copy `σ` of raft's protocol state moves only by the σ link (`Proto/Defs.lean`'s
`LinkSync`, `LinkMade`, over `gprot.psLb`): to a later state seen from a lower bound (`GrowsH`), every
server kept (`NodeKeeps`: its log, the leader logs it leads, its vote term, its term within its stores'),
or, at node `i`'s write commit, with `i`'s step made (`MadeOk`). This file proves the two laws:
`sim_sync` (`Sim` survives such a growth) and `sim_madeH` (helper sc's `sim_made`, over `GrowsH` and
`NodeKeeps` in place of `Grows` and the other servers' states unchanged: helper gl's restatement).

What `Sim` reads of `σ` is history (facts, leaders, votes, leader logs, recorded commits, `C`), which
`GrowsH` keeps, and per server its log, term and vote term bounds and durable prefix: the log and the
own leader logs are kept, the bounds stay within the stores' (`NodeKeeps`), the durable prefix only
grows (`commitOk`, `srvLen` are lower bounds). Two reads are not monotone and need the invariant:
a vote of `votes` that is only announced (`σ.votes j T = none`) stays unrecorded, since a vote of `T`
needs `T ≤` the server's vote term (`IVotes`), which is kept, below the announced `T` (`AnnCut`'s
third clause); and an announced truncation's cut stays past the durable prefix, its precondition being
history at the server's term, which the bounds pin (`AnnCut.growsH`). Defs tier (pure lemmas).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Logs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-! ## History seen from a lower bound -/

/-- A valid AppendEntries stays valid as the history grows (`proto.AEok_grows`, over `GrowsH`). -/
theorem AEok_growsH {σ σ' : PState} {T prev pt : Nat} {ents : RLog} {lci : Nat} (hg : GrowsH σ σ')
    (hae : AEok σ T prev pt ents lci) : AEok σ' T prev pt ents lci := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -, -, g14⟩ := hg
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hae
  have hp := (g4 T).1
  obtain ⟨X, hX⟩ := hp
  refine ⟨?_, ?_, a3, ?_, ?_, ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp a1
    rw [g3 T ℓ hℓ]; simp
  · rw [← hX]; simp; omega
  · intro h1; rw [← hX, termAt_append_left _ _ _ (by omega)]; exact a4 h1
  · rw [← hX, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    exact a5
  · rcases a6 with a6 | ⟨⟨T', k', p', b1, b2, b3, b4⟩, T'', k'', c1, c2, c3⟩
    · exact Or.inl a6
    · refine Or.inr ⟨⟨T', k', p', b1, b2, g8 T' k' p' b3, ?_⟩, T'', k'', c1, c2, g14 _ _ c3⟩
      exact agree_prefix_left (agree_prefix_right b4 (g4 T').1) ⟨X, hX⟩

/-- A fact true of the protocol stays true as its history grows. -/
theorem FactOk_growsH {σ σ' : PState} (hG : GrowsH σ σ') {m : Fact} (h : FactOk σ m) : FactOk σ' m := by
  have hG' := hG
  obtain ⟨hsrv, -, hlead, -, -, hvote, hack, -⟩ := hG'
  rcases h with ⟨src, dst, T, prev, pt, ents, lci, rfl, hl, hd, hae⟩ | ⟨c, T, li, lt, rfl, hc⟩ |
    ⟨j, c, T, rfl, L, b, hv⟩ | ⟨j, ℓ, T, k, rfl, hl, ha⟩ | ⟨i, j, rfl, hj, T, hl⟩ | ⟨c, T, li, lt, rfl, hc⟩ |
    ⟨j, c, T, rfl, hj, hc⟩
  · exact Or.inl ⟨src, dst, T, prev, pt, ents, lci, rfl, hlead _ _ hl, hsrv ▸ hd, AEok_growsH hG hae⟩
  · exact Or.inr (Or.inl ⟨c, T, li, lt, rfl, hsrv ▸ hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, c, T, rfl, L, b, hvote _ _ _ hv⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, ℓ, T, k, rfl, hlead _ _ hl, hack _ _ _ ha⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, hsrv ▸ hj, T, hlead _ _ hl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, T, li, lt, rfl, hsrv ▸ hc⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, c, T, rfl, hsrv ▸ hj, hsrv ▸ hc⟩)))))

/-- A truncation's precondition survives the growth that keeps the server's log and term. -/
theorem truncatePre_growsH {σ σ' : PState} {j : SID} {prev pt : Nat} {ents : RLog} {lci k : Nat}
    (hG : GrowsH σ σ') (hlog : σ'.log j = σ.log j) (ht : σ'.term j = σ.term j)
    (h : truncatePre σ j prev pt ents lci k) : truncatePre σ' j prev pt ents lci k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [hG.1]; exact h1, by rw [ht]; exact AEok_growsH hG h2, by rw [hlog]; exact h3,
    by rw [hlog]; exact h4, h5, by rw [hlog]; exact h6, by rw [hlog]; exact h7⟩

/-- **The cut of an announced write survives the growth that keeps the server** (its log kept, its term
within its stores'): a truncation's server stays at its stores' term (its term only grows, and was
the stores'), so its precondition, history at that term, holds. -/
theorem AnnCut.growsH {σ σ' : PState} {j : SID} {v : NodeV} (h : AnnCut σ j v) (hG : GrowsH σ σ')
    (hj : j ∈ σ.srvs) (hlog : σ'.log j = σ.log j) (ht : σ'.term j ≤ v.dur.term) : AnnCut σ' j v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun mn mx e => ?_, h3⟩
  obtain ⟨ht0, prev, pt, ents, lci, k, hmn, htp⟩ := h2 mn mx e
  have hge : σ.term j ≤ σ'.term j := hG.2.2.2.2.2.2.2.2.2.1 j hj
  have hte : σ'.term j = σ.term j := by omega
  exact ⟨by omega, prev, pt, ents, lci, k, hmn, truncatePre_growsH hG hlog hte htp⟩

/-- **`SimC` follows the growth** that keeps every server's log and term within its stores'. -/
theorem SimC.growsH {S : State} {σ σ' : PState} {V : SID → NodeV} (h : SimC S σ V) (hG : GrowsH σ σ')
    (hk : ∀ j ∈ σ.srvs, σ'.log j = σ.log j ∧ σ'.term j ≤ (V j).dur.term) : SimC S σ' V where
  commitOk := by
    intro j hj k hk'
    rw [hG.1] at hj
    obtain ⟨c, h1, h2, h3⟩ := h.commitOk j hj k hk'
    exact ⟨c, h1, h2, Nat.le_trans h3 (hG.2.2.2.2.2.2.2.2.2.2.1 j hj)⟩
  annCut := by
    intro j hj
    rw [hG.1] at hj
    exact (h.annCut j hj).growsH hG hj (hk j hj).1 (hk j hj).2
  ledHas := h.ledHas
  confLen := h.confLen
  flightOk := fun j hj => h.flightOk j (by rw [hG.1] at hj; exact hj)
  cidxRec := h.cidxRec
  curTerm := fun j hj => h.curTerm j (by rw [hG.1] at hj; exact hj)

/-! ## `sim_sync` -/

/-- **`sim_sync.law` holds.** -/
theorem sim_sync : sim_sync.law := by
  intro cfg S σ σ' V hS hP' hG hk
  have hG' := hG
  obtain ⟨hsrv, -, hlead, hllg, -, hvote, -, hcom, hC, -, hdurg, -⟩ := hG'
  have hvsub : ∀ T, σ.llog T <+: σ'.llog T := fun T => (hllg T).1
  -- a leader of `σ'` is a server, so its own leader logs are kept
  have hll : ∀ T ℓ, σ.leader T = some ℓ → σ'.llog T = σ.llog T := by
    intro T ℓ hl
    have hs : ℓ ∈ σ.srvs := by rw [← hsrv]; exact (hP'.2.1.1 T ℓ (hlead _ _ hl)).1
    exact (hk ℓ hs).2.1 T hl
  have hLA : ∀ j, LeadApp σ j (V j) → LeadApp σ' j (V j) := by
    intro j ⟨es, ha, hes, hl, hd, hest⟩
    exact ⟨es, ha, hes, hlead _ _ hl, by rw [hd, hll _ _ hl], hest⟩
  refine {
    cfg := by rw [hsrv]; exact hS.cfg
    nodes := fun j hj => hS.nodes j (hsrv ▸ hj)
    log := ?_
    term := ?_
    facts := fun m hm => FactOk_growsH hG (hS.facts m hm)
    leaders := ?_
    votes := ?_
    ledLog := ?_
    chain := ?_
    termLen := ?_
    viol := hS.viol
    leaderOk := ?_
    srvLen := ?_
    voteRec := fun j hj => hS.voteRec j (hsrv ▸ hj)
    tn := hS.tn
    logs := ?_
    com := hS.com.growsH hG (fun j hj => ⟨(hk j hj).1, (hk j hj).2.2.1⟩)
    own := fun j hj => hS.own j (hsrv ▸ hj) }
  · intro j hj
    rw [hsrv] at hj
    show (σ'.srv j).log = _
    exact (hk j hj).1.trans (hS.log j hj)
  · intro j hj
    rw [hsrv] at hj
    exact ⟨(hk j hj).2.2.1, (hk j hj).2.2.2.1⟩
  · intro l hl
    obtain ⟨ℓ, T, h1, h2⟩ := hS.leaders l hl
    exact ⟨ℓ, T, h1, hlead _ _ h2⟩
  · intro v hv
    obtain ⟨j, c, T, h1, h2⟩ := hS.votes v hv
    refine ⟨j, c, T, h1, ?_⟩
    rcases h2 with ⟨L, b, h⟩ | ⟨ha, hc, hn⟩
    · exact Or.inl ⟨L, b, hvote _ _ _ h⟩
    · refine Or.inr ⟨ha, hc, ?_⟩
      cases hx : σ'.votes j T with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨c', L, b⟩ := x
        obtain ⟨hjs, _, hTle, _⟩ := hP'.2.2.2.2.1.1 j T c' L b hx
        rw [hsrv] at hjs
        have hve := (hk j hjs).2.2.2.2
        have hvd := (hS.term j hjs).2
        have hlt := (hS.com.annCut j hjs).2.2 T ha
        omega
  · intro p hp
    obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp
    refine ⟨ℓ, T, h1, hlead _ _ h2, ?_⟩
    rw [hll _ _ h2]
    rcases h3 with h3 | ⟨f, es, ha, hla, ht, he⟩
    · exact Or.inl h3
    · exact Or.inr ⟨f, es, ha, hLA ℓ hla, ht, he⟩
  · obtain ⟨L, h1, h2⟩ := hS.chain
    exact ⟨L, h1, h2.trans hC⟩
  · intro x hx
    obtain ⟨h1, T0, k', p, h2, h3, h4⟩ := hS.termLen x hx
    exact ⟨h1, T0, k', p, h2, h3, hcom _ _ _ h4⟩
  · intro j hj hrole
    rw [hsrv] at hj
    obtain ⟨h1, h2, h3⟩ := hS.leaderOk j hj hrole
    exact ⟨h1, hlead _ _ h2, by rw [hll _ _ h2]; exact h3⟩
  · intro j hj k hk'
    rw [hsrv] at hj
    obtain ⟨n, h1, h2, h3⟩ := hS.srvLen j hj k hk'
    exact ⟨n, h1, h2, Nat.le_trans h3 (hdurg j hj)⟩
  · exact {
      lm := by
        intro j hj
        rw [hsrv] at hj
        rcases hS.logs.lm j hj with h | h
        · exact Or.inl (LMok_mono hvsub h)
        · exact Or.inr (hLA j h)
      annLead := by
        intro j hj hrole w' hw'
        rw [hsrv] at hj
        obtain ⟨a, b⟩ := hS.logs.annLead j hj hrole w' hw'
        exact ⟨a, fun f es e => hLA j (b f es e)⟩
      ledAnn := by
        intro ℓ hℓ f es hw' hl p hp hp1
        rw [hsrv] at hℓ
        obtain ⟨ℓ', T, e1, e2, _⟩ := hS.ledLog p hp
        rw [hp1] at e1
        have eT : (V ℓ).dur.term = T := by exact_mod_cast e1
        rw [eT] at hl ⊢
        rw [hlead _ _ e2] at hl
        have := Option.some.inj hl
        subst this
        rw [hll _ _ e2]
        rw [← eT] at e2 ⊢
        exact hS.logs.ledAnn ℓ' hℓ f es hw' e2 p hp hp1
      ledSorted := hS.logs.ledSorted }

/-! ## `sim_madeH` (helper sc's `sim_made`, over the growth seen from a lower bound) -/

/-- **`sim_madeH.law` holds.** -/
theorem sim_madeH : sim_madeH.law := by
  intro cfg S σ σ' V i w hS hP' hi hann hG hM hoth
  obtain ⟨hlog', hterm', hvterm', hllog, hvotes', hvt⟩ := hM
  have hG' := hG
  obtain ⟨hsrv, -, hlead, hllg, -, hvote, -, hcom, hC, -, hdurg, -⟩ := hG'
  have hi' : i ∈ σ'.srvs := hsrv ▸ hi
  have hcurw : (V i).cur = w.apply (V i).dur := by unfold NodeV.cur Dur.after; rw [hann]
  have hll_other : ∀ T ℓ, σ.leader T = some ℓ → ℓ ≠ i → σ'.llog T = σ.llog T := by
    intro T ℓ hl hne
    rcases hllog T with h | ⟨h1, _⟩
    · exact h
    · rw [hl] at h1; exact absurd (Option.some.inj h1) hne
  have hLA : ∀ j, j ≠ i → LeadApp σ j (V j) → LeadApp σ' j (V j) := by
    intro j hj ⟨es, ha, hes, hl, hd, hest⟩
    exact ⟨es, ha, hes, hlead _ _ hl, by rw [hd, hll_other _ _ hl hj], hest⟩
  have hLAi : LeadApp σ i (V i) → σ'.llog (V i).dur.term = (w.apply (V i).dur).log := by
    intro hl
    apply leadApp_made hP' hi' hl hann hlog'
    rcases hllog (V i).dur.term with h | ⟨_, _, f, es, he, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨f, es, he, h⟩
  have hvsub : ∀ T, σ.llog T <+: σ'.llog T := fun T => (hllg T).1
  refine {
    cfg := by rw [hsrv]; exact hS.cfg
    nodes := ?_
    log := ?_
    term := ?_
    facts := fun m hm => FactOk_growsH hG (hS.facts m hm)
    leaders := ?_
    votes := ?_
    ledLog := ?_
    chain := ?_
    termLen := ?_
    viol := hS.viol
    leaderOk := ?_
    srvLen := ?_
    voteRec := ?_
    tn := hS.tn
    logs := ?_
    com := ?_
    own := OwnOk.views (V := V) (fun j hj => hS.own j (hsrv ▸ hj)) (by unfold madeV; exact upd_xt V i _ rfl rfl) }
  · intro j hj
    rw [hsrv] at hj
    obtain ⟨k, hN⟩ := hS.nodes j hj
    refine ⟨k, ?_⟩
    by_cases hji : j = i
    · subst hji
      obtain ⟨a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
      rw [madeV_self]
      exact ⟨a1, Or.inr rfl, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    · rw [madeV_ne _ hji]; exact hN
  · intro j hj
    rw [hsrv] at hj
    by_cases hji : j = i
    · subst hji; rw [madeV_self, hlog', hcurw]
    · rw [madeV_ne _ hji]
      show (σ'.srv j).log = _
      exact (hoth j hj hji).1.trans (hS.log j hj)
  · intro j hj
    rw [hsrv] at hj
    by_cases hji : j = i
    · subst hji; rw [madeV_self, hcurw]; exact ⟨hterm', hvterm'⟩
    · rw [madeV_ne _ hji]
      exact ⟨(hoth j hj hji).2.2.1, (hoth j hj hji).2.2.2.1⟩
  · intro l hl
    obtain ⟨ℓ, T, h1, h2⟩ := hS.leaders l hl
    exact ⟨ℓ, T, h1, hlead _ _ h2⟩
  · intro v hv
    obtain ⟨j, c, T, h1, h2⟩ := hS.votes v hv
    refine ⟨j, c, T, h1, ?_⟩
    rcases h2 with ⟨L, b, h⟩ | ⟨ha, hc, hn⟩
    · exact Or.inl ⟨L, b, hvote _ _ _ h⟩
    · by_cases hji : j = i
      · subst hji
        rw [hann] at ha
        cases ha
        obtain ⟨L, b, h⟩ := hvt T rfl
        rw [hc] at h
        exact Or.inl ⟨L, b, h⟩
      · rw [madeV_ne _ hji]
        exact Or.inr ⟨ha, hc, hvotes' j T hji hn⟩
  · intro p hp
    obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp
    refine ⟨ℓ, T, h1, hlead _ _ h2, ?_⟩
    by_cases hli : ℓ = i
    · subst hli
      left
      rcases h3 with h3 | ⟨f, es, ha, hla, ht, he⟩
      · rcases hllog T with h | ⟨_, hT, f, es, hw, h⟩
        · rw [h]; exact h3
        · subst hT
          rw [hw] at hann
          have := hS.logs.ledAnn ℓ hi f es hann h2 p hp h1
          rw [h, this]
      · rw [← ht, hLAi hla, he, ← ht]
        obtain ⟨es', ha', _, _, hd, _⟩ := hla
        rw [ha] at ha'
        simp only [Option.some.injEq, Write.store.injEq] at ha'
        obtain ⟨rfl, rfl⟩ := ha'
        rw [hann] at ha
        simp only [Option.some.injEq] at ha
        subst ha
        simp only [Write.apply, Nat.add_sub_cancel, List.take_length, hd]
    · rw [madeV_ne _ hli, hll_other _ _ h2 hli]
      rcases h3 with h3 | ⟨f, es, ha, hla, ht, he⟩
      · exact Or.inl h3
      · exact Or.inr ⟨f, es, ha, hLA ℓ hli hla, ht, he⟩
  · obtain ⟨L, h1, h2⟩ := hS.chain
    exact ⟨L, h1, h2.trans hC⟩
  · intro x hx
    obtain ⟨h1, T0, k', p, h2, h3, h4⟩ := hS.termLen x hx
    exact ⟨h1, T0, k', p, h2, h3, hcom _ _ _ h4⟩
  · intro j hj hrole
    rw [hsrv] at hj
    rw [madeV_role] at hrole
    obtain ⟨h1, h2, h3⟩ := hS.leaderOk j hj hrole
    rw [madeV_cur]
    refine ⟨h1, hlead _ _ h2, ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [madeV_self]
      show (V j).cur.log = _
      rw [hcurw]
      rw [hcurw] at h2 h3
      obtain ⟨hdel, hst⟩ := hS.logs.annLead j hj hrole w hann
      cases w with
      | store f es => exact (hLAi (hst f es rfl)).symm
      | del mn mx => exact absurd rfl (hdel mn mx)
      | term t =>
        show (V j).dur.log = σ'.llog t
        rcases hllog t with h | ⟨_, _, f, es, hw, _⟩
        · rw [h]; exact h3
        · cases hw
      | vterm t =>
        show (V j).dur.log = σ'.llog (V j).dur.term
        rcases hllog (V j).dur.term with h | ⟨_, _, f, es, hw, _⟩
        · rw [h]; exact h3
        · cases hw
      | vcand c =>
        show (V j).dur.log = σ'.llog (V j).dur.term
        rcases hllog (V j).dur.term with h | ⟨_, _, f, es, hw, _⟩
        · rw [h]; exact h3
        · cases hw
    · rw [madeV_ne _ hji, hll_other _ _ h2 hji]; exact h3
  · intro j hj k hk
    rw [hsrv] at hj
    obtain ⟨n, h1, h2, h3⟩ := hS.srvLen j hj k hk
    exact ⟨n, h1, h2, Nat.le_trans h3 (hdurg j hj)⟩
  · intro j hj
    rw [hsrv] at hj
    rw [madeV_cur]; exact hS.voteRec j hj
  · exact {
      lm := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          left
          rw [madeV_cur, hcurw, ← hlog']
          exact (hP'.2.2.1.1 j hj).1
        · rw [hsrv] at hj
          rw [madeV_ne _ hji]
          rcases hS.logs.lm j hj with h | h
          · exact Or.inl (LMok_mono hvsub h)
          · exact Or.inr (hLA j hji h)
      annLead := by
        intro j hj hrole w' hw'
        rw [hsrv] at hj
        by_cases hji : j = i
        · subst hji; rw [madeV_self] at hw'; cases hw'
        · rw [madeV_ne _ hji] at hrole hw' ⊢
          obtain ⟨a, b⟩ := hS.logs.annLead j hj hrole w' hw'
          exact ⟨a, fun f es e => hLA j hji (b f es e)⟩
      ledAnn := by
        intro ℓ hℓ f es hw' hl p hp hp1
        rw [hsrv] at hℓ
        by_cases hli : ℓ = i
        · subst hli; rw [madeV_self] at hw'; cases hw'
        · rw [madeV_ne _ hli] at hw' hl hp1 ⊢
          obtain ⟨ℓ', T, e1, e2, _⟩ := hS.ledLog p hp
          rw [hp1] at e1
          have eT : (V ℓ).dur.term = T := by exact_mod_cast e1
          rw [eT] at hl ⊢
          rw [hlead _ _ e2] at hl
          have := Option.some.inj hl
          subst this
          rw [hll_other _ _ e2 hli]
          rw [← eT] at e2 ⊢
          exact hS.logs.ledAnn ℓ' hℓ f es hw' e2 p hp hp1
      ledSorted := hS.logs.ledSorted }
  · exact {
      commitOk := by
        intro j hj k hk
        rw [hsrv] at hj
        obtain ⟨c, h1, h2, h3⟩ := hS.com.commitOk j hj k hk
        exact ⟨c, h1, h2, Nat.le_trans h3 (hdurg j hj)⟩
      annCut := by
        intro j hj
        rw [hsrv] at hj
        by_cases hji : j = i
        · subst hji; rw [madeV_self]; exact AnnCut.none rfl
        · rw [madeV_ne _ hji]
          exact (hS.com.annCut j hj).growsH hG hj (hoth j hj hji).1 (hoth j hj hji).2.2.1
      ledHas := hS.com.ledHas
      confLen := hS.com.confLen
      flightOk := by
        intro j hj m hm
        rw [hsrv] at hj
        rw [madeV_cur]
        have hm' : (V j).flight = some m := by
          by_cases hji : j = i
          · subst hji; rw [madeV_self] at hm; exact hm
          · rw [madeV_ne _ hji] at hm; exact hm
        exact hS.com.flightOk j hj m hm'
      cidxRec := hS.com.cidxRec
      curTerm := by
        intro j hj
        rw [hsrv] at hj
        by_cases hji : j = i
        · subst hji; rw [madeV_self]; exact Nat.le_refl _
        · rw [madeV_ne _ hji]; exact hS.com.curTerm j hj }

end HraftSim
end EtcdGrove
end Perennial
