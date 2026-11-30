/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): `binding.go`'s helpers within budget
(pure, namespace `WOps`): `Pre`/`Remember`, `RestartAs`, the witnesses' loop, `LateCommit`,
`commitMove`, `confirmAck`, `SeeCommit`, `Machine`, the facts built from a request.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Raft

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {b : Nat} {s : State}

/-! ## Announced writes -/

/-- An announced write's parts but its facts (`Undo.Within` without `msgs`, `votes`). -/
def PreOk (b : Nat) (u : Undo) : Prop :=
  numIn b u.term ∧ numIn b u.voteTerm ∧ numIn b u.keep ∧ numIn b u.confirmed.term ∧
  numIn b u.confirmed.index ∧ numIn b u.base ∧ logWithin b u.suffix ∧ logWithin b u.snap ∧
  u.keep.toNat + u.suffix.length ≤ b

theorem PreOk.mono {b b' : Nat} (hb : b ≤ b') {u : Undo} (h : PreOk b u) : PreOk b' u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1.mono hb, h2.mono hb, h3.mono hb, h4.mono hb, h5.mono hb, h6.mono hb, h7.mono hb,
    h8.mono hb, by omega⟩

theorem pre_ok (hs : s.Within b) (k : Nat) : PreOk b (s.pre k) := by
  unfold State.pre PreOk
  exact ⟨ct_in hs k, vt_in hs k, length_in (log_in hs k), (conf_in hs k).1, (conf_in hs k).2,
    base_in hs k, logWithin_nil b, snap_in hs k, by have := (log_in hs k).1; simp only [List.length_nil, Int.toNat_natCast]; omega⟩

theorem remember_within {B : Nat} {ns : State} {k : Nat} {pre : Undo} (hs : s.Within b)
    (hns : ns.Within B) (hb : b ≤ B) (hp : PreOk B pre) : (s.remember ns k pre).Within B := by
  unfold State.remember
  dsimp only
  within_parts hns
  refine setAt_P (fun o ho u hu => ((hs.undo o ho u hu).mono hb)) ?_
  intro u hu
  cases hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Nat.le_trans (factsMinus_length _ _) hns.msgs_len, factsMinus_P hns.msgs,
    Nat.le_trans (votesMinus_length _ _) hns.votes_len, votesMinus_P hns.votes⟩

/-! ## The witnesses' loop -/

theorem foldlM_witnesses {P : State → Prop} (k : Nat) (what : String) (ok : Fact → EvalM Bool)
    (step : Fact → EvalM (Option State)) (l : List Fact)
    (hstep : ∀ m ∈ l, ∀ w, step m = .ok (some w) → P w) :
    ∀ (acc : Option State) (r : Option State), (∀ w, acc = some w → P w) →
      l.foldlM (fun (ns : Option State) m => do
        if !(← ok m) then return ns
        match ← step m with
        | none => return ns
        | some w =>
          match ns with
          | some ns =>
            if !(entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!) then
              nondet what
            return some ns
          | none => return some w) acc = .ok r → ∀ w, r = some w → P w := by
  induction l with
  | nil => intro acc r hacc h; simp at h; subst h; exact hacc
  | cons m ms ih =>
    intro acc r hacc h
    simp only [List.foldlM_cons] at h
    obtain ⟨acc', h1, h2⟩ := bind_ok h
    refine ih (fun m hm => hstep m (List.mem_cons_of_mem _ hm)) acc' r ?_ h2
    obtain ⟨x, hx, h1⟩ := bind_ok h1
    split at h1
    · cases h1; exact hacc
    obtain ⟨y, hy, h1⟩ := bind_ok h1
    rcases y with _ | w
    · cases h1; exact hacc
    rcases acc with _ | a
    · cases h1
      intro w' hw'; cases hw'
      exact hstep m List.mem_cons_self w hy
    · dsimp only at h1
      split at h1
      · obtain ⟨z, hz, -⟩ := bind_ok h1; exact absurd hz (nondet_ne_ok _ _)
      · cases h1; exact hacc

/-- **The witnesses' successor is one of a witness's** (`LogStore`, `LogDelete`). -/
theorem witnesses_P {P : State → Prop} {k : Nat} {what : String} {ok : Fact → EvalM Bool}
    {step : Fact → EvalM (Option State)} {w : State}
    (h : s.witnesses k what ok step = .ok (some w))
    (hstep : ∀ m ∈ s.msgs, ∀ w, step m = .ok (some w) → P w) : P w := by
  unfold State.witnesses at h
  exact foldlM_witnesses k what ok step s.msgs hstep none (some w) (by simp) h w rfl

/-! ## The report's numbers -/

theorem numOk_in {x : Int} {B : Nat} (h : numOk x) : numIn B x := numIn_of_numOk B h

theorem ev_entries_in {ev : Event} {B : Nat} (he : ev.NumsOk) (hB : ev.weight ≤ B) :
    logWithin B ev.entries :=
  entriesOk_logWithin he.2.2.2.2.2.2.2.2.2.1 (by unfold Event.weight Event.size at hB; omega)

theorem ev_req_entries_in {ev : Event} {B : Nat} (he : ev.NumsOk) (hB : ev.weight ≤ B) :
    logWithin B ev.req.entries :=
  entriesOk_logWithin he.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
    (by unfold Event.weight Event.size at hB; omega)

/-- `prevLogIndex + len(entries)` of the report's request (`AckFact`'s index, `Return`'s bound). -/
theorem ev_req_last_in {ev : Event} {b : Nat} (he : ev.NumsOk) :
    numIn (b + ev.weight) (ev.req.prevLogIndex + ev.req.entries.length) := by
  have h := he.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  unfold numOk at h; unfold numIn Event.weight Event.size; push_cast; omega

/-! ## Commits -/

theorem lateCommit_within {B : Nat} {ns out : State} {k : Nat} {c : Int} (hns : ns.Within B)
    (hs : s.Within b) (hb : b ≤ B) (hc : numIn B c) (h : s.lateCommit ns k c = .ok (some out)) :
    out.Within B := by
  unfold State.lateCommit at h
  obtain ⟨x, -, h⟩ := bind_ok h
  split at h
  · cases h
  cases h
  within_parts hns
  exact setAt_P (fun y hy => (hs.commitIndex y hy).mono hb) hc

theorem commitMove_within {B : Nat} {ns out : State} {k : Nat} {ev : Event} (hns : ns.Within B)
    (hs : s.Within b) (hb : b ≤ B) (he : ev.NumsOk) (h : s.commitMove ns k ev = .ok (some out)) :
    out.Within B := by
  unfold State.commitMove at h
  obtain ⟨x, -, h⟩ := bind_ok h
  split at h
  · obtain ⟨c, hc, h⟩ := bind_ok h
    have := (need_pure_ok hc).2; subst this
    exact lateCommit_within hns hs hb (numOk_in he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
  · cases h; exact hns

theorem confirmAck_in {B : Nat} {k : Nat} {t last : Int} (hs : s.Within b) (hb : b ≤ B)
    (ht : numIn B t) (hl : numIn B last) :
    ∀ c ∈ s.confirmAck k t last, numIn B c.term ∧ numIn B c.index := by
  unfold State.confirmAck
  refine setAt_P (fun c hc => ⟨((hs.confirmed c hc).1).mono hb, ((hs.confirmed c hc).2).mono hb⟩) ⟨ht, ?_⟩
  dsimp only
  split
  · unfold imax; split
    · exact ((conf_in hs k).2).mono hb
    · exact hl
  · exact hl

/-- An ack fact (no entries) within budget. -/
theorem ack_within {B : Nat} {src dst : Str} {t i : Int} (ht : numIn B t) (hi : numIn B i) :
    ({ type := go!"ack", src, dst, term := t, index := i } : Fact).Within B :=
  fact_within ht (numIn_zero _) (numIn_zero _) rfl rfl rfl rfl hi

theorem msgs_add_within' {B : Nat} (hs : s.Within b) (hb : b + 1 ≤ B) {f : Fact} (hf : f.Within B) :
    ∀ g ∈ factsAdd s.msgs f, g.Within B :=
  factsAdd_P (fun g hg => (hs.msgs g hg).mono (by omega)) hf

theorem msgs_add_len' {B : Nat} (hs : s.Within b) (hb : b + 1 ≤ B) (f : Fact) :
    (factsAdd s.msgs f).length ≤ 2 * B := by
  have := factsAdd_length s.msgs f; have := hs.msgs_len; omega

/-- The last index an append fact of `msgs` covers is within budget. -/
theorem fact_last_in {m : Fact} (hm : m.Within b) : numIn b (m.prevLogIndex + m.entries.length) := by
  have h1 := hm.1.2.2.2.1; have h2 := hm.2; unfold numIn numBound at *; omega

theorem seeCommit_within {B : Nat} {ns out : State} {k : Nat} {c : Int} (hns : ns.Within B)
    (hs : s.Within b) (hb : b + 1 ≤ B) (hc : numIn B c) (h : s.seeCommit ns k c = .ok (some out)) :
    out.Within B := by
  unfold State.seeCommit at h
  split at h
  · cases h; exact hns
  obtain ⟨x, -, h⟩ := bind_ok h
  split at h
  · cases h
    within_parts hns
    exact setAt_P (fun y hy => (hs.commitIndex y hy).mono (by omega)) hc
  split at h
  · cases h
  rename_i m hpm
  dsimp only at h
  split at h
  · cases h
  rename_i hmf
  have hmf' : factsHas s.msgs m = true := by revert hmf; cases factsHas s.msgs m <;> simp
  have hw := (msgs_fact hs hmf').mono (show b ≤ B by omega)
  split at h
  · cases h
  obtain ⟨y, -, h⟩ := bind_ok h
  split at h
  · cases h
  obtain ⟨z, -, h⟩ := bind_ok h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have hlast := fact_last_in hw
  within_parts hns
  · exact setAt_P (fun y hy => (hs.commitIndex y hy).mono (by omega)) hc
  · exact confirmAck_in hs (by omega) hw.1.1 hlast
  · exact msgs_add_len' hs hb _
  · exact msgs_add_within' hs hb (ack_within hw.1.1 hlast)

theorem machine_within {k : Nat} {q : Int} {l : List Entry} (hs : s.Within b)
    (hq : q ≤ (s.log[k]!).length) (h : s.machine k q = .ok l) : logWithin b l := by
  unfold State.machine at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  have h1 := subSeq_length_le hr
  have h2 := logWithin_subSeq (log_in hs k) hr
  have hs1 := snap_in hs k
  have hl := (log_in hs k).1
  have h1' : (r.length : Int) ≤ 0 ∨ (r.length : Int) ≤ q - ((s.snap[k]!).length + 1) + 1 := by
    rcases Int.le_total 0 (q - ((s.snap[k]!).length + 1) + 1) with hm | hm
    · rw [Int.max_eq_right hm] at h1; exact .inr h1
    · rw [Int.max_eq_left hm] at h1; exact .inl h1
  refine ⟨?_, fun e he => ?_⟩
  · simp only [concat, List.length_append]; have := hs1.1; omega
  · simp only [concat, List.mem_append] at he
    rcases he with he | he
    · exact hs1.2 e he
    · exact h2.2 e he

end WOps
end HraftCheck
end EtcdGrove
end Perennial
