/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): what a step does to the copies in flight (helper cp, 2026-11-30)

The binding's `done` (B 577-588: the count of each append request's copies in flight, per receiver) is
written only by `Replied` (a reported `rpc.send` of an append or heartbeat bumps the receiver's count,
its `rpc.reply` decrements it) and by `GC` (which keeps the points of the facts it keeps); every other
part of a step leaves it (`BMono.done`, `track_done`). Here: `Replied`'s `done'` on a report that is no
snapshot's (`repliedDone_reply`, `repliedDone_send`, `repliedDone_other`), `Count` after `Bump` and
`GC`'s filter, and the send's fact (`send_adds`). The copy count (`Proto/Laws.lean`'s `CopyOk`,
`cp_step_holds`) is built on them. Defs tier.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Mono

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-! ## `Track` leaves `done` -/

theorem trackOut_done {s ns out : State} {rec_ : CommitRec} {k : Nat} {newC : List HraftCheck.Entry}
    (h : s.trackOut ns rec_ k newC = .ok out) : out.done = ns.done := by
  unfold State.trackOut at h
  simp only at h
  split at h
  · obtain ⟨_, _, h⟩ := ebind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl

theorem track_done {s ns out : State} {n : Str} {ev : Event} (h : s.track ns n ev = .ok out) :
    out.done = ns.done := by
  unfold State.track at h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨o, ho, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  show o.done = ns.done
  exact trackOut_done ho

/-! ## A report's fields, read -/

theorem need_pure_eq {α : Type} {ev : Event} {f : Nat} {x y : α}
    (h : (ev.need f >>= fun _ => (pure x : EvalM α)) = .ok y) : y = x := by
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

theorem kind_eq {ev : Event} {k : Str} (h : ev.kind_ = .ok k) : k = ev.kind := by
  unfold Event.kind_ at h; exact need_pure_eq h
theorem node_eq {ev : Event} {k : Str} (h : ev.node_ = .ok k) : k = ev.node := by
  unfold Event.node_ at h; exact need_pure_eq h
theorem peer_eq {ev : Event} {k : Str} (h : ev.peer_ = .ok k) : k = ev.peer := by
  unfold Event.peer_ at h; exact need_pure_eq h
theorem src_eq {ev : Event} {k : Str} (h : ev.src_ = .ok k) : k = ev.src := by
  unfold Event.src_ at h; exact need_pure_eq h
theorem req_eq {ev : Event} {r : Req} (h : ev.req_ = .ok r) : r = ev.req := by
  unfold Event.req_ at h; exact need_pure_eq h

/-- An append request's fact: of type `append`, from `a` to `b`, of the request's term. -/
theorem appendFact_ok {a b : Str} {r : Req} {m : Fact} (h : appendFact a b r = .ok m) :
    r.term_ = .ok m.term ∧ m.type = go!"append" ∧ m.src = a ∧ m.dst = b := by
  unfold appendFact at h
  obtain ⟨t, ht, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨ht, rfl, rfl, rfl⟩

/-! ## `Count` -/

theorem count_nil' (x : Fact) : count [] x = 0 := rfl

theorem count_cons (p : DoneItem) (ps : List DoneItem) (x : Fact) :
    count (p :: ps) x = if p.m = x then p.c else count ps x := by
  by_cases h : p.m = x
  · have he : p.m.equal x = true := (Fact.equal_iff _ _).2 h
    rw [if_pos h]
    unfold count
    simp [List.find?_cons, he]
  · have he : p.m.equal x = false := by
      cases e : p.m.equal x
      · rfl
      · exact absurd ((Fact.equal_iff _ _).1 e) h
    rw [if_neg h]
    unfold count
    simp [List.find?_cons, he]

/-- **`Bump(f, m, d)` moves `Count(f, m)` by `d`** and no other count. -/
theorem count_bump (l : List DoneItem) (m x : Fact) (d : Int) :
    count (bump l m d) x = count l x + (if x = m then d else 0) := by
  induction l with
  | nil =>
    simp only [bump, count_cons, count_nil']
    by_cases h : x = m
    · subst h; simp
    · simp [h, Ne.symm h]
  | cons p ps ih =>
    by_cases hp : p.m = m
    · have he : p.m.equal m = true := (Fact.equal_iff _ _).2 hp
      simp only [bump, he, if_true, count_cons]
      subst hp
      by_cases hx : p.m = x
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    · have he : p.m.equal m = false := by
        cases e : p.m.equal m
        · rfl
        · exact absurd ((Fact.equal_iff _ _).1 e) hp
      simp only [bump, he, Bool.false_eq_true, if_false, count_cons, ih]
      by_cases hx : p.m = x
      · subst hx; simp [hp]
      · simp [hx]

/-- Filtering a `done` list that drops every point at `m` leaves no count of `m`. -/
theorem count_filter_drop (l : List DoneItem) (q : DoneItem → Bool) (m : Fact)
    (h : ∀ p ∈ l, p.m = m → q p = false) : count (l.filter q) m = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hp : p.m = m
    · have hq : q p = false := h p List.mem_cons_self hp
      simp [List.filter_cons, hq, ih']
    · cases hq : q p
      · simp [List.filter_cons, hq, ih']
      · simp [List.filter_cons, hq, count_cons, hp, ih']

/-- A list set at `k` (a position within it), read at `j`. -/
theorem getBang_setAt_of {α : Type} [Inhabited α] (a : List α) (k : Nat) (v : α) (j : Nat)
    (hk : k < a.length) : (setAt a (k : Int) v)[j]! = if j = k then v else a[j]! := by
  unfold setAt
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hk]
    rfl
  · rw [if_neg h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm h)]

/-! ## `Replied`'s `done'` (B 583-588) on a report that is no snapshot's -/

/-- An `rpc.reply` of an append request: the receiver's count of the request is decremented. -/
theorem repliedDone_reply {s ns : State} {ev : Event} {D : List (List DoneItem)}
    (hr : ev.e = go!"rpc.reply") (hk : ev.kind = go!"append")
    (h : s.repliedDone ns ev.e ev = .ok D) :
    (0 ≤ s.pos ev.node ∧ ∃ m, appendFact ev.src ev.node ev.req = .ok m ∧
      D = setDone s.done (s.pos ev.node) (bump (s.done[(s.pos ev.node).toNat]!) m (0 - 1))) ∨
    (s.pos ev.node < 0 ∧ D = ns.done) := by
  unfold State.repliedDone at h
  rw [hr] at h
  cases hkd : ev.kind_ with
  | error e => simp [HraftCheck.andM, hkd, bind, Except.bind, pure, Except.pure] at h
  | ok k =>
    have hk' := kind_eq hkd
    subst hk'
    simp only [HraftCheck.andM, hkd, hk, bind, Except.bind, pure, Except.pure, beq_self_eq_true, if_true] at h
    obtain ⟨n, hn, h⟩ := ebind_ok h
    have hn' := node_eq hn; subst hn'
    split at h
    · left
      rename_i hge
      refine ⟨hge, ?_⟩
      obtain ⟨a, ha, h1⟩ := ebind_ok h
      obtain ⟨b, hb, h2⟩ := ebind_ok h1
      obtain ⟨r, hr', h3⟩ := ebind_ok h2
      obtain ⟨m, hm, hD⟩ := ebind_ok h3
      have e1 := src_eq ha
      have e2 := node_eq hb
      have e3 := req_eq hr'
      subst e1 e2 e3
      refine ⟨m, hm, ?_⟩
      first | (simp only [pure, Except.pure, Except.ok.injEq] at hD; exact hD.symm) | (cases hD; rfl)
    · right
      rename_i hlt
      have h' : D = ns.done := by
        first | (simp only [Except.ok.injEq] at h; exact h.symm) | exact h.symm | (cases h; rfl)
      exact ⟨by omega, h'⟩

/-- An `rpc.send` of an append request or heartbeat: the receiver's count of the request is bumped. -/
theorem repliedDone_send {s ns : State} {ev : Event} {D : List (List DoneItem)}
    (hs : ev.e = go!"rpc.send") (hk : ev.kind = go!"append" ∨ ev.kind = go!"heartbeat")
    (h : s.repliedDone ns ev.e ev = .ok D) :
    (0 ≤ s.pos ev.peer ∧ ∃ m, appendFact ev.node ev.peer ev.req = .ok m ∧
      D = setDone s.done (s.pos ev.peer) (bump (s.done[(s.pos ev.peer).toNat]!) m 1)) ∨
    (s.pos ev.peer < 0 ∧ D = ns.done) := by
  unfold State.repliedDone at h
  rw [hs] at h
  cases hkd : ev.kind_ with
  | error e => simp +decide [HraftCheck.andM, HraftCheck.orM, hkd, bind, Except.bind, pure, Except.pure] at h
  | ok k =>
    have hk' := kind_eq hkd
    subst hk'
    rcases hk with hk | hk <;>
    · simp +decide only [HraftCheck.andM, HraftCheck.orM, hkd, hk, bind, Except.bind, pure, Except.pure, beq_self_eq_true,
        if_true, if_false, Bool.false_eq_true, Bool.true_or, Bool.or_true] at h
      obtain ⟨n, hn, h⟩ := ebind_ok h
      have hn' := peer_eq hn; subst hn'
      split at h
      · left
        rename_i hge
        refine ⟨hge, ?_⟩
        obtain ⟨a, ha, h1⟩ := ebind_ok h
        obtain ⟨b, hb, h2⟩ := ebind_ok h1
        obtain ⟨r, hr', h3⟩ := ebind_ok h2
        obtain ⟨m, hm, hD⟩ := ebind_ok h3
        have e1 := node_eq ha
        have e2 := peer_eq hb
        have e3 := req_eq hr'
        subst e1 e2 e3
        refine ⟨m, hm, ?_⟩
        first | (simp only [pure, Except.pure, Except.ok.injEq] at hD; exact hD.symm) | (cases hD; rfl)
      · right
        rename_i hlt
        have h' : D = ns.done := by
          first | (simp only [Except.ok.injEq] at h; exact h.symm) | exact h.symm | (cases h; rfl)
        exact ⟨by omega, h'⟩

/-- Every other report but a snapshot's leaves `done`. -/
theorem repliedDone_other {s ns : State} {ev : Event} {D : List (List DoneItem)}
    (hnr : ¬ (ev.e = go!"rpc.reply" ∧ ev.kind = go!"append"))
    (hns : ¬ (ev.e = go!"rpc.send" ∧ (ev.kind = go!"append" ∨ ev.kind = go!"heartbeat")))
    (hsn : ev.kind ≠ go!"snapshot") (h : s.repliedDone ns ev.e ev = .ok D) : D = ns.done := by
  unfold State.repliedDone at h
  by_cases hr : ev.e = go!"rpc.reply"
  · rw [hr] at h
    cases hkd : ev.kind_ with
    | error e => simp [HraftCheck.andM, hkd, bind, Except.bind, pure, Except.pure] at h
    | ok k =>
      have hk' := kind_eq hkd
      subst hk'
      have h1 : (ev.kind == go!"append") = false := by simpa using fun h => hnr ⟨hr, h⟩
      have h2 : (ev.kind == go!"snapshot") = false := by simpa using hsn
      simp +decide only [HraftCheck.andM, HraftCheck.orM, hkd, h1, h2, bind, Except.bind, pure, Except.pure,
        beq_self_eq_true, if_true, if_false, Bool.false_eq_true, Except.ok.injEq] at h
      exact h.symm
  · by_cases hs : ev.e = go!"rpc.send"
    · rw [hs] at h
      cases hkd : ev.kind_ with
      | error e => simp +decide [HraftCheck.andM, HraftCheck.orM, hkd, bind, Except.bind, pure, Except.pure] at h
      | ok k =>
        have hk' := kind_eq hkd
        subst hk'
        have h1 : (ev.kind == go!"append") = false := by simpa using fun h => hns ⟨hs, Or.inl h⟩
        have h3 : (ev.kind == go!"heartbeat") = false := by simpa using fun h => hns ⟨hs, Or.inr h⟩
        have h2 : (ev.kind == go!"snapshot") = false := by simpa using hsn
        simp +decide only [HraftCheck.andM, HraftCheck.orM, hkd, h1, h2, h3, bind, Except.bind, pure, Except.pure,
          beq_self_eq_true, if_true, if_false, Bool.false_eq_true, Except.ok.injEq] at h
        exact h.symm
    · have h1 : (ev.e == go!"rpc.reply") = false := by simpa using hr
      have h2 : (ev.e == go!"rpc.send") = false := by simpa using hs
      simp +decide only [HraftCheck.andM, HraftCheck.orM, h1, h2, bind, Except.bind, pure, Except.pure,
        if_false, Bool.false_eq_true, Except.ok.injEq] at h
      exact h.symm

/-! ## The send's fact -/

/-- **A send of an append request adds its fact**, unless the request's term is over. -/
theorem send_adds {s ns : State} {n : Str} {ev : Event} {m : Fact}
    (h : s.send n ev = .ok (some ns)) (hk : ev.kind = go!"append" ∨ ev.kind = go!"heartbeat")
    (hm : appendFact n ev.peer ev.req = .ok m) : m ∈ ns.msgs ∨ s.over m.term = true := by
  obtain ⟨ht, -, -, -⟩ := appendFact_ok hm
  unfold State.send at h
  by_cases hrd : (!s.ready.has n) = true
  · rw [if_pos hrd] at h; cases h
  rw [if_neg hrd] at h
  obtain ⟨k, _, h⟩ := ebind_ok h
  obtain ⟨kind, hkd, h⟩ := ebind_ok h
  have hk' := kind_eq hkd
  subst hk'
  try dsimp only at h
  have hv : ¬ (ev.kind == go!"vote") = true := by rcases hk with hk | hk <;> (rw [hk]; decide)
  have hp : ¬ (ev.kind == go!"prevote") = true := by rcases hk with hk | hk <;> (rw [hk]; decide)
  have htn : ¬ (ev.kind == go!"timeoutnow") = true := by rcases hk with hk | hk <;> (rw [hk]; decide)
  have hae : ((ev.kind == go!"heartbeat") || (ev.kind == go!"append")) = true := by
    rcases hk with hk | hk <;> (rw [hk]; decide)
  rw [if_neg hv, if_neg hp, if_neg htn, if_pos hae] at h
  obtain ⟨r, hr, h⟩ := ebind_ok h
  have hr' := req_eq hr; subst hr'
  obtain ⟨t, ht', h⟩ := ebind_ok h
  rw [ht] at ht'; cases ht'
  try dsimp only at h
  by_cases ho : s.over m.term = true
  · right; exact ho
  rw [if_neg ho] at h
  obtain ⟨r2, hr2, h⟩ := ebind_ok h
  obtain ⟨b, _, h⟩ := ebind_ok h
  try dsimp only at h
  by_cases hb : (!b) = true
  · rw [if_pos hb] at h; cases h
  rw [if_neg hb] at h
  obtain ⟨j, hj, h⟩ := ebind_ok h
  have hj' := peer_eq hj; subst hj'
  obtain ⟨r3, hr3, h⟩ := ebind_ok h
  have hr3' := req_eq hr3; subst hr3'
  obtain ⟨x, hx, h⟩ := ebind_ok h
  have hxe : x = ns := by
    first | (simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; exact h) | (cases h; rfl)
  subst hxe
  left
  unfold State.sendAppendWithCommit at hx
  obtain ⟨_, _, hx⟩ := ebind_ok hx
  obtain ⟨_, _, hx⟩ := ebind_ok hx
  obtain ⟨_, _, hx⟩ := ebind_ok hx
  obtain ⟨c0, _, hx⟩ := ebind_ok hx
  try dsimp only at hx
  by_cases hc0 : c0 = true
  · rw [if_pos hc0] at hx
    obtain ⟨_, _, hx⟩ := ebind_ok hx
    obtain ⟨m', hm', hx⟩ := ebind_ok hx
    rw [hm] at hm'; cases hm'
    first | (simp only [pure, Except.pure, Except.ok.injEq] at hx; subst hx) | cases hx
    exact (mem_factsAdd _ _ _).2 (Or.inr rfl)
  · rw [if_neg hc0] at hx
    obtain ⟨m', hm', hx⟩ := ebind_ok hx
    rw [hm] at hm'; cases hm'
    first | (simp only [pure, Except.pure, Except.ok.injEq] at hx; subst hx) | cases hx
    exact (mem_factsAdd _ _ _).2 (Or.inr rfl)

end HraftSim
end EtcdGrove
end Perennial
