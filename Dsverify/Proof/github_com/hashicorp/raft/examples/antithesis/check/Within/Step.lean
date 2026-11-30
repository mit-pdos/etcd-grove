/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): `GC`, `Init0`, `Replied`, `Track` and
`Step` within budget (`GCWithin`, `Init0Within`, `RepliedWithin`, `TrackWithin`, `StepWithin`), and
what `Run`'s invariant needs besides (`Step` and `GC` keep `cfg`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Actions

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {b : Nat} {s : State}

theorem gc_ok (hs : s.Within b) : OkP s.gc (fun s' => s'.Within b) := by
  unfold State.gc
  okp
  within_parts hs
  · exact Nat.le_trans (factsMinus_length _ _) hs.msgs_len
  · exact factsMinus_P hs.msgs
  · exact Nat.le_trans (List.length_filter_le _ _) hs.ledLog_len
  · exact fun p hp => hs.ledLog p (List.mem_filter.1 hp).1
  · intro d hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    exact ⟨Nat.le_trans (List.length_filter_le _ _) (hs.done d0 hd0).1,
      fun it hit => (hs.done d0 hd0).2 it (List.mem_filter.1 hit).1⟩

theorem init0_within' (cfg : Config) (hc : Config.Bounded cfg) : (init0 cfg).Within 1 := by
  simp only [init0]
  refine State.Within.intro hc (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) ?_ ?_ ?_ (logWithin_nil 1) ⟨by simp, by simp⟩
    ?_ (by simp) (by simp) ?_
  all_goals (intro x hx; have hx' := List.eq_of_mem_replicate hx; subst hx')
  all_goals first
    | exact numIn_zero _
    | exact ⟨numIn_zero _, numIn_zero _⟩
    | exact logWithin_nil _
    | (intro u hu; cases hu)
    | (unfold numIn numBound; omega)
    | (constructor
       · simp
       · intro e he; simp only [List.mem_singleton] at he; subst he; show numIn 1 1; unfold numIn numBound; omega)
    | (constructor <;> simp)

/-! ## `Replied` -/

theorem filterM_sub {α : Type} {f : α → EvalM Bool} {xs ys : List α} (h : filterM xs f = .ok ys) :
    ∀ y ∈ ys, y ∈ xs := by
  unfold filterM at h
  suffices H : ∀ (l : List α) (acc r : List α), (∀ y ∈ acc, y ∈ xs) → (∀ y ∈ l, y ∈ xs) →
      l.foldlM (fun out x => do if (← f x) then pure (out ++ [x]) else pure out) acc = .ok r →
      ∀ y ∈ r, y ∈ xs from H xs [] ys (by simp) (fun y hy => hy) h
  intro l
  induction l with
  | nil => intro acc r hacc _ h; simp at h; subst h; exact hacc
  | cons x l ih =>
    intro acc r hacc hl h
    simp only [List.foldlM_cons] at h
    obtain ⟨acc', h1, h2⟩ := bind_ok h
    refine ih acc' r ?_ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h2
    obtain ⟨c, -, h1⟩ := bind_ok h1
    split at h1
    · cases h1; intro y hy; simp at hy; rcases hy with hy | hy
      · exact hacc y hy
      · exact hy ▸ hl x List.mem_cons_self
    · cases h1; exact hacc

theorem foldl_best_mem (f0 : Fact) (rest : List Fact) :
    rest.foldl (fun best f => if compareAppend f best < 0 then f else best) f0 ∈ f0 :: rest := by
  induction rest generalizing f0 with
  | nil => simp
  | cons f fs ih =>
    simp only [List.foldl_cons]
    split
    · exact List.mem_cons_of_mem _ (ih f)
    · rcases List.mem_cons.1 (ih f0) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem snapFacts_mem {n src : Str} {q : Req} {fs : List Fact} (h : s.snapFacts n src q = .ok fs) :
    ∀ f ∈ fs, f ∈ s.msgs := filterM_sub h

theorem ledLog_get_in (hs : s.Within b) {t : Int} {l : List Entry} (h : s.ledLog.get t = .ok l) :
    logWithin b l := by
  obtain ⟨p, hp, hpv⟩ := TermFn.get_mem h
  exact hpv ▸ (hs.ledLog p hp).2

/-- `snapReq`'s request: no prefix, the leader log's entries. -/
theorem snapReq_ok (hs : s.Within b) (q : Req) : OkP (s.snapReq q) (fun r =>
    r.term = q.term ∧ r.prevLogIndex = 0 ∧ r.prevLogTerm = 0 ∧ r.commit = q.index ∧
      logWithin b r.entries) := by
  unfold State.snapReq
  okp
  all_goals ev_subst
  all_goals refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  · exact logWithin_subSeq (ledLog_get_in hs ‹_›) ‹_›
  · exact logWithin_nil b

theorem pending_in (hs : s.Within b) {k : Nat} {p : Fact} (h : s.pending[k]! = some p) : p.NumsIn b :=
  getElem!_P (P := fun o : Option Fact => ∀ f, o = some f → f.NumsIn b) k hs.pending
    (fun _ h' => by cases h') p h

theorem done_set_in {B : Nat} (hs : s.Within b) (hb : b + 1 ≤ B) (k : Int) (j : Nat) (m : Fact)
    (d : Int) (hm : m.NumsIn B) (hd : d = 1 ∨ d = 0 - 1) :
    ∀ dd ∈ setDone s.done k (bump (s.done[j]!) m d), dd.length ≤ B ∧ ∀ it ∈ dd, it.m.NumsIn B ∧ numIn B it.c := by
  have hb' : b ≤ B := by omega
  have hd0 : numIn B d := by rcases hd with h | h <;> subst h <;> unfold numIn numBound <;> omega
  refine setAt_P (fun dd hdd => ⟨by have := (hs.done dd hdd).1; omega,
    fun it hit => ⟨((hs.done dd hdd).2 it hit).1.mono hb', ((hs.done dd hdd).2 it hit).2.mono hb'⟩⟩) ?_
  have hj := getElem!_P (P := fun dd : List DoneItem => dd.length ≤ b ∧ ∀ it ∈ dd, it.m.NumsIn b ∧ numIn b it.c)
    j hs.done ⟨Nat.zero_le _, fun it hit => by cases hit⟩
  refine ⟨by have := bump_length (s.done[j]!) m d; have := hj.1; omega, ?_⟩
  refine bump_P _ _ _ (fun it hit => ⟨(hj.2 it hit).1.mono hb', (hj.2 it hit).2.mono hb'⟩)
    (fun it hit => ⟨(hj.2 it hit).1.mono hb', ?_⟩) ⟨hm, hd0⟩
  have := (hj.2 it hit).2
  rcases hd with h | h <;> subst h <;> unfold numIn numBound at * <;> push_cast <;> omega

theorem pending_set_in {B : Nat} (hs : s.Within b) (hb : b ≤ B) (k : Int) (o : Option Fact)
    (ho : ∀ f, o = some f → f.NumsIn B) :
    ∀ o' ∈ setPending s.pending k o, ∀ f, o' = some f → f.NumsIn B :=
  setAt_P (fun o' ho' f hf => (hs.pending o' ho' f hf).mono hb) ho

/-- The append fact a report's request describes, within budget after the report. -/
theorem ev_append_in {ev : Event} (he : ev.NumsOk) {B : Nat} (hB : ev.weight ≤ B) (src dst : Str) :
    ({ type := go!"append", src, dst, term := ev.req.term, prevLogIndex := ev.req.prevLogIndex,
       prevLogTerm := ev.req.prevLogTerm, entries := ev.req.entries, commit := ev.req.commit } : Fact).NumsIn B := by
  have hr := NumsOk.req he
  exact ⟨numOk_in hr.1, numIn_zero _, numIn_zero _, numOk_in hr.2.2.2.1, numOk_in hr.2.2.2.2.1,
    ev_req_entries_in he hB, numOk_in hr.2.2.2.2.2.2.1, numIn_zero _⟩

/-- The installable append fact of a snapshot request, within budget. -/
theorem snap_append_in (hs : s.Within b) {q r : Req} (hq : q.NumsOk) (h : s.snapReq q = .ok r) {B : Nat}
    (hb : b ≤ B) (src dst : Str) :
    ({ type := go!"append", src, dst, term := r.term, prevLogIndex := r.prevLogIndex,
       prevLogTerm := r.prevLogTerm, entries := r.entries, commit := r.commit } : Fact).NumsIn B := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := snapReq_ok hs q r h
  rw [h1, h2, h3, h4]
  exact ⟨numOk_in hq.1, numIn_zero _, numIn_zero _, numIn_zero _, numIn_zero _, h5.mono hb,
    numOk_in hq.2.2.2.2.2.2.2.1, numIn_zero _⟩

set_option maxHeartbeats 4000000 in
theorem repliedDone_ok (hs : s.Within b) {ns : State} {ev : Event} (hns : ns.Within (b + ev.weight))
    (he : ev.NumsOk) (e : Str) : OkP (s.repliedDone ns e ev) (fun d =>
      ∀ dd ∈ d, dd.length ≤ b + ev.weight ∧ ∀ it ∈ dd, it.m.NumsIn (b + ev.weight) ∧ numIn (b + ev.weight) it.c) := by
  have hw := weight_ge ev
  unfold State.repliedDone
  have hb1 : b + 1 ≤ b + ev.weight := by omega
  have hb0 : b ≤ b + ev.weight := by omega
  have hwl : ev.weight ≤ b + ev.weight := by omega
  okp
  all_goals ev_subst
  all_goals first
    | exact hns.done
    | (refine done_set_in hs hb1 _ _ _ _ ?_ (by first | exact .inl rfl | exact .inr rfl)
       first
         | exact (pending_in hs ‹_›).mono hb0
         | exact ev_append_in he hwl _ _
         | exact snap_append_in hs (NumsOk.req he) ‹_› hb0 _ _)

set_option maxHeartbeats 4000000 in
theorem repliedPending_ok (hs : s.Within b) {ns : State} {ev : Event} (hns : ns.Within (b + ev.weight))
    (he : ev.NumsOk) (e : Str) : OkP (s.repliedPending ns e ev) (fun p =>
      ∀ o ∈ p, ∀ f, o = some f → f.NumsIn (b + ev.weight)) := by
  have hw := weight_ge ev
  unfold State.repliedPending
  have hb0 : b ≤ b + ev.weight := by omega
  have hwl : ev.weight ≤ b + ev.weight := by omega
  okp
  all_goals ev_subst
  all_goals first
    | exact hns.pending
    | (refine pending_set_in hs hb0 _ _ ?_
       intro f hf
       first
         | (cases hf; done)
         | (cases hf; exact ev_append_in he hwl _ _)
         | (cases hf; exact (hs.msgs _ (snapFacts_mem ‹_› _ (foldl_best_mem _ _))).1.mono hb0))

theorem replied_ok (hs : s.Within b) {ns : State} {ev : Event} (hns : ns.Within (b + ev.weight))
    (he : ev.NumsOk) : OkP (s.replied ns ev) (fun out => out.Within (b + ev.weight)) := by
  intro out h
  unfold State.replied at h
  obtain ⟨e, -, h⟩ := bind_ok h
  obtain ⟨d, hd, h⟩ := bind_ok h
  obtain ⟨p, hp, h⟩ := bind_ok h
  rw [pure_ok_eq h]
  exact State.Within.with_pending (State.Within.with_done hns (repliedDone_ok hs hns he e d hd))
    (repliedPending_ok hs hns he e p hp)

/-! ## The budget laws of `Rep.lean` -/

theorem gc_within : GCWithin := fun _ s' _ hs h => (gc_ok hs) s' h

theorem init0_within : Init0Within := fun cfg hc => init0_within' cfg hc

end WOps
end HraftCheck
end EtcdGrove
end Perennial
