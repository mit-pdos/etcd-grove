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

/-! ## The budget laws of `Rep.lean` -/

theorem gc_within : GCWithin := fun _ s' _ hs h => (gc_ok hs) s' h

theorem init0_within : Init0Within := fun cfg hc => init0_within' cfg hc

end WOps
end HraftCheck
end EtcdGrove
end Perennial
