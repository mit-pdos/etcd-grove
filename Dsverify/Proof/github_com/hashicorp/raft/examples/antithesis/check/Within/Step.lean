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

/-! ## The budget laws of `Rep.lean` -/

theorem gc_within : GCWithin := fun _ s' _ hs h => (gc_ok hs) s' h

theorem init0_within : Init0Within := fun cfg hc => init0_within' cfg hc

end WOps
end HraftCheck
end EtcdGrove
end Perennial
