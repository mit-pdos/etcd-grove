/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): `Bind` within budget and the budget
laws of `Rep.lean` for the binding's actions (`ActionWithin State.<act>`, `ReturnWithin`,
`BindWithin`, `RepliedWithin`, `GCWithin`, `Init0Within`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Actions2
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Step

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {b : Nat} {s : State}

theorem bindAct_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) :
    OkP (s.bind ev) (SuccIn (b + ev.weight)) := by
  have hw := weight_ge ev
  unfold State.bind
  okp
  all_goals first
    | exact SuccIn.none _
    | exact boot_ok hs he _
    | exact (stableSet_ok hs _ ev).weaken (fun _ h => h.mono (by omega))
    | exact logStore_ok hs he _
    | exact logDelete_ok hs he _
    | exact (role_ok hs _ ev).weaken (fun _ h => h.mono (by omega))
    | exact send_ok hs he _
    | exact reply_ok hs he _
    | exact (return_ok hs ev).weaken (fun _ h => h.mono (by omega))
    | exact fsmApply_ok hs he _
    | exact snapStore_ok hs he _
    | exact SuccIn.some (hs.mono (by omega))

/-! ## `Track` and `Step` -/

theorem atE_term_in {l : List Entry} {k : Int} {e : Entry} (hl : logWithin b l) (h : atE l k = .ok e) :
    numIn b e.term := by
  unfold atE at h
  split at h
  · exact absurd h (evalError_ne_ok _ _)
  · cases h; exact getElem!_P (P := fun e : Entry => numIn b e.term) _ hl.2 (numIn_zero b)

theorem ledRec_ok (hs : s.Within b) (k : Nat) (c : Int) :
    OkP (s.ledRec k c) (fun r => numIn b r.t) := by
  unfold State.ledRec
  okp
  exact atE_term_in (log_in hs k) ‹_›

set_option maxHeartbeats 4000000 in
theorem commitRecOf_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.commitRecOf n ev) (fun r => numIn (b + ev.weight) r.t) := by
  have hb0 : b ≤ b + ev.weight := by omega
  unfold State.commitRecOf
  okp
  all_goals ev_subst
  all_goals first
    | exact numIn_zero _
    | exact numOk_in (ReqNumsOk.term (NumsOk.req he))
    | exact (ledRec_ok hs _ _).weaken (fun _ h => h.mono hb0)
    | exact ((pending_in hs ‹_›).1).mono hb0

set_option maxHeartbeats 4000000 in
theorem track_ok (hs : s.Within b) {ns : State} {ev : Event} (hns : ns.Within (b + ev.weight))
    (he : ev.NumsOk) (n : Str) :
    OkP (s.track ns n ev) (fun out => out.viol = [] → out.Within (b + ev.weight)) := by
  have hw := weight_ge ev
  have hb0 : b ≤ b + ev.weight := by omega
  unfold State.track
  refine OkP.bind_P (commitRecOf_ok hs he n) ?_
  intro r hr
  with_reducible_and_instances apply OkP.bind; intro k hk
  okp_zeta
  okp_jp_with (fun newC => logWithin (b + ev.weight) newC)
  · intro newC hnewC
    okp_zeta
    with_reducible_and_instances apply OkP.bind; intro e he'
    okp_zeta; okp_zeta; okp_zeta
    okp_jp_with (fun (_ : Unit) (out : State) => out.Within (b + ev.weight))
    · intro u out hout
      okpj
      all_goals (intro hv; within_parts hout; rw [hv]; simp)
    · intro jp hjp
      okpj
      all_goals trace_state
      all_goals sorry
  · intro jp hjp
    okpj
    all_goals trace_state
    all_goals sorry

end WOps

open WOps

/-! ## The budget laws of `Rep.lean` -/

private theorem of_ok {act : State → Str → Event → EvalM (Option State)}
    (h : ∀ (s : State) (n : Str) (ev : Event) (b : Nat), s.Within b → ev.NumsOk →
      OkP (act s n ev) (SuccIn (b + ev.weight))) : ActionWithin act :=
  fun s n ev b s' hs he _ hact => h s n ev b hs he _ hact s' rfl

theorem State.boot_within : ActionWithin State.boot := of_ok fun _ n _ _ hs he => boot_ok hs he n
theorem State.stableSet_within : ActionWithin State.stableSet :=
  of_ok fun _ n ev _ hs _ => (stableSet_ok hs n ev).weaken (fun _ h => h.mono (by have := weight_ge ev; omega))
theorem State.logStore_within : ActionWithin State.logStore := of_ok fun _ n _ _ hs he => logStore_ok hs he n
theorem State.logDelete_within : ActionWithin State.logDelete := of_ok fun _ n _ _ hs he => logDelete_ok hs he n
theorem State.role__within : ActionWithin State.role_ :=
  of_ok fun _ n ev _ hs _ => (role_ok hs n ev).weaken (fun _ h => h.mono (by have := weight_ge ev; omega))
theorem State.send_within : ActionWithin State.send := of_ok fun _ n _ _ hs he => send_ok hs he n
theorem State.reply_within : ActionWithin State.reply := of_ok fun _ n _ _ hs he => reply_ok hs he n
theorem State.fsmApply_within : ActionWithin State.fsmApply := of_ok fun _ n _ _ hs he => fsmApply_ok hs he n
theorem State.snapStore_within : ActionWithin State.snapStore := of_ok fun _ n _ _ hs he => snapStore_ok hs he n

theorem State.return_within : ReturnWithin := fun s ev b s' hs _ _ h =>
  ((return_ok hs ev) _ h s' rfl).mono (by have := weight_ge ev; omega)

theorem State.bind_within : BindWithin := fun s ev b s' hs he _ h => (bindAct_ok hs he) _ h s' rfl

theorem State.replied_within : RepliedWithin := fun s ns ev b out hs hns he _ h =>
  (replied_ok hs hns he) out h

theorem State.gc_within : GCWithin := WOps.gc_within

theorem State.init0_within : Init0Within := WOps.init0_within

end HraftCheck
end EtcdGrove
end Perennial
