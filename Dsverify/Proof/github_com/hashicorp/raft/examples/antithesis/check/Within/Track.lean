/-
Lean-first (no Rocq counterpart). #68 H1 P4 (2026-11-29): `Track` and `Step` within budget
(`TrackWithin`, `StepWithin`), and `Step` keeping the configuration. `Track`'s budget concerns only
its successor before its violations (`State.trackOut`): `trackViol` only names properties, and a
step the checker goes on from breaks none (`out.viol = []`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Bind

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {b : Nat} {s : State}

theorem imax_in {B : Nat} {x : Int} {n : Nat} (hx : numIn B x) (hn : n ≤ B) : numIn B (imax x n) := by
  unfold imax; split
  · exact hx
  · exact numIn_of_le hn

/-- `Track`'s successor before its violations, within budget: `chain'` a log within it, `termLen'`
one term more than `s`'s. -/
theorem trackOut_within {B : Nat} (hs : s.Within b) (hb : b + 1 ≤ B) {ns out : State}
    (hns : ns.Within B) {rec_ : CommitRec} (ht : numIn B rec_.t) {k : Nat} {newC : List Entry}
    (hc : logWithin B newC) (h : s.trackOut ns rec_ k newC = .ok out) : out.Within B := by
  have hb0 : b ≤ B := by omega
  have hchain : logWithin B (if (decide (rec_.c > 0) && decide (newC.length > s.chain.length)) = true
      then newC else s.chain) := by
    split
    · exact hc
    · exact hs.chain.mono hb0
  unfold State.trackOut at h
  simp only at h
  split at h
  · obtain ⟨old, hold, h⟩ := bind_ok h
    have hold' : numIn b old := by
      split at hold
      · obtain ⟨p, hp, rfl⟩ := TermFn.get_mem hold; exact (hs.termLen.2 p hp).2
      · rw [pure_ok_eq hold]; exact numIn_zero _
    rw [pure_ok_eq h]
    within_parts hns
    · exact hchain
    · refine ⟨by have := TermFn.with_length s.termLen rec_.t (imax old newC.length); have := hs.termLen.1; omega, ?_⟩
      exact TermFn.with_P _ _ _ (fun p hp => ⟨((hs.termLen.2 p hp).1).mono hb0, ((hs.termLen.2 p hp).2).mono hb0⟩)
        ⟨ht, imax_in (hold'.mono hb0) hc.1⟩
    · exact setAt_P (fun x hx => (hs.srvLen x hx).mono hb0)
        (imax_in ((getElem!_P (P := numIn b) k hs.srvLen (numIn_zero b)).mono hb0) hc.1)
  · rw [pure_ok_eq h]
    within_parts hns
    · exact hchain
    · exact hs.termLen.mono hb0
    · exact fun x hx => (hs.srvLen x hx).mono hb0

theorem track_within' (hs : s.Within b) {ns : State} {n : Str} {ev : Event} {out : State}
    (hns : ns.Within (b + ev.weight)) (he : ev.NumsOk) (h : s.track ns n ev = .ok out)
    (hv : out.viol = []) : out.Within (b + ev.weight) := by
  have hw := weight_ge ev
  unfold State.track at h
  obtain ⟨rec_, hrec, h⟩ := bind_ok h
  obtain ⟨k, -, h⟩ := bind_ok h
  obtain ⟨newC, hnewC, h⟩ := bind_ok h
  obtain ⟨ee, -, h⟩ := bind_ok h
  obtain ⟨o, ho, h⟩ := bind_ok h
  obtain ⟨v, -, h⟩ := bind_ok h
  have hout := pure_ok_eq h
  subst hout
  have hc : logWithin (b + ev.weight) newC := by
    split at hnewC
    · exact logWithin_subSeq (getElem!_P (P := logWithin (b + ev.weight)) k hns.log ⟨Nat.zero_le _,
        fun e he => by cases he⟩) hnewC
    · rw [pure_ok_eq hnewC]; exact ⟨Nat.zero_le _, fun e he => by cases he⟩
  have ho' := trackOut_within hs (by omega) hns (commitRecOf_ok hs he n rec_ hrec) hc ho
  dsimp only at hv
  subst hv
  exact State.Within.with_viol ho' (by simp)

/-! ## `Step` -/

theorem stepTn_ok (n e : Str) (ev : Event) :
    OkP (s.stepTn n e ev) (fun tn => tn.length ≤ s.tn.length + 1) := by
  unfold State.stepTn
  okp
  all_goals first
    | exact setAdd_length _ _
    | exact Nat.le_succ_of_le (setRemove_length _ _)
    | exact Nat.le_succ _

theorem junkAt_in (hs : s.Within b) (k : Nat) : numIn b (s.junkAt k) := by
  have hj := getElem!_P (P := numIn b) k hs.junk (numIn_zero b)
  unfold State.junkAt; split
  · exact hj
  · unfold numIn at *; omega

theorem ite_pure_P {c : Bool} {x y z : Int} {P : Int → Prop}
    (h : (if c = true then pure x else pure y : EvalM Int) = .ok z) (hx : P x) (hy : P y) : P z := by
  cases c
  · rw [pure_ok_eq h]; exact hy
  · rw [pure_ok_eq h]; exact hx

theorem stepJunk_ok (hs : s.Within b) (n e : Str) (k : Nat) (ev : Event) :
    OkP (s.stepJunk n e k ev) (fun j => ∀ x ∈ j, numIn b x) := by
  have hj := getElem!_P (P := numIn b) k hs.junk (numIn_zero b)
  unfold State.stepJunk
  okp
  all_goals first
    | exact hs.junk
    | exact setAt_P hs.junk (numIn_of_le (log_in hs k).1)
    | exact setAt_P hs.junk (by unfold numIn at *; omega)
    | exact setAt_P hs.junk (ite_pure_P ‹_› (junkAt_in hs k) (numIn_zero b))

theorem step_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) :
    OkP (s.step ev) (fun o => ∀ s' notes, o = some (s', notes) → s'.viol = [] →
      s'.Within (b + ev.weight)) := by
  have hw := weight_ge ev
  unfold State.step
  okp
  all_goals (intro s' notes ho hv; cases ho)
  rename_i ns0 hbind n hn ns1 h1 ns2 h2 e he' tn htn k hk junk hjunk notes0 hnotes0
  have hW0 : ns0.Within (b + ev.weight) := bindAct_ok hs he _ hbind ns0 rfl
  have hW1 : ns1.Within (b + ev.weight) := replied_ok hs hW0 he ns1 h1
  have hW2 : ns2.Within (b + ev.weight) := track_within' hs hW1 he h2 hv
  have htn' := stepTn_ok n e ev tn htn
  have hj' := stepJunk_ok hs n e k ev junk hjunk
  within_parts hW2
  · have := hs.i_pos; omega
  · have := hs.i_le; push_cast; omega
  · have := hs.tn; omega
  · exact fun x hx => (hj' x hx).mono (by omega)

end WOps

open WOps

theorem State.track_within : TrackWithin := fun _ _ _ _ _ _ hs hns he _ h hv =>
  track_within' hs hns he h hv

theorem State.step_within : StepWithin := fun _ _ _ _ _ hs he _ h hv => step_ok hs he _ h _ _ rfl hv

end HraftCheck
end EtcdGrove
end Perennial
