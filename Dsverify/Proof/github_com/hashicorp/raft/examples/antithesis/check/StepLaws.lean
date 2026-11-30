/-
Lean-first (no Rocq counterpart). #68 H1 P4 (2026-11-29): pure laws for the proof of `State.Step`:
the lengths of the sets it unions (`Track`'s violations, at most eleven more than `s`'s; `Notes`'
notes, at most ten), so that `notes.Union(ns.Viol.Minus(s.Viol))` stays within the Go `int`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Cfg
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

theorem violAdd_length (v : SSet) (l : List (Bool × Str)) : (violAdd v l).length ≤ v.length + l.length := by
  unfold violAdd
  refine foldl_length_le _ (fun o p => ?_) l v
  split
  · exact WOps.setAdd_length _ _
  · omega

theorem State.trackViol_length {s out : State} {ev : Event} {rec_ : CommitRec} {k : Nat}
    {newC : List Entry} {r : Bool} {v : SSet} (h : s.trackViol out ev rec_ k newC r = .ok v) :
    v.length ≤ s.viol.length + 11 := by
  have H : WOps.OkP (s.trackViol out ev rec_ k newC r) (fun v => v.length ≤ s.viol.length + 11) := by
    unfold State.trackViol
    okp
    all_goals exact violAdd_length _ _
  exact H v h

/-- **`Track`'s violations**: at most eleven more than `s`'s. -/
theorem State.track_viol_length {s ns out : State} {n : Str} {ev : Event} (h : s.track ns n ev = .ok out) :
    out.viol.length ≤ s.viol.length + 11 := by
  unfold State.track at h
  obtain ⟨rec_, -, h⟩ := bind_ok h
  obtain ⟨k, -, h⟩ := bind_ok h
  obtain ⟨newC, -, h⟩ := bind_ok h
  obtain ⟨ee, -, h⟩ := bind_ok h
  obtain ⟨o, -, h⟩ := bind_ok h
  obtain ⟨v, hv, h⟩ := bind_ok h
  rw [WOps.pure_ok_eq h]
  exact State.trackViol_length hv

theorem notes_len_step {O : SSet} {i : Nat} (h : O.length ≤ i) (x : Str) : (setAdd O x).length ≤ i + 1 :=
  Nat.le_trans (WOps.setAdd_length O x) (by omega)

set_option maxHeartbeats 4000000 in
/-- **`Notes`' notes**: at most ten. -/
theorem State.notes_length {s : State} {n : Str} {ev : Event} {xs : SSet} (h : s.notes n ev = .ok xs) :
    xs.length ≤ 10 := by
  have H : WOps.OkP (s.notes n ev) (fun xs => xs.length ≤ 10) := by
    unfold State.notes
    okp
    all_goals (repeat' (first | exact Nat.zero_le _ | apply notes_len_step))
  exact H xs h

theorem SSet.minus_length (xs ys : SSet) : (xs.minus ys).length ≤ xs.length := by
  unfold SSet.minus; exact List.length_filter_le _ _

end HraftCheck
end EtcdGrove
end Perennial
