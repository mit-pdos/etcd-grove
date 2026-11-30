/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the role reports and the reports without a step (laws proved)

`sim_roleOther` (role follower/candidate, B 211-217), `sim_noStep` (rpc.fail, rpc.recv of a
TimeoutNow, B 565 and 773-777). Defs tier (pure lemmas); `notes/hraft-antithesis-h2-refinement.md` §2.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Eval

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

theorem sim_roleOther : sim_roleOther.law := by
  intro cfg S σ V i r hS hP hi hr
  apply takes_of_step (fun S2 => Sim cfg S2 σ (upd V i { V i with role := r })) hS hP
  intro S1 hS1 _
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hh : (atNode (nameOf i) (evRole r)).has = fE ||| fRole ||| fNode := rfl
  have hE : (atNode (nameOf i) (evRole r)).e_ = .ok go!"role" := e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evRole r)).node_ = .ok (nameOf i) := node_ok (by rw [hh]; decide) rfl
  have hR : (atNode (nameOf i) (evRole r)).role_ = .ok r := role_ok (by rw [hh]; decide) rfl
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hN.2.1]
  have hrl : r ≠ leader := by rcases hr with rfl | rfl <;> decide
  obtain ⟨notes, hno⟩ : ∃ notes, S1.notes (nameOf i) (atNode (nameOf i) (evRole r)) = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, hE, hR, hn, hidx, hready,
      replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
      ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok]
    exact ⟨_, rfl⟩
  -- the binding's step: `BecomeFollower`, `TimeoutNow` or `BecomeCandidate`
  obtain ⟨tr, hb⟩ : ∃ tr, S1.bind (atNode (nameOf i) (evRole r)) =
      .ok (some { S1 with role := setStr S1.role k r, transfer := tr }) := by
    simp (config := { decide := true }) only [State.bind, State.role_, hE, hn, hR, hidx, hready, str_beq,
      ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hr with rfl | rfl
    · simp (config := { decide := true }) only [↓reduceIte, State.becomeFollower]
      exact ⟨_, rfl⟩
    · simp (config := { decide := true }) only [↓reduceIte]
      by_cases ht : S1.tn.has (nameOf i) = true
      · have hmem : nameOf i ∈ S1.tn := by simpa [SSet.has] using ht
        obtain ⟨m, hm, hty, hdst⟩ := hS1.tn _ hmem
        have hfound : (S1.msgs.any fun m => m.type == go!"timeoutnow" && m.dst == S1.name k) = true := by
          rw [List.any_eq_true]
          refine ⟨m, hm, ?_⟩
          simp [hty, hdst, State.name, get!_of hN.1]
        simp only [ht, ↓reduceIte, State.timeoutNow, hfound, Bool.not_true, Bool.false_eq_true]
        exact ⟨_, rfl⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, State.becomeCandidate]
        exact ⟨_, rfl⟩
  have hrole : (setStr S1.role k r)[k]? = some r := by
    unfold setStr; rw [setAt_nat]; exact set_get?_self hN.2.2.2.2.2.2.2.2.2.1
  have htrack := track_noCommit (s := S1) (ns := { S1 with role := setStr S1.role k r, transfer := tr })
    (n := nameOf i) hE (commitRecOf_none hE (by decide) (by decide) (by decide) (by decide)) hidx
    (by decide) (by decide)
    (by intro h; exact hrl (by rw [← h.2]; exact (get!_of hrole).symm))
    (by rw [entriesEqual_ne_false rfl]; rfl) (by rw [entriesEqual_ne_false rfl]; rfl)
    (Int.lt_irrefl _) (by rw [show ({ S1 with role := setStr S1.role k r, transfer := tr } : State).snap = S1.snap
      from rfl, get!_of hN.2.2.2.2.2.2.1]; exact isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show ({ S1 with role := setStr S1.role k r, transfer := tr } : State).snap = S1.snap from rfl,
      show ({ S1 with role := setStr S1.role k r, transfer := tr } : State).base = S1.base from rfl,
      get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  have htn : S1.stepTn (nameOf i) go!"role" (atNode (nameOf i) (evRole r)) =
      .ok (if r = candidate then setRemove S1.tn (nameOf i) else S1.tn) := by
    simp (config := { decide := true }) only [State.stepTn, hR, str_beq, ev_ok_bind, ev_pure, andM_true,
      andM_false, Bool.false_eq_true, ↓reduceIte, decide_false]
    by_cases hc : r = candidate
    · simp only [candidate] at hc ⊢; simp [hc]
    · simp only [candidate] at hc ⊢; simp [hc]
  have hst := step_ok hE (by decide) hb hn (replied_local hE (by decide) (by decide) (by decide) (by decide))
    htrack htn hidx (stepJunk_same hE (by decide) (by decide) (by intro h; exact absurd h (by decide))) hno
  refine ⟨_, _, hst, ?_, ?_⟩
  · -- nothing violated: the leaders, the votes and `viol` are kept
    have h := hS1.violated
    unfold HraftCheck.violated at h ⊢
    exact h
  · apply Sim.frame hS1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro n hn'
      by_cases hc : r = candidate
      · simp only [hc, ↓reduceIte] at hn'
        unfold setRemove at hn'
        split at hn'
        · exact Or.inl hn'
        · exact Or.inl (List.mem_filter.1 hn').1
      · simp only [hc, ↓reduceIte] at hn'
        exact Or.inl hn'
    · intro j; by_cases hj : j = i
      · subst hj; rw [upd_self]
      · rw [upd_ne _ _ hj]
    · intro j w hw; by_cases hj : j = i
      · subst hj; rw [upd_self]; exact hw
      · rw [upd_ne _ _ hj]; exact hw
    · intro j hj
      by_cases hji : j = i
      · subst hji
        refine ⟨k, ?_⟩
        rw [upd_self]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12⟩ := hN
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hrole, a11, a12⟩
      · obtain ⟨k', hN'⟩ := hS1.nodes j hj
        have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji
        refine ⟨k', ?_⟩
        rw [upd_ne _ _ hji]
        apply SimNode.frame hN'
        all_goals first
          | rfl
          | (show (setStr S1.role k r)[k']? = S1.role[k']?
             unfold setStr; rw [setAt_nat]; exact set_get?_ne _ _ hne)

theorem sim_noStep : sim_noStep.law := by
  intro cfg S σ V i ev hS hP hi hkind hfE hbad hfK
  apply takes_of_step (fun S2 => Sim cfg S2 σ V) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hbad' : (atNode (nameOf i) ev).bad = 0 := hbad
  have hE : (atNode (nameOf i) ev).e_ = .ok ev.e := e_ok (atNode_need hfE) hbad'
  have hn : (atNode (nameOf i) ev).node_ = .ok (nameOf i) := node_ok (atNode_node _ _) hbad'
  have hK : (atNode (nameOf i) ev).kind_ = .ok ev.kind := kind_ok (atNode_need hfK) hbad'
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hN.2.1]
  -- the report's kind
  have hcase : (ev.e = go!"rpc.fail") ∨ (ev.e = go!"rpc.recv" ∧ ev.kind = go!"timeoutnow") := by
    rcases hkind with h | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  have hne : ∀ x, x ∈ [go!"End", go!"boot", go!"stable.set", go!"log.store", go!"log.delete", go!"role",
      go!"rpc.send", go!"rpc.reply", go!"rpc.return", go!"fsm.apply", go!"snap.store"] → ev.e ≠ x := by
    intro x hx e
    rcases hcase with h | ⟨h, _⟩ <;> rw [h] at e <;> subst e <;> revert hx <;> decide
  have b_End := beq_false_of_ne (hne go!"End" (by simp))
  have b_boot := beq_false_of_ne (hne go!"boot" (by simp))
  have b_stable_set := beq_false_of_ne (hne go!"stable.set" (by simp))
  have b_log_store := beq_false_of_ne (hne go!"log.store" (by simp))
  have b_log_delete := beq_false_of_ne (hne go!"log.delete" (by simp))
  have b_role := beq_false_of_ne (hne go!"role" (by simp))
  have b_rpc_send := beq_false_of_ne (hne go!"rpc.send" (by simp))
  have b_rpc_reply := beq_false_of_ne (hne go!"rpc.reply" (by simp))
  have b_rpc_return := beq_false_of_ne (hne go!"rpc.return" (by simp))
  have b_fsm_apply := beq_false_of_ne (hne go!"fsm.apply" (by simp))
  have b_snap_store := beq_false_of_ne (hne go!"snap.store" (by simp))
  have hb : S1.bind (atNode (nameOf i) ev) = .ok (some S1) := by
    unfold State.bind
    simp only [hE, ev_ok_bind, b_End, b_boot, b_stable_set, b_log_store, b_log_delete, b_role, b_rpc_send, b_rpc_reply, b_rpc_return, b_fsm_apply, b_snap_store, Bool.false_eq_true, ↓reduceIte]
    rcases hcase with h | ⟨h, _⟩ <;> simp [h]
  have hr : S1.replied S1 (atNode (nameOf i) ev) = .ok S1 := by
    unfold State.replied State.repliedDone State.repliedPending
    simp only [hE, hK, ev_ok_bind, beq_false_of_ne (hne go!"rpc.reply" (by simp)),
      beq_false_of_ne (hne go!"rpc.send" (by simp)), beq_false_of_ne (hne go!"boot" (by simp)), andM_false,
      Bool.false_eq_true, ↓reduceIte, ev_pure]
    rcases hcase with h | ⟨h, hk⟩
    · simp (config := { decide := true }) [h]
    · simp (config := { decide := true }) [h, hk]
  have htrack := track_noCommit (s := S1) (ns := S1) (n := nameOf i) hE
    (commitRecOf_none hE (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))) hidx
    (hne _ (by simp)) (by intro h; rcases hcase with h' | ⟨h', _⟩ <;> rw [h'] at h <;> revert h <;> decide)
    (by intro h; exact h.1 h.2) (by rw [entriesEqual_ne_false rfl]; rfl) (by rw [entriesEqual_ne_false rfl]; rfl)
    (Int.lt_irrefl _) (by rw [get!_of hN.2.2.2.2.2.2.1]; exact isPrefix_nil _) (entriesEqual_refl _)
    (by rw [get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide) (Int.lt_irrefl _)
  have htn : S1.stepTn (nameOf i) ev.e (atNode (nameOf i) ev) =
      .ok (if ev.e = go!"rpc.recv" then setAdd S1.tn (nameOf i) else S1.tn) := by
    unfold State.stepTn
    rcases hcase with h | ⟨h, hk⟩
    · simp (config := { decide := true }) [h]
    · simp (config := { decide := true }) [h, hK, hk]
  have hj := stepJunk_same (s := S1) (n := nameOf i) (k := k) hE (hne _ (by simp)) (hne _ (by simp))
    (by intro h; exact absurd h (hne _ (by simp)))
  obtain ⟨notes, hno⟩ : ∃ notes, S1.notes (nameOf i) (atNode (nameOf i) ev) = .ok notes := by
    simp only [State.notes, State.electing, hE, ev_ok_bind, beq_false_of_ne (hne go!"rpc.send" (by simp)),
      beq_false_of_ne (hne go!"role" (by simp)), beq_false_of_ne (hne go!"stable.set" (by simp)),
      beq_false_of_ne (hne go!"snap.store" (by simp)), beq_false_of_ne (hne go!"log.delete" (by simp)),
      beq_false_of_ne (hne go!"boot" (by simp)), beq_false_of_ne (hne go!"rpc.reply" (by simp)),
      replaces_false hE (hne _ (by simp)), andM_false, Bool.false_eq_true, ↓reduceIte, ev_pure]
    exact ⟨_, rfl⟩
  have hst := step_ok hE (hne _ (by simp)) hb hn hr htrack htn hidx hj hno
  refine ⟨_, _, hst, ?_, ?_⟩
  · have h := hS1.violated
    unfold HraftCheck.violated at h ⊢
    exact h
  · apply Sim.frame hS1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro n hn'
      by_cases hc : ev.e = go!"rpc.recv"
      · simp only [hc, ↓reduceIte] at hn'
        rcases (mem_setAdd _ _ _).1 hn' with h | h
        · exact Or.inl h
        · right
          rcases hkind with h' | ⟨_, _, htok⟩
          · rw [h'] at hc; exact absurd hc (by decide)
          · have htok' := hfr.2.2.2 _ htok
            refine ⟨_, htok', rfl, h.symm⟩
      · simp only [hc, ↓reduceIte] at hn'
        exact Or.inl hn'
    · intro j; rfl
    · intro j w hw; exact hw
    · intro j hj
      obtain ⟨k', hN'⟩ := hS1.nodes j hj
      exact ⟨k', by apply SimNode.frame hN' <;> rfl⟩

end HraftSim
end EtcdGrove
end Perennial
