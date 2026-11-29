/-
Lean-first (no Rocq counterpart).

# The refinement to Antithesis's binding: `boot` (#33 S4, the invariant phase)

`antSim_boot` (`Stmts.lean`): a fresh node's `boot` report (`RunCluster`, `evBoot`) is taken
(`Boot`, B 162-194): after the `GC` steps due (`antSim_gc`), `Recovered` holds of the node's own
variables (C1: term 0, no vote, commit 0, an empty log), nothing was applied, the configuration
is `InitConf` (voters `names(3)`, none outgoing). `Boot` resets the node's announced write,
pending message, queues and role (already follower), which C1-C5 hold of trivially.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Init

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

/-- The state `Boot` leaves at node `n` with nothing to recover from an announced write and nothing
applied: the announced write, pending message, queues taken back, the role follower, `lastApplied`
0, the initial configuration. -/
def bootRes (S : State) (n : Nat) : State :=
  { S with undo := S.undo.set n none, pending := S.pending.set n [], queue := S.queue.set n [],
           reads := S.reads.set n [], role := S.role.set n follower, lastApplied := S.lastApplied.set n 0,
           config := S.config.set n S.initConf, confAt := S.confAt.set n 0 }

theorem andM_true (b : EvalM Bool) : AntCheck.andM (.ok true) b = b := by unfold AntCheck.andM; cases b <;> rfl
theorem andM_false (b : EvalM Bool) : AntCheck.andM (.ok false) b = .ok false := rfl
theorem orM_true (b : EvalM Bool) : AntCheck.orM (.ok true) b = .ok true := rfl
theorem orM_false (b : EvalM Bool) : AntCheck.orM (.ok false) b = b := by unfold AntCheck.orM; cases b <;> rfl

theorem confOf_zero (l : List Entry) (c : Conf) : confOf l 0 c = .ok c := rfl
theorem lastConf_zero (l : List Entry) : lastConf l 0 = .ok 0 := rfl

theorem boot_eq [GooseExts] {R : RunCfg} {S : State} (n : Fin R.N) (hc : S.cfg = R.cfg)
    (hct : S.currentTerm[n.val]! = bootT R)
    (hv : S.vote n.val = []) (hci : S.commitIndex[n.val]! = 0) (hl : S.log[n.val]! = logOf (bootLog R)) :
    S.step (evBoot R (nodeId n)) = .ok (some { bootRes S n.val with i := S.i + 1 }) := by
  have hconf : S.initConf = { cin := setOf (namesL R.K), cout := [] } := by
    unfold State.initConf Config.initConf; rw [hc]; rfl
  have hset0 : setOf [] = [] := rfl
  unfold State.step
  cases hb : R.boot
  · have hz : (((logOf (bootLog R)).length : Nat) : Int) = 0 := by simp [logOf_bootLog, hb]
    have ht : termAt (logOf (bootLog R)) 0 = 0 := by simp [logOf_bootLog, hb]; rfl
    have hct' : S.currentTerm[n.val]! = 0 := by rw [hct]; simp [bootT, hb]
    simp (config := { decide := true }) only [evBoot, idx_name hc, State.bind, State.boot, recovered,
      fieldEq, need, hct', hv, hci, hl, eok_bind, epure, ite_true, ite_false, beq_self_eq_true, andM_true,
      orM_true, Bool.not_true, Bool.false_eq_true, confOf_zero, lastConf_zero, hz, ht, hconf, sameConf,
      hset0, Option.isSome_some, Bool.not_false, hb, Int.cast_ofNat_Int]
    simp only [bootRes, hconf]
  · have hz : (((logOf (bootLog R)).length : Nat) : Int) = 1 := by simp [logOf_bootLog, hb]
    have ht : termAt (logOf (bootLog R)) 1 = 1 := by simp [logOf_bootLog, hb]; rfl
    have hct' : S.currentTerm[n.val]! = 1 := by rw [hct]; simp [bootT, hb]
    simp (config := { decide := true }) only [evBoot, idx_name hc, State.bind, State.boot, recovered,
      fieldEq, need, hct', hv, hci, hl, eok_bind, epure, ite_true, ite_false, beq_self_eq_true, andM_true,
      orM_true, Bool.not_true, Bool.false_eq_true, confOf_zero, lastConf_zero, hz, ht, hconf, sameConf,
      hset0, Option.isSome_some, Bool.not_false, hb]
    simp only [bootRes, hconf]

/-! ## Lists set at one position -/

theorem get!_set_self {α : Type} [Inhabited α] {l : List α} {n : Nat} (x : α) (h : n < l.length) :
    (l.set n x)[n]! = x := by
  rw [getElem!_pos (l.set n x) n (by simpa using h), List.getElem_set_self]

theorem get!_set_ne {α : Type} [Inhabited α] (l : List α) {n j : Nat} (x : α) (h : j ≠ n) :
    (l.set n x)[j]! = l[j]! := by
  simp only [getElem!_def, List.getElem?_set_ne (Ne.symm h)]

theorem set_get!_self {α : Type} [Inhabited α] {l : List α} {n : Nat} (h : n < l.length) :
    l.set n l[n]! = l := by
  rw [getElem!_pos l n h]; exact List.set_getElem_self h

section boot
variable [GooseExts]

end boot

end AntSim
end EtcdGrove
end Perennial
