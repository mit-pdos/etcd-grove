/-
Lean-first (no Rocq counterpart).

# The refinement to Antithesis's binding: `apply` (#33 S4, the invariant phase)

`antSim_apply` (`Stmts.lean`): the committed entries of a node's `Ready` are reported
(`drain`, `evApply`) and taken (`ApplyEv`, B 598-609): after the `GC` steps due (`antSim_gc`),
they start right after what was handed out (C1: `delivered ++ ce` a prefix of the log, whose
indices are its positions), end within the commit index, which is within `chain` and agrees with it
(C3), and are the log's entries there; `memCommit` is the commit index (no queued write), so no
`ApplyBeyondCommit`. `ApplyEv` sets `lastApplied[n]` to their end and clears the announced write,
which C1 and C3 then hold of.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Boot
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Scope

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

/-! ## Entries compared and sliced -/

theorem value_equal_self (v : Value) : v.equal v = .ok true := by
  unfold Value.equal
  cases v.isRec <;> simp [epure]

theorem entry_equal_self (e : Entry) : e.equal e = .ok true := by
  unfold Entry.equal
  simp [value_equal_self]

theorem entriesEqualAux_self : ∀ a : List Entry, entriesEqualAux a a = .ok true
  | [] => rfl
  | e :: xs => by
    unfold entriesEqualAux
    simp only [entry_equal_self, eok_bind, Bool.not_true, Bool.false_eq_true, ite_false]
    exact entriesEqualAux_self xs

theorem entriesEqual_self (a : List Entry) : entriesEqual a a = .ok true := by
  unfold entriesEqual
  simp [entriesEqualAux_self]

/-- `SubSeq(s, d + 1, d + c)` of naturals within `s`. -/
theorem subSeq_nat (s : List Entry) (d c : Nat) (h : d + c ≤ s.length) :
    subSeq s ((d : Int) + 1) ((d : Int) + c) = .ok ((s.drop d).take c) := by
  unfold subSeq
  by_cases hc : c = 0
  · subst hc
    have h1 : (d : Int) + 1 > (d : Int) + ((0 : Nat) : Int) := by omega
    simp only [h1, ite_true, epure, List.take_zero]
  · have h1 : ¬ ((d : Int) + 1 > (d : Int) + c) := by omega
    have h2 : ¬ ((d : Int) + 1 < 1 ∨ (d : Int) + c > (s.length : Int)) := by omega
    simp only [h1, h2, ite_false, epure]
    have e1 : ((d : Int) + 1 - 1).toNat = d := by omega
    have e2 : ((d : Int) + c - ((d : Int) + 1) + 1).toNat = c := by omega
    rw [e1, e2]

section apply
variable [GooseExts]

theorem logOf_length (l : List EntryM) : (logOf l).length = l.length := List.length_map _

/-- What `ApplyEv` leaves: `lastApplied[n]` at the entries' end, the announced write cleared. -/
def applyS (S : State) (n : Nat) (last : Int) : State :=
  { S with lastApplied := S.lastApplied.set n last, undo := S.undo.set n none, i := S.i + 1 }

theorem apply_eq {R : RunCfg} {S : State} (n : Fin R.N) (v : NodeView) (hc : S.cfg = R.cfg) (hce : v.ce ≠ [])
    (hla : S.lastApplied[n.val]! = (v.delivered.length : Int))
    (hlg : S.log[n.val]! = logOf v.dur.log) (hidx : LogIdx v.dur.log)
    (hpre : v.delivered ++ v.ce <+: v.dur.log)
    (hch : ((v.delivered ++ v.ce).length : Int) ≤ S.chain.length)
    (hag : S.chain.take (v.delivered ++ v.ce).length = (S.log[n.val]!).take (v.delivered ++ v.ce).length)
    (hq : S.queue[n.val]! = [])
    (hmc : ((v.delivered ++ v.ce).length : Int) ≤ S.commitIndex[n.val]!) :
    S.step (evApply (nodeId n) v.byE v.ce) =
      .ok (some (applyS S n.val ((v.delivered ++ v.ce).length : Int))) := by
  obtain ⟨e0, ce', hce'⟩ : ∃ e0 ce', v.ce = e0 :: ce' := by
    cases h : v.ce with
    | nil => exact absurd h hce
    | cons a b => exact ⟨a, b, rfl⟩
  obtain ⟨tl, htl⟩ := hpre
  have hlog : v.dur.log = v.delivered ++ v.ce ++ tl := htl.symm
  have hd : (v.delivered.length : Nat) < v.dur.log.length := by
    rw [hlog, hce']; simp
  have he0 : v.dur.log[v.delivered.length]? = some e0 := by
    rw [hlog, hce']; simp
  have hfirst : firstOf v.ce = (v.delivered.length : Int) + 1 := by
    rw [hce']; unfold firstOf; exact hidx _ _ he0
  have hlen : ((v.delivered ++ v.ce).length : Int) = (v.delivered.length : Int) + v.ce.length := by
    simp
  have hlast : (v.delivered.length : Int) + 1 + ((logOf v.ce).length : Int) - 1 =
      ((v.delivered ++ v.ce).length : Int) := by
    rw [logOf_length, hlen]; omega
  have hlogn : ((v.delivered ++ v.ce).length : Int) ≤ ((S.log[n.val]!).length : Int) := by
    rw [hlg, logOf_length, hlog]; simp only [List.length_append]; omega
  have hs1 : subSeq S.chain 1 ((v.delivered ++ v.ce).length : Int) =
      .ok (S.chain.take (v.delivered ++ v.ce).length) := by
    have := subSeq_nat S.chain 0 (v.delivered ++ v.ce).length (by omega)
    simpa using this
  have hs2 : subSeq (S.log[n.val]!) 1 ((v.delivered ++ v.ce).length : Int) =
      .ok ((S.log[n.val]!).take (v.delivered ++ v.ce).length) := by
    have := subSeq_nat (S.log[n.val]!) 0 (v.delivered ++ v.ce).length (by omega)
    simpa using this
  have hs3 : subSeq (S.log[n.val]!) ((v.delivered.length : Int) + 1) ((v.delivered ++ v.ce).length : Int) =
      .ok (logOf v.ce) := by
    have := subSeq_nat (S.log[n.val]!) v.delivered.length v.ce.length (by
      have : (v.delivered ++ v.ce).length ≤ (S.log[n.val]!).length := by exact_mod_cast hlogn
      simpa using this)
    rw [hlen, this, hlg, hlog]
    unfold logOf
    rw [← List.map_drop, ← List.map_take]
    simp
  have hmem : S.memCommit n.val = .ok (S.commitIndex[n.val]!) := by
    unfold State.memCommit; rw [hq]; rfl
  unfold State.step
  simp (config := { decide := true }) only [evApply, idx_name hc, State.bind, State.applyEv, eok_bind,
    epure, ite_true, ite_false, need, Bool.false_eq_true, bne_self_eq_false, hfirst, hla, hlast]
  have hnot : ¬ (((v.delivered ++ v.ce).length : Int) > S.commitIndex[n.val]!) := by omega
  simp only [Bool.false_eq_true, ite_false, eok_bind, hs1, hs2, hag, entriesEqual_self, Bool.not_true,
    hs3, decide_eq_true hlogn, decide_eq_true hch, Bool.and_self, hmem, hnot]
  rfl

end apply

end AntSim
end EtcdGrove
end Perennial
