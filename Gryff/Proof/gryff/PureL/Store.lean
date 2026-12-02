/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureL/Store.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

Unit L: the stores (each replica's register `(val, tag)`) and the frontier.

* `Tag.lt_iff`: the model's `Tag.lt` is `tagLt` on `Tag.toP` (signed fields).
* `overwrite_tag`: `HandleOverwrite` only raises the store, to at least the written tag.
* `step_tag_mono` (`StoreSteps.lean`): **a step never lowers the store**.
* `cut_tag_mono`, `front_mono`: along a run the stores and the frontier only grow.
* `front_le_of_pair`: two stores at most `t` make the frontier at most `t` (used by L1).
-/
module

public import Gryff.Proof.gryff.Pure.LinDefs
public import Gryff.Proof.gryff.PureL.Run
public import Gryff.Proof.gryff.Proto.TagOrder
public import Gryff.Proof.gryff.PureL.StoreSteps

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure

open model kahn proto

/-- Along a run, each replica's store only grows. -/
theorem cut_tag_mono {l : List Label} {c : Cfg gNet} (h : GRun (Cfg.init gNet) l c) (r : Fin 3)
    {k k' : Nat} (hkk : k ≤ k') : tagLe (cutSt l k r).tag.toP (cutSt l k' r).tag.toP := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  clear hkk
  induction d with
  | zero => exact tagLe_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    generalize k + d = k' at ih ⊢
    refine tagLe_trans ih ?_
    cases hn : l[k']? with
    | none =>
      have : l.length ≤ k' := by simpa using hn
      have e : l.take (k' + 1) = l.take k' := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      unfold cutSt; rw [e]; exact tagLe_refl _
    | some x =>
      obtain ⟨r', e⟩ := x
      obtain ⟨s', o, hs, h1, h2, -, -⟩ := grun_label h hn
      by_cases hr : r = r'
      · subst hr; rw [h1]; exact step_tag_mono hs
      · rw [h2 r hr]; exact tagLe_refl _

/-- **The frontier only grows** along a run. -/
theorem front_mono {l : List Label} {c : Cfg gNet} (h : GRun (Cfg.init gNet) l c)
    {k k' : Nat} (hkk : k ≤ k') : tagLe (front l k) (front l k') :=
  frontier3_mono (cut_tag_mono h 0 hkk) (cut_tag_mono h 1 hkk) (cut_tag_mono h 2 hkk)

/-- Two distinct stores at most `t` make the frontier at most `t`. -/
theorem front_le_of_pair {l : List Label} {k : Nat} {t : PTag} {w1 w2 : Fin 3} (hne : w1 ≠ w2)
    (h1 : tagLe (cutSt l k w1).tag.toP t) (h2 : tagLe (cutSt l k w2).tag.toP t) :
    tagLe (front l k) t :=
  frontier3_le_of_pair (st := fun r => (cutSt l k r).tag.toP) hne h1 h2

end Perennial.gryff.pure
