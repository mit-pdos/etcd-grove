/- Lean-first (no Rocq counterpart).

# `osfs/walfs`: its top-level statements' premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): the premises of `seglog_crash_robust`,
`dirswap_crash_robust` and `crash_robust` hold together with `Robust`'s antecedents: the directory
`/w`, the machine's file system that root alone, empty (`GooseLang/Ext/Fs/Start.lean`), so that nothing
is below it (no `wal`, `seg` or `seg.tmp`: `fsOneRoot_entry`, `fsOneRoot_lookup_append`). Checked by
`etc/premise-witness.py`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.osfs.walfs.TopLevelRobustness
public import GooseLang.Ext.Fs.Start

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace osfs_walfs


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs DSBase DS
attribute [local instance] fsExts fsExtsSemantics fsExtsInterp fsExts_hasFs fsExtsCrashInterp fsExts_hasClock

open Robustness Fs

theorem seglog_crash_robust.premisesSat : assumption_sat% seglog_crash_robust.spec := by
  intros
  have hr : RootForm (slashB :: go!"w") := rootForm_one _ (by decide)
  exact ⟨freshState (fsOneRoot (slashB :: go!"w"), ((), default, ())), ⟨((), ((), default, ())), ∅⟩, slashB :: go!"w",
    fsInit_fsOneRoot _ hr, ⟨0, List.mem_singleton.2 rfl⟩, 0,
    (robustStart_one (σ := freshState (fsOneRoot (slashB :: go!"w"), ((), default, ()))) (g := ⟨((), ((), default, ())), ∅⟩)
      (fresh_freshState _) (by exts_init) (by exact ⟨fsInit_fsOneRoot _ hr, trivial, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)).2⟩

theorem dirswap_crash_robust.premisesSat : assumption_sat% dirswap_crash_robust.spec := by
  intros
  have hr : RootForm (slashB :: go!"w") := rootForm_one _ (by decide)
  exact ⟨freshState (fsOneRoot (slashB :: go!"w"), ((), default, ())), ⟨((), ((), default, ())), ∅⟩, slashB :: go!"w", 0,
    fsInit_fsOneRoot _ hr, List.mem_singleton.2 rfl, Or.inl (DS.safeT_none (fsOneRoot_entry _ _ _)), 0,
    (robustStart_one (σ := freshState (fsOneRoot (slashB :: go!"w"), ((), default, ()))) (g := ⟨((), ((), default, ())), ∅⟩)
      (fresh_freshState _) (by exts_init) (by exact ⟨fsInit_fsOneRoot _ hr, trivial, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)).2⟩

theorem crash_robust.premisesSat : assumption_sat% crash_robust.spec := by
  intros
  have hr : RootForm (slashB :: go!"w") := rootForm_one _ (by decide)
  have h0 : ∀ b, (fsOneRoot (slashB :: go!"w")).lookup (child (slashB :: go!"w") b) = none :=
    fun b => fsOneRoot_lookup_append _ _ (List.cons_ne_nil _ _)
  exact ⟨freshState (fsOneRoot (slashB :: go!"w"), ((), default, ())), ⟨((), ((), default, ())), ∅⟩, slashB :: go!"w",
    fsInit_fsOneRoot _ hr, ⟨0, List.mem_singleton.2 rfl⟩,
    ⟨fun J h => absurd ((h0 _).symm.trans h) (by simp),
     fun J h => absurd ((h0 _).symm.trans h) (by simp)⟩,
    fun k h => absurd ((h0 _).symm.trans h) (by simp), 0,
    (robustStart_one (σ := freshState (fsOneRoot (slashB :: go!"w"), ((), default, ()))) (g := ⟨((), ((), default, ())), ∅⟩)
      (fresh_freshState _) (by exts_init) (by exact ⟨fsInit_fsOneRoot _ hr, trivial, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)).2⟩

end osfs_walfs
end EtcdGrove
end Perennial

end
