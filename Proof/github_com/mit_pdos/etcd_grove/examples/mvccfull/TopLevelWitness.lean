/- Lean-first (no Rocq counterpart).

# `mvccfull`: its top-level statement's premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): the statement of
`Spec/github_com/mit_pdos/etcd_grove/examples/mvccfull/TopLevelRobustness.lean` has premises that hold
together with `Robust`'s antecedents: the directory `r = /w` (a root), the machine's file system that
root alone, empty (`GooseLang/Ext/Fs/Start.lean`) (P3, 2026-11-24: that `r` fits and the run's file names
are free are no longer premises, the program checks them; the etcd file semantics `etcdFsSem` keeps the default `initLocal`, so `Robust` itself does not ask
`FsInit`: `Hfs` is a premise of its own here, witnessed by `fsInit_fsOneRoot`). Left out:
`HEnv` (`EtcdVerifyOff`, over the opaque value `etcdVerifyEnv`: no Lean proof can establish it, but its
value predicate holds of the unset variable, `etcdVerifyOffValue_unset`; `etc/premise-witness-baseline.txt`);
`Hsort`, an Iris contract, is left out by `assumption_sat%` itself. Checked by `etc/premise-witness.py`.

The `fips140` premise (an opaque fact about the run's environment, `crypto.fips140.godebugFips140`)
is the witnesses' hypothesis `hfips`: the premises hold together when the setting is unset or `off`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.mvccfull.TopLevelRobustness
public import GooseLang.Ext.Fs.Start

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove


open Iris Iris.BI
attribute [local instance] etcdFsExts etcdFsExtsSemantics etcdFsExtsInterp etcdFsExts_hasIdIssue etcdFsExts_hasClock

open Robustness Fs

theorem mvccfull_robust.premisesSat
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    assumption_sat% mvccfull_robust.spec := by
  intros
  have hr : RootForm (slashB :: go!"w") := rootForm_one _ (by decide)
  exact ⟨slashB :: go!"w", freshState ((∅ : IdIssueState), fsOneRoot (slashB :: go!"w"), ((), default, ())),
    ⟨((), (), ((), default, ())), ∅⟩, fsInit_fsOneRoot _ hr, rfl, rfl, 0, List.mem_singleton.2 rfl,
    hfips, (robustStart_one (σ := freshState ((∅ : IdIssueState), fsOneRoot (slashB :: go!"w"), ((), default, ())))
      (g := ⟨((), (), ((), default, ())), ∅⟩) (fresh_freshState _) (by exts_init)
      (by first
        | exts_init
        | exact ⟨trivial, fsInit_fsOneRoot _ hr, trivial, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩
        | exact ⟨trivial, fsInit_fsOneRoot _ hr, trivial, trivial⟩
        | exact ⟨trivial, fsInit_fsOneRoot _ hr, ⟨trivial, trivial⟩⟩
        | exact ⟨trivial, fsInit_fsOneRoot _ hr, trivial⟩)).1⟩

end EtcdGrove
end Perennial

end
