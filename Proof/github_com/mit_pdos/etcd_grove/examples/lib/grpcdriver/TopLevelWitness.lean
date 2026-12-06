/- Lean-first (no Rocq counterpart).

# `lib/grpcdriver`: its top-level statement's premises can hold

`grpcdriver_robust.premisesSat` (`Robustness/AssumptionSat.lean`): two fresh machines with the net
extension's initial local state and the root `/tmp` (`fsOneRoot`, #80: the machines run over
`NetFs.kvraftExts`), the empty global state, and the deployment's address valid and
distinct (by `decide`), as net/rpc's driver's witness.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.TopLevelRobustness
public import Robustness.AssumptionSat
public import GooseLang.Ext.Fs.Start

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver

open Iris Iris.BI Net
attribute [local instance] NetFs.kvraftExts NetFs.kvraftExtsSemantics NetFs.kvraftExtsInterp
  NetFs.kvraftExts_hasNet NetFs.kvraftExts_hasFs NetFs.kvraftExts_hasClock

open Robustness Fs

/-- The witness machines' root, a root's form. -/
theorem tmpDir_rootForm : RootForm go!"/tmp" :=
  ⟨[go!"tmp"], by simp, by decide, by decide⟩

theorem grpcdriver_robust.premisesSat : assumption_sat% grpcdriver_robust.spec := by
  intros
  have hs : ∀ m, m ∈ [] ++ system (freshState ((default : Net.NetLocal), (fsOneRoot go!"/tmp", ((), default, ()))))
      (freshState ((default : Net.NetLocal), (fsOneRoot go!"/tmp", ((), default, ())))) →
      m.2 = freshState ((default : Net.NetLocal), (fsOneRoot go!"/tmp", ((), default, ()))) := by
    simp [system]
  refine ⟨freshState ((default : Net.NetLocal), (fsOneRoot go!"/tmp", ((), default, ()))),
    freshState ((default : Net.NetLocal), (fsOneRoot go!"/tmp", ((), default, ()))),
    (⟨((default : Net.NetGlobal), ((), ((), default, ()))), ∅⟩ : GlobalState),
    ⟨by unfold grpcAddrs; decide, by unfold grpcAddrs; decide, rfl,
      fun m hm => by rw [hs m (by simpa using hm)]; rfl⟩,
    -- (env80; #80: the Linux extension's) every machine's files start as `fsOneRoot`, whose environment is empty
    fun m hm => by rw [hs m (by simpa using hm)]; rfl,
    robustStart_same hs (fresh_freshState _) (by exts_init)
      ⟨rfl, fsInit_fsOneRoot _ tmpDir_rootForm, trivial, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩⟩

end github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver
end Perennial

end
