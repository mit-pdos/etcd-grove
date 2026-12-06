/- Lean-first (no Rocq counterpart).

# The WAL tester: its top-level statement's premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): `etcd_wal_safe`'s premises hold together with
`Robust`'s antecedents (under the tester's semantics, whose `initLocal` is Perennial's default). The
machine's file system has two roots, the area `/w` (inode 0) and the oracle directory `/o` (inode 1),
both empty, and nothing else (`fsRoots`, `GooseLang/Ext/Fs/Start.lean`): so the first boot's facts
(`tFirst`) hold. Checked by `etc/premise-witness.py`.

The `fips140` premise (an opaque fact about the run's environment, `crypto.fips140.godebugFips140`)
is the witnesses' hypothesis `hfips`: the premises hold together when the setting is unset or `off`.
-/
module

public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.TopLevelRobustness
public import GooseLang.Ext.Fs.Start

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3 Fs WalEnc WalFs

attribute [local instance] fsExts fsExtsInterp tExtsSem tFsSem tFsSemOk tHasFs tHasReflect tHasClock tSat tSatL

open Robustness

/-- The witness's roots: the area and the oracle directory. -/
abbrev tRoots : List GoString := [go!"/w", go!"/o"]

theorem tRoots_init : FsInit (fsRoots tRoots) :=
  fsInit_fsRoots _ (by decide)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact rootForm_one _ (by decide))
    (by decide)

/-- The witness's environment. -/
def tEnv0 : TEnv := ⟨go!"/w", go!"/o", (fsRoots tRoots).fs.roots, 0, 1⟩

theorem etcd_wal_safe.premisesSat
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    assumption_sat% etcd_wal_safe.spec := by
  intros
  exact ⟨freshState (fsRoots tRoots, ((), default, ())), ⟨((), ((), default, ())), ∅⟩, tEnv0,
    tRoots_init, rfl, by decide, by decide, by decide,
    ⟨rfl, (fsRoots_mem _ 0).2 (by decide), fun _ _ => fsRoots_entry _ _ _,
      (fsRoots_mem _ 1).2 (by decide), fsRoots_entry _ _ _, fsRoots_entry _ _ _⟩,
    hfips, (robustStart_one (σ := freshState (fsRoots tRoots, ((), default, ()))) (g := ⟨((), ((), default, ())), ∅⟩)
      (fresh_freshState _) (by exts_init)
      (by first
        | exts_init
        | exact ⟨tRoots_init, trivial, trivial⟩
        | exact ⟨tRoots_init, ⟨trivial, trivial⟩⟩
        | exact ⟨tRoots_init, trivial, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)).2⟩

end etcd_wal
end EtcdGrove
end Perennial

end
