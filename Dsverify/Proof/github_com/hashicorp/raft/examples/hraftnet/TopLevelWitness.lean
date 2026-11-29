/- Lean-first (no Rocq counterpart).

# Its top-level statement's premises are satisfiable

`premise_sat%` (`Robustness/PremiseSat.lean`): the statements of
`Dsverify/Spec/github_com/hashicorp/raft/examples/hraftnet/TopLevelRobustness.lean` have premises
that hold together with `Robust`'s antecedents, at the kit's old deployment (`kitDeployment`):
`hraft_nocrash_robust` (and its corollary): twelve fresh machines with no listener and no
connection (the statement has no other premise); `hraft_robust` (and its corollary): twelve fresh
machines with no listener, each with a file system whose only root is `/var/lib/hraft`, an empty
directory (`Robustness/FsStart.lean`), and a network with no connection.
Checked by `etc/premise-witness.py`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.TopLevelRobustness
public import Robustness.PremiseSat
public import Robustness.FsStart

@[expose] public section

noncomputable section

set_option maxRecDepth 100000

namespace Perennial
namespace github_com.hashicorp.raft.examples.hraftnet

open Iris Iris.BI Net
section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

open Robustness

theorem hraft_nocrash_robust.premisesSat : premise_sat% hraft_nocrash_robust.spec := by
  intros
  have hs : ∀ m, m ∈ [] ++ hraft_dist.machines hraft_dist.kitDeployment
      (fun _ => freshState ((default : Net.NetLocal), ((), ()))) →
      m.2 = freshState ((default : Net.NetLocal), ((), ())) := by
    simp [hraft_dist.machines]
    rintro a b (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) <;> rfl
  exact ⟨hraft_dist.kitDeployment, fun _ => freshState ((default : Net.NetLocal), ((), ())),
    (⟨((default : Net.NetGlobal), ((), ())), ∅⟩ : GlobalState),
    robustStart_same hs (fresh_freshState _) (by exts_init) (by exts_init)⟩

theorem hraft_nocrash_robust_kit.premisesSat : premise_sat% hraft_nocrash_robust_kit.spec := by
  intros
  have hs : ∀ m, m ∈ ([] : List (Expr × state)) ++
      [(hraft_dist.orchProg hraft_dist.kitDeployment, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.clientProg hraft_dist.kitDeployment 0, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.clientProg hraft_dist.kitDeployment 1, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.clientProg hraft_dist.kitDeployment 2, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.clientProg hraft_dist.kitDeployment 3, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.clientProg hraft_dist.kitDeployment 4, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.serverProg hraft_dist.kitDeployment 0, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.serverProg hraft_dist.kitDeployment 1, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.serverProg hraft_dist.kitDeployment 2, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.serverProg hraft_dist.kitDeployment 3, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.serverProg hraft_dist.kitDeployment 4, freshState ((default : Net.NetLocal), ((), ()))),
       (hraft_dist.serverProg hraft_dist.kitDeployment 5, freshState ((default : Net.NetLocal), ((), ())))] →
      m.2 = freshState ((default : Net.NetLocal), ((), ())) := by
    simp
  exact ⟨fun _ => freshState ((default : Net.NetLocal), ((), ())),
    (⟨((default : Net.NetGlobal), ((), ())), ∅⟩ : GlobalState),
    robustStart_same hs (fresh_freshState _) (by exts_init) (by exts_init)⟩

end nocrash

section crash
open NetFs Fs Robustness
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs

/-- The servers' data directory, a root's form. -/
theorem hraftDataDir_rootForm : RootForm hraftDataDir :=
  ⟨[go!"var", go!"lib", go!"hraft"], by simp, by decide, by decide⟩

theorem hraft_robust.premisesSat : premise_sat% hraft_robust.spec := by
  intros
  have hs : ∀ m, m ∈ hraft_dist.crashServers hraft_dist.kitDeployment
        (fun _ => freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ()))))
      ++ hraft_dist.stableMachines hraft_dist.kitDeployment
        (fun _ => freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))) →
      m.2 = freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ()))) := by
    simp [hraft_dist.crashServers, hraft_dist.stableMachines]
    rintro a b (⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩) <;> rfl
  exact ⟨hraft_dist.kitDeployment, fun _ => freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ()))),
    (⟨((default : Net.NetGlobal), ((), ((), ()))), ∅⟩ : GlobalState),
    fun _ _ => ⟨fsOneRoot_root_mem _, fun c => fsOneRoot_lookup_joinPath _ _ (List.cons_ne_nil _ _)⟩,
    robustStart_same hs (fresh_freshState _) (by exts_init) ⟨rfl, fsInit_fsOneRoot _ hraftDataDir_rootForm, trivial, trivial⟩⟩

theorem hraft_robust_kit.premisesSat : premise_sat% hraft_robust_kit.spec := by
  intros
  have hs : ∀ m, m ∈ [(hraft_dist.rserverProg hraft_dist.kitDeployment 0, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.rserverProg hraft_dist.kitDeployment 1, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.rserverProg hraft_dist.kitDeployment 2, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.rserverProg hraft_dist.kitDeployment 3, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.rserverProg hraft_dist.kitDeployment 4, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.rserverProg hraft_dist.kitDeployment 5, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ()))))] ++
      [(hraft_dist.orchProg hraft_dist.kitDeployment, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.clientProg hraft_dist.kitDeployment 0, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.clientProg hraft_dist.kitDeployment 1, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.clientProg hraft_dist.kitDeployment 2, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.clientProg hraft_dist.kitDeployment 3, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ())))), (hraft_dist.clientProg hraft_dist.kitDeployment 4, freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ()))))] →
      m.2 = freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ()))) := by
    simp
  exact ⟨fun _ => freshState ((default : Net.NetLocal), (fsOneRoot hraftDataDir, ((), ()))),
    (⟨((default : Net.NetGlobal), ((), ((), ()))), ∅⟩ : GlobalState),
    fun _ _ _ => ⟨fsOneRoot_root_mem _, fun c => fsOneRoot_lookup_joinPath _ _ (List.cons_ne_nil _ _)⟩,
    robustStart_same hs (fresh_freshState _) (by exts_init) ⟨rfl, fsInit_fsOneRoot _ hraftDataDir_rootForm, trivial, trivial⟩⟩

end crash

end github_com.hashicorp.raft.examples.hraftnet
end Perennial

end
