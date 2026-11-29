/- Lean-first (no Rocq counterpart).

# `raft/kvraft/cmd/kvraft-contract`: its top-level statement's premises are satisfiable

`premise_sat%` (`Robustness/PremiseSat.lean`): the premises of `kvraft_contract_robust` hold together
with `Robust`'s antecedents, as for kvraft (`raft/kvraft/TopLevelWitness.lean`, whose witness this is
with the contract program): one replica at `10.0.0.1:7001` with one bootstrap voter, every machine
fresh, its file system's only root `/var/lib/kvraft`, an empty directory. Checked by
`etc/premise-witness.py`.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.cmd.kvraft_contract.TopLevelRobustness
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.TopLevelWitness

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace kvraft_contract

open NetFs kvraft
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs

open Robustness Fs

theorem kvraft_contract_robust.premisesSat : premise_sat% kvraft_contract_robust.spec := by
  intros
  refine ⟨oneVoterConfig, go!"/var/lib/kvraft",
    [(go!"10.0.0.1:7001", freshState ((default : Net.NetLocal), (fsOneRoot go!"/var/lib/kvraft", ((), ()))))],
    freshState ((default : Net.NetLocal), (fsOneRoot go!"/var/lib/kvraft", ((), ()))),
    (⟨((default : Net.NetGlobal), ((), ((), ()))), ∅⟩ : GlobalState),
    ?_, robustStart_same (σ := freshState ((default : Net.NetLocal), (fsOneRoot go!"/var/lib/kvraft", ((), ()))))
      ?_ (fresh_freshState _) (by exts_init) ?_⟩
  · intro a σ h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fsOneRoot_root_mem _, fun c => fsOneRoot_lookup_joinPath _ _ (List.cons_ne_nil _ _)⟩
  · intro m hm
    simp at hm
    rcases hm with h | h <;> subst h <;> rfl
  · exact ⟨rfl, fsInit_fsOneRoot _ kvraftDir_rootForm, trivial, trivial⟩

end kvraft_contract
end EtcdGrove
end Perennial
