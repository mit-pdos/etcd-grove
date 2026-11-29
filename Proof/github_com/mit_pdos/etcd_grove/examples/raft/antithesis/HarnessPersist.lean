/-
Lean-first (no Rocq counterpart). #33 parity B1: the persistence of the run's read-only records
(`HarnessRun.lean`'s `nodeRO`, `antCluster`, `propMinter`) and a node's record out of the
cluster's (`nodeRO_lookup`), which the driver's proofs share.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessRun

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section inst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

instance propMinter_persistent (γ : AntNames) : Persistent (propMinter (GF := GF) γ) := by
  unfold propMinter; infer_instance

instance rdMinter_persistent (γ : AntNames) : Persistent (rdMinter (GF := GF) γ) := by
  unfold rdMinter; infer_instance

end inst

end AntHarness
end EtcdGrove
end Perennial
