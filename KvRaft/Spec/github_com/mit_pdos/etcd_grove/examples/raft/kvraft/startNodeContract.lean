/- Lean-first (no Rocq counterpart).

`startNodeContract(cfg, newT)` (`nodecontract.go`, #64 M5): `startNode` in contract mode: the first incarnation
started by `startContract` (`startLawC` at the resource `R`), the node `isNodeSC` (both start laws: `startLaw`,
which the delegated `Node` methods' `isNodeS` keeps, and `startLawC`, the restart's) wrapped in a
`ContractNode` (`isContractNode`). The spec is `startNode.spec`'s, with `startLawC` in the pre.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ContractDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Net go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev startNodeContract.spec (F : KvFacts GF) (rep : Loc → w64 → IProp GF) (stp : NodeStopper GF) : Prop :=
  ∀ (cfg : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.NodeConfig) (M : GMap w64 GoString) (f : GoFunc) (γ : Cluster) (N : Namespace)
    (AP : w64 → GoString → IProp GF) (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗ cfg.Addrs' ↦$□ M ∗ R ∗ ptCtor F γ N cfg.ID' AP f ∗ stepLaw F γ N cfg.ID' ∗
      ⌜Cluster.trace γ = none⌝ ∗ stopLaw stp cfg M R ∗ startLaw F AP rep stp cfg M R γ N ∗
      startLawC F AP rep stp cfg M R γ N }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.startNodeContract)) (Val #cfg)) (Val #f))
  {{ (nd : Loc), RET #nd; isContractNode F rep stp nd γ N cfg.ID' }}

end spec

end kvraft
end EtcdGrove
end Perennial
