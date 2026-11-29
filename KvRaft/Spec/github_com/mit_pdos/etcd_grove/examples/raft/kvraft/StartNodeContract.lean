/- Lean-first (no Rocq counterpart).

`StartNodeContract(cfg)` (`nodecontract.go`, #64 M5): `StartNode` in contract mode (`startNodeContract` with TCP's
transport): the contract node `nd` (`isContractNode`, `ContractDefs.lean`) with its conf law. The spec is
`StartNode.spec`'s (see its header), at the same seams and start resources `S`.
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
abbrev StartNodeContract.spec (F : KvFacts GF) (rep : Loc → w64 → IProp GF)
    (cf : GoInterface → List w8 → IProp GF) (stp : NodeStopper GF)
    (S : w64 → GoString → github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Options → GMap w64 GoString → IProp GF) : Prop :=
  ∀ (cfg : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.NodeConfig) (M : GMap w64 GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗
      cfg.Addrs' ↦$□ M ∗ S cfg.ID' cfg.Dir' cfg.Opts' M }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.StartNodeContract)) (Val #cfg))
  {{ (nd : Loc), RET #nd; ∃ (γ : Cluster) (N : Namespace),
      isContractNode F rep stp nd γ N cfg.ID' ∗ confLaw F rep cf γ N cfg.ID' }}

end spec

end kvraft
end EtcdGrove
end Perennial
