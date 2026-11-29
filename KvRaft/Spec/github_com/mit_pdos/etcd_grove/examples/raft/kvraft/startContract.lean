/- Lean-first (no Rocq counterpart).

`startContract(cfg, stats, newT)` (`nodecontract.go`, #64 M5): `start` with the replica in contract mode
(`newReplicaContract`); the spec is `start.spec`'s, over `startLawC` (`ContractDefs.lean`), `startLaw` for
`startContract`. Proved at the store's seams (`kvRep`, `kvNodeStart`), as `start`.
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
abbrev startContract.spec (F : KvFacts GF) (AP : w64 → GoString → IProp GF) (rep : Loc → w64 → IProp GF) (stp : NodeStopper GF)
    (S : w64 → GoString → github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Options → GMap w64 GoString → IProp GF) (γ : Cluster) (N : Namespace) : Prop :=
  ∀ (cfg : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.NodeConfig) (M : GMap w64 GoString),
  ⊢ startLawC F AP rep stp cfg M (S cfg.ID' cfg.Dir' cfg.Opts' M) γ N

end spec

end kvraft
end EtcdGrove
end Perennial
