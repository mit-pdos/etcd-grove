/- Lean-first (no Rocq counterpart).

`RunContract(cfg)` (`nodecontract.go`, #64 M5): `Run` in contract mode: it listens on its address, starts the
replica (`StartNodeContract`) and accepts connections forever (`ContractNode.accept`). The spec is `Run.spec`'s
(see its header), at the same seams. Partial correctness: it never returns.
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
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev RunContract.spec (F : KvFacts GF) (rep : Loc → w64 → IProp GF)
    (cf : GoInterface → List w8 → IProp GF)
    (S : w64 → GoString → github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Options → GMap w64 GoString → IProp GF) : Prop :=
  ∀ (cfg : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.NodeConfig) (M : GMap w64 GoString)
    (a : GoString) (eof ed : GoInterface),
  M !! cfg.ID' = some a →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗
      cfg.Addrs' ↦$□ M ∗ addrProto a (kvP F cfg.ID') (kvQ F cfg.ID') ∗
      S cfg.ID' cfg.Dir' cfg.Opts' M ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      context.isClosedchanInit }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.RunContract)) (Val #cfg))
  {{ RET #(); True }}

end spec

end kvraft
end EtcdGrove
end Perennial
