/-
`WellFormed(d)` (kvsimple.go): `wellFormed` of the deployment's addresses, voters and directory.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Net kvraft go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- See the file header. -/
abbrev WellFormed.spec : Prop :=
  ∀ (d : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Deployment) (dq : DFrac) (ls : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ∗
      d.Replicas' ↦*{dq} ls }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.WellFormed)) (Val #d))
  {{ RET #(wellFormed ls d.Voters' d.Dir'); d.Replicas' ↦*{dq} ls }}

end spec

end raft_kvsimple
end EtcdGrove
end Perennial
