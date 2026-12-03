/-
`reconfigure(c)` (kvsimple.go): one `ReqConf` request of `c`'s change at `c`'s replica, its answer
ignored. Any payload is one the protocol takes (`∀ pl, F.confOk pl`, as kvcheck's `reconfigure`).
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
abbrev reconfigure.spec : Prop :=
  ∀ (F : KvFacts GF) (sl : GoSlice) (ls : List GoString)
    (c : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.configuration),
  (∀ pl, F.confOk pl) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ∗
      isClient F sl ls ∗ configOk c ls }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.reconfigure)) (Val #c))
  {{ RET #(); True }}

end spec

end raft_kvsimple
end EtcdGrove
end Perennial
