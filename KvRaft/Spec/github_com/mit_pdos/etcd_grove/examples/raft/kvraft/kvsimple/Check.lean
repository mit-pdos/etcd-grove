/-
`Check(d)` (kvsimple.go): the checker's machine; it returns (never panics). Its resources are needed
only if the deployment is well formed (otherwise `Check` returns at once): the store's invariant, the
client's half of the store's state (empty), the op counter at `0` and the replicas' protocols, any
`ReqConf` payload one the protocol takes.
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
abbrev Check.spec : Prop :=
  ∀ (γ : KdNames) (cf : List w8 → Prop) (d : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Deployment)
    (ls : List GoString),
  (∀ pl, cf pl) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ∗
      d.Replicas' ↦*□ ls ∗ raft_kvcheck.connGlobals ∗
      (⌜wellFormed ls d.Voters' d.Dir' = true⌝ -∗
        rkvInv γ ∗ rkvVal γ raft_kvreconf.kvEmpty ∗ ghostVar γ.r.opn (1 : Qp).half (W64 0) ∗
        raft_kvcheck.addrsProto (kvFacts γ cf) ls) }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Check)) (Val #d))
  {{ RET #(); True }}

end spec

end raft_kvsimple
end EtcdGrove
end Perennial
