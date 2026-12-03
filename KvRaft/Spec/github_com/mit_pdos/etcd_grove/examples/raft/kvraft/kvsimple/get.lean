/-
`get(d, k)` (kvsimple.go): the store's Get of `k` through the log, operation id 2, so at the op
counter `1` (the checker's only Get, after its Put): it returns `k`'s value in the client's state.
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
abbrev get.spec : Prop :=
  ∀ (γ : KdNames) (cf : List w8 → Prop) (d : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Deployment)
    (ls : List GoString) (k : GoString) (x : raft_kvreconf.KVMap),
  (k.length : Int) < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ∗
      isClient (kvFacts γ cf) d.Replicas' ls ∗ rkvInv γ ∗
      ghostVar γ.r.opn (1 : Qp).half (W64 1) ∗ rkvVal γ x }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.get)) (Val #d)) (Val #k))
  {{ (r : GoString), RET #r; ⌜r = x k⌝ ∗ ghostVar γ.r.opn (1 : Qp).half (W64 2) ∗ rkvVal γ x }}

end spec

end raft_kvsimple
end EtcdGrove
end Perennial
