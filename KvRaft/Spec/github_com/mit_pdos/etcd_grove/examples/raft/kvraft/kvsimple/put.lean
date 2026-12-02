/-
`put(d, k, v)` (kvsimple.go): the store's Put of `k := v`, operation id 1, so at the op counter `0`
(the checker's only Put, its first operation), with the client's half of the store's state.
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
abbrev put.spec : Prop :=
  ∀ (γ : KdNames) (cf : List w8 → Prop) (d : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Deployment)
    (ls : List GoString) (k v : GoString) (x : raft_kvreconf.KVMap),
  (k.length : Int) < 2 ^ 61 → (v.length : Int) < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ∗
      isClient (kvFacts γ cf) d.Replicas' ls ∗ rkvInv γ ∗
      ghostVar γ.r.opn (1 : Qp).half (W64 0) ∗ rkvVal γ x }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.put)) (Val #d)) (Val #k)) (Val #v))
  {{ RET #(); ghostVar γ.r.opn (1 : Qp).half (W64 1) ∗
      rkvVal γ (raft_kvreconf.kvNext (W8 1) k v x) }}

end spec

end raft_kvsimple
end EtcdGrove
end Perennial
