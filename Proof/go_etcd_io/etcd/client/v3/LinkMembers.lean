/-
**The members' lemmas of the `*kv`'s calls, linked** (D44, 2026-10-25): `kv.Do.wp_members`,
`kv.Put.wp_members`, ... (`KVMembers.lean`'s statements; since 2026-10-28, the auth plan's E3zc, with
the generic `kv.Do.wp_proofGeneric`, `kv.Put.wp_proofGeneric`, ... their callees, proved in the functions' `Proof` files)
instantiated with their callees' results (`Link.lean`'s), as `etc/gen-link.py` does for the
functions' specs. What the results about the server's own model use (`ServerKV*.lean`,
`Results.lean`'s `client_*_any`): a member's reply, with what it says of its server. Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI go_etcd_io.etcd.client.v3 go_etcd_io.etcd.api.v3

section links_members
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem v3.kv.wp_DoG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Do.specG (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Do.wp_proofGeneric v3.Op.wp_IsSortOptionValid v3.Op.wp_toRangeRequest
    v3.retryKVClient.wp_Range v3.retryKVClient.wp_Put v3.retryKVClient.wp_DeleteRange
    v3.wp_ContextError v3.Op.wp_toTxnRequestO v3.retryKVClient.wp_Txn

theorem v3.kv.wp_DeleteG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Delete.specG (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Delete.wp_proofGeneric v3.wp_OpDelete v3.kv.wp_DoG v3.wp_ContextError

theorem v3.kv.wp_DeleteGE [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Delete.specGE (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Delete.wp_proofGenericE v3.wp_OpDelete v3.kv.wp_DoG v3.wp_ContextError

theorem v3.kv.wp_GetG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Get.specG (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Get.wp_generic v3.wp_NewOp v3.kv.wp_DoG v3.wp_ContextError

theorem v3.kv.wp_PutG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Put.specG (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Put.wp_proofGeneric v3.wp_OpPut v3.kv.wp_DoG v3.wp_ContextError

theorem v3.txn.wp_CommitG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.txn.Commit.specG (GF := GF) (hG := hG) :=
  EtcdGrove.txn.Commit.wp_proofGeneric v3.retryKVClient.wp_Txn v3.wp_ContextError

theorem v3.kv.wp_CompactG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Compact.specG (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Compact.wp_proofGeneric v3.wp_OpCompact v3.CompactOp.wp_toRequest
    v3.retryKVClient.wp_Compact v3.wp_ContextError

theorem v3.kv.wp_CompactGE [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Compact.specGEFor (GF := GF) (hG := hG) false :=
  EtcdGrove.kv.Compact.wp_proofGenericEFor false v3.wp_OpCompact v3.CompactOp.wp_toRequest
    v3.retryKVClient.wp_Compact v3.wp_ContextError

theorem v3.kv.wp_DoM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Do.specM (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Do.wp_members v3.Op.wp_IsSortOptionValid v3.Op.wp_toRangeRequest
    v3.retryKVClient.wp_Range v3.retryKVClient.wp_Put v3.retryKVClient.wp_DeleteRange
    v3.wp_ContextError v3.Op.wp_toTxnRequestO v3.retryKVClient.wp_Txn

theorem v3.kv.wp_DeleteM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Delete.specM (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Delete.wp_members v3.kv.wp_DeleteG

theorem v3.kv.wp_GetM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Get.specM (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Get.wp_members v3.kv.wp_GetG

theorem v3.kv.wp_PutM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Put.specM (GF := GF) (hG := hG) :=
  EtcdGrove.kv.Put.wp_members v3.kv.wp_PutG

theorem v3.txn.wp_CommitM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.txn.Commit.specM (GF := GF) (hG := hG) :=
  EtcdGrove.txn.Commit.wp_members v3.retryKVClient.wp_Txn v3.wp_ContextError

theorem v3.txn.wp_CommitMW [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.txn.Commit.specMW (GF := GF) (hG := hG) :=
  EtcdGrove.txn.Commit.wp_membersW v3.retryKVClient.wp_Txn v3.wp_ContextError

end links_members

end client
end EtcdGrove
end Perennial
