/- Preserve sendable replies from the generated stub through client retries. -/
module

public import Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked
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
private theorem forwardRange [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.retryKVClient.Range.specFor (GF := GF) true :=
  EtcdGrove.retryKVClient.Range.wp_proofFor true v3.wp_withRepeatablePolicy
    (EtcdGrove.kVClient.Range.wp_proofFor true grpc.wp_StaticMethod grpc.ClientConn.wp_Invoke
      pbRangeRequestT_ok pbRangeResponseT_ok)

private theorem forwardPut [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.retryKVClient.Put.specFor (GF := GF) true :=
  EtcdGrove.retryKVClient.Put.wp_proofFor true
    (EtcdGrove.kVClient.Put.wp_proofFor true grpc.wp_StaticMethod grpc.ClientConn.wp_Invoke
      pbPutRequestT_ok pbPutResponseT_ok)

private theorem forwardDeleteRange [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.retryKVClient.DeleteRange.specFor (GF := GF) true :=
  EtcdGrove.retryKVClient.DeleteRange.wp_proofFor true
    (EtcdGrove.kVClient.DeleteRange.wp_proofFor true grpc.wp_StaticMethod grpc.ClientConn.wp_Invoke
      pbDeleteRangeRequestT_ok pbDeleteRangeResponseT_ok)

private theorem forwardTxn [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.retryKVClient.Txn.specFor (GF := GF) true :=
  EtcdGrove.retryKVClient.Txn.wp_proofFor true
    (EtcdGrove.kVClient.Txn.wp_proofFor true grpc.wp_StaticMethod grpc.ClientConn.wp_Invoke
      pbTxnRequestT_ok pbTxnResponseT_ok)

private theorem forwardCompact [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.retryKVClient.Compact.specFor (GF := GF) true :=
  EtcdGrove.retryKVClient.Compact.wp_proofFor true
    (EtcdGrove.kVClient.Compact.wp_proofFor true grpc.wp_StaticMethod grpc.ClientConn.wp_Invoke
      pbCompactionRequestT_ok pbCompactionResponseT_ok)

theorem v3.kv.wp_DoForward [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Do.specGFor (GF := GF) true :=
  EtcdGrove.kv.Do.wp_proofGenericFor true v3.Op.wp_IsSortOptionValid v3.Op.wp_toRangeRequest
    forwardRange forwardPut forwardDeleteRange v3.wp_ContextError v3.Op.wp_toTxnRequestO forwardTxn

theorem v3.kv.wp_CompactForward [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.kv.Compact.specGFor (GF := GF) true :=
  EtcdGrove.kv.Compact.wp_proofGenericFor true v3.wp_OpCompact v3.CompactOp.wp_toRequest
    forwardCompact v3.wp_ContextError

end links_members
end client
end EtcdGrove
end Perennial
