/- One reply registration per KV method. Ownership-sensitive clients
   select the original view. A forwarding client can instead freeze the
   same decoded reply for its caller. -/
module

public import Proof.go_etcd_io.etcd.client.v3.Forward.TxnReply

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

def pbRangeResponseT : ProtoMsgT GF := { pbRangeResponse with }

theorem pbRangeResponseT_repSat : (pbRangeResponseT (GF := GF)).RepSat :=
  Forward.proxyRangeResponseT_repSat

def pbPutResponseT : ProtoMsgT GF := { pbPutResponse with }

theorem pbPutResponseT_repSat : (pbPutResponseT (GF := GF)).RepSat :=
  Forward.proxyPutResponseT_repSat

def pbDeleteRangeResponseT : ProtoMsgT GF := { pbDeleteRangeResponse with }

theorem pbDeleteRangeResponseT_repSat : (pbDeleteRangeResponseT (GF := GF)).RepSat :=
  Forward.proxyDeleteRangeResponseT_repSat

def pbTxnResponseT : ProtoMsgT GF := { pbTxnResponse with }

theorem pbTxnResponseT_repSat : (pbTxnResponseT (GF := GF)).RepSat :=
  Forward.proxyTxnResponseT_repSat

def pbCompactionResponseT : ProtoMsgT GF := { pbCompactionResponse with }

theorem pbCompactionResponseT_repSat : (pbCompactionResponseT (GF := GF)).RepSat :=
  Forward.proxyCompactResponseT_repSat

/-! `pbRangeResponseT` needs no registration (K-a2, 2026-12-28; until then the axiom `pbRangeResponseT_reg`): grpc may use it because it
is proved to be protobuf's codec, `pbRangeResponseT_ok` (`MsgCodecLinked.lean`); what the client owns of it is proved of the decoder's own
object (`rangeRespDecW_recvOwn`, `KVRespRecv.lean`). -/

/-! `pbPutResponseT` needs no registration (K-a2, 2026-12-28; until then the axiom `pbPutResponseT_reg`): grpc may use it because it
is proved to be protobuf's codec, `pbPutResponseT_ok` (`MsgCodecLinked.lean`). -/

/-! `pbDeleteRangeResponseT` needs no registration (K-a2, 2026-12-28; until then the axiom `pbDeleteRangeResponseT_reg`): grpc may use it because it
is proved to be protobuf's codec, `pbDeleteRangeResponseT_ok` (`MsgCodecLinked.lean`); what the client owns of it is proved of the decoder's own
object (`delRespDecC_recvOwn`, `KVRespRecv.lean`). -/

/-! `pbTxnResponseT` needs no registration (K-a2, 2026-12-28; until then the axiom `pbTxnResponseT_reg`): grpc may use it because it
is proved to be protobuf's codec, `pbTxnResponseT_ok` (`MsgCodecLinked.lean`). What the client owns of a reply (`client.txnRespMsgK`)
is proved of the decoder's own object (`txnRespDecC_recvOwn`, `TxnRespRecv.lean`); the Go tests of it stay
(`examples/axiomcx/respkvown/txnowned_test.go`, `notes/axiom-review/txn-reply-owned.md`). -/

end Perennial.EtcdGrove
