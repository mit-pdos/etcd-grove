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

/-- **`RangeResponse`'s registration** (a method's reply). -/
axiom pbRangeResponseT_reg :
    grpcRepModelOf GF etcdserverpb.RangeResponse.ty = some (pbRangeResponseT (GF := GF))

/-- **`PutResponse`'s registration** (stage A: the one model of the Go type `PutResponse` as a
method's reply). -/
axiom pbPutResponseT_reg :
    grpcRepModelOf GF etcdserverpb.PutResponse.ty = some (pbPutResponseT (GF := GF))

/-- **`DeleteRangeResponse`'s registration** (stage A: the one model of the Go type
`DeleteRangeResponse` as a method's reply). -/
axiom pbDeleteRangeResponseT_reg :
    grpcRepModelOf GF etcdserverpb.DeleteRangeResponse.ty = some (pbDeleteRangeResponseT (GF := GF))

/-- **`TxnResponse`'s registration** (stage A: the one model of the Go type `TxnResponse` as a
method's reply). -/
axiom pbTxnResponseT_reg :
    grpcRepModelOf GF etcdserverpb.TxnResponse.ty = some (pbTxnResponseT (GF := GF))

/-- **`CompactionResponse`'s registration** (stage A: the one model of the Go type
`CompactionResponse` as a method's reply). -/
axiom pbCompactionResponseT_reg :
    grpcRepModelOf GF etcdserverpb.CompactionResponse.ty = some (pbCompactionResponseT (GF := GF))

end Perennial.EtcdGrove
