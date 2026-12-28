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

/-- One registration for `RangeResponse`. At receipt, choose client ownership or an update to a frozen reply.
`pbRangeResponseT_repSat` establishes the receiver from the decoder store.
`examples/axiomcx/respkvown.TestProxyForwardsDecodedReply` checks the real codec
with nonempty unknown fields, including concurrent sends (#102, 8007819422). -/
axiom pbRangeResponseT_reg :
    grpcRepModelOf GF etcdserverpb.RangeResponse.ty = some (pbRangeResponseT (GF := GF))

/-- `pbRangeResponseT` may be used (registered). -/
theorem pbRangeResponseT_ok : grpcRepOk (pbRangeResponseT (GF := GF)) := .of_reg rfl pbRangeResponseT_reg

/-! `pbPutResponseT` needs no registration (K-a2, 2026-12-28; until then the axiom `pbPutResponseT_reg`): grpc may use it because it
is proved to be protobuf's codec, `pbPutResponseT_ok` (`MsgCodecLinked.lean`). -/

/-- One registration for `DeleteRangeResponse`. At receipt, choose client ownership or an update to a frozen reply.
`pbDeleteRangeResponseT_repSat` establishes the receiver from the decoder store.
`examples/axiomcx/respkvown.TestProxyForwardsDecodedReply` checks the real codec
with nonempty unknown fields, including concurrent sends (#102, 8007819422). -/
axiom pbDeleteRangeResponseT_reg :
    grpcRepModelOf GF etcdserverpb.DeleteRangeResponse.ty = some (pbDeleteRangeResponseT (GF := GF))

/-- `pbDeleteRangeResponseT` may be used (registered). -/
theorem pbDeleteRangeResponseT_ok : grpcRepOk (pbDeleteRangeResponseT (GF := GF)) := .of_reg rfl pbDeleteRangeResponseT_reg

/-- One registration for `TxnResponse`. At receipt, choose client ownership or an update to a frozen reply.
`pbTxnResponseT_repSat` establishes the receiver from the decoder store.
`examples/axiomcx/respkvown.TestProxyForwardsDecodedReply` checks the real codec
with nonempty unknown fields, including concurrent sends (#102, 8007819422).
What the client owns (`client.txnRespMsgK`: `Succeeded`, an inner reply's `Header`, an inner get's reply whole but its
header's contents and its keys' and values' bytes; #102, 8027603887) is checked by `TestTxnReplyOwnedFields` and
`TestClientTxnReplyOwnedNoRace` (`examples/axiomcx/respkvown/txnowned_test.go`): grpc's codec and protobuf-go v1.36.12
allocate every object of the reply apart from the others and from the wire buffer, and writing every owned field and
cell, spare capacity included, races with nothing. The argument, with the Go lines: `notes/axiom-review/txn-reply-owned.md`. -/
axiom pbTxnResponseT_reg :
    grpcRepModelOf GF etcdserverpb.TxnResponse.ty = some (pbTxnResponseT (GF := GF))

/-- `pbTxnResponseT` may be used (registered). -/
theorem pbTxnResponseT_ok : grpcRepOk (pbTxnResponseT (GF := GF)) := .of_reg rfl pbTxnResponseT_reg

/-- One registration for `CompactionResponse`. The frozen view implies the ordinary client view.
`pbCompactionResponseT_repSat` establishes the receiver from the decoder store.
`examples/axiomcx/respkvown.TestProxyForwardsDecodedReply` checks the real codec
with nonempty unknown fields, including concurrent sends (#102, 8007819422). -/
axiom pbCompactionResponseT_reg :
    grpcRepModelOf GF etcdserverpb.CompactionResponse.ty = some (pbCompactionResponseT (GF := GF))

/-- `pbCompactionResponseT` may be used (registered). -/
theorem pbCompactionResponseT_ok : grpcRepOk (pbCompactionResponseT (GF := GF)) := .of_reg rfl pbCompactionResponseT_reg

end Perennial.EtcdGrove
