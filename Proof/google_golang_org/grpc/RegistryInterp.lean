/-
**The main tree's interpretation of grpc's message registries** (etcd-grove#94 batch A, convention G-6:
`notes/axiom-review/pinA-reg.md`): `grpcReqModelOf.interp`, `grpcRepModelOf.interp`, `streamReqModelOf.interp`
and `streamRepModelOf.interp`, each the closed table of the registrations the main tree makes in that registry
(every registration axiom `pb*T_reg`/`pb*_reqReg`/`pb*_repReg` naming it), and the witness `<axiom>_witness` of
each of those axioms: the axiom with the registry read as its `interp`.

A registry (`InvGrpcBase.lean`, `InvGrpcStream.lean`) is one model per Go type and role: the record a server
and its clients agree on for the type's messages (`GrpcMethod.reqReg`/`repReg`). `etc/ModelParamCheck.lean`'s
rule 3 enforces that each Go type is registered at most once per registry, so the registrations of one
registry are the graph of a partial function from Go types to records, and the table below is that function:
every registered type to its record, every other type to `none`. No Go type is registered twice in one
registry here (checked when this table was written, 2026-12-16; a second registration would be a second
equation for the same type, and this module would not prove both).

The records exist at `HasLC.hasLC` (the instance every registration is stated at); at any other `hlc` the
table is empty. Each table has exactly the binders of its opaque, so the pin gate reads the constant itself off
each witness.

QuePaxa's registrations (`QuePaxa/Proof/raxos/replica/src/PerTypeConsensus.lean`) have their own table of the
same names in that tree, which never imports this module (one environment loads one or the other).

The Go message types (etcd: the fork's `api/etcdserverpb/rpc.pb.go` at the pin of `etc/goose.py`'s project
`etcd`; protobuf: `google.golang.org/protobuf` v1.36.12, `types/known/wrapperspb/wrappers.pb.go`):
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthAdmin
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthQuery
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDowngradeMsg
public import Proof.go_etcd_io.etcd.client.v3.PerTypeTxn
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PerTypeStringValue
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeWatch
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PerTypeLeaseKeepAlive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeRangeStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotModels
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section interp


/-- **The main tree's `grpcReqModelOf`**: the one model of each Go type registered as
a unary method's request (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueT` (`PerTypeStringValue.lean`, `pbStringValueT_reqReg`).
- Maintenance's Downgrade request uses `etcd_dist.pbDowngradeRequestT`.
- `etcdserverpb.TxnRequest` (`api/etcdserverpb/rpc.pb.go:1462`)
  to `pbTxnRequestT` (`PerTypeTxn.lean`, `pbTxnRequestT_reg`).
Each record's `ReqSat` is proved beside its registration (Maintenance uses `MaintMsgSat.lean`). -/
def grpcReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty then
      some (etcd_dist.pbDowngradeRequestT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty then
      some (pbTxnRequestT (GF := GF) (hG := h) (sem := s))
    else none
  | _, _, _ => fun _ => none

open Classical in
/-- **The main tree's `grpcRepModelOf`**: the one model of each Go type registered as
a unary method's reply (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `etcdserverpb.RangeResponse` (`api/etcdserverpb/rpc.pb.go:692`)
  to `pbRangeResponseT` (`PerTypeKV.lean`, `pbRangeResponseT_reg`);
- `etcdserverpb.DeleteRangeResponse` (`api/etcdserverpb/rpc.pb.go:981`)
  to `pbDeleteRangeResponseT` (`PerTypeKVRest.lean`, `pbDeleteRangeResponseT_reg`);
- `etcdserverpb.TxnResponse` (`api/etcdserverpb/rpc.pb.go:1529`)
  to `pbTxnResponseT` (`PerTypeKVRest.lean`, `pbTxnResponseT_reg`; until #100's owned reply key-values its record
  was stated under `go_etcd_io.etcd.client.v3.Assumptions`, through `txnRespMsg`);
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueRT` (`PerTypeStringValue.lean`, `pbStringValueRT_repReg`).
- Maintenance's Status and Downgrade responses use `etcd_dist.pbStatusResponseT` (`InvStatusMsg.lean`) and
  `etcd_dist.pbDowngradeResponseT` (`MaintDowngradeMsg.lean`).
Each record's `RepSat` is proved beside its registration (Maintenance uses `MaintMsgSat.lean`). -/
def grpcRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty then
      some (pbRangeResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty then
      some (pbDeleteRangeResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty then
      some (pbTxnResponseT (GF := GF) (hG := h) (sem := s))
    else if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueRT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty then
      some (etcd_dist.pbStatusResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty then
      some (etcd_dist.pbDowngradeResponseT (GF := GF) (hG := h) (sem := s))
    else none
  | _, _, _ => fun _ => none


/-- **The main tree's `streamReqModelOf`**: the one model of each Go type registered as
a stream's request (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueST` (`PerTypeStringValue.lean`, `pbStringValueST_reqReg`);
- `etcdserverpb.SnapshotRequest` to `pbSnapshotRequestT` (`PerTypeSnapshotLinked.lean`, `pbSnapshotRequestT_reg`).
Each record's `StreamMsgT.ReqSat` is proved beside it. -/
def streamReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueST (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty then
      some (pbSnapshotRequestT (GF := GF) (hG := h))
    else none
  | _, _, _ => fun _ => none


/-- **The main tree's `streamRepModelOf`**: the one model of each Go type registered as
a stream's reply (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `wrapperspb.StringValue` (google.golang.org/protobuf v1.36.12 `types/known/wrapperspb/wrappers.pb.go:459`)
  to `pbStringValueST` (`PerTypeStringValue.lean`, `pbStringValueST_repReg`);
- `etcdserverpb.WatchResponse` (`api/etcdserverpb/rpc.pb.go:2313`)
  to `v3rpc.pbWatchResponseT` (`PerTypeWatch.lean`, `v3rpc.pbWatchResponseT_reg`);
- `etcdserverpb.RangeStreamResponse` (`api/etcdserverpb/rpc.pb.go`, its `RangeStreamResponse` type)
  to `v3rpc.pbRangeStreamResponseT` (`PerTypeRangeStream.lean`, `v3rpc.pbRangeStreamResponseT_reg`).
- `etcdserverpb.SnapshotResponse` to `pbSnapshotResponseT` (`PerTypeSnapshotLinked.lean`, `pbSnapshotResponseT_reg`).
Each record's `StreamMsgT.RepSat` is proved beside it. -/
def streamRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty then
      some (pbStringValueST (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty then
      some (v3rpc.pbWatchResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty then
      some (v3rpc.pbRangeStreamResponseT (GF := GF) (hG := h) (sem := s))
    else if T = go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty then
      some (pbSnapshotResponseT (GF := GF) (hG := h))
    else none
  | _, _, _ => fun _ => none

end interp

section witness_none
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- `pbStringValueT_reqReg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbStringValueT_reqReg_witness :
    grpcReqModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbRangeResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbRangeResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty =
      some (pbRangeResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbDeleteRangeResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbDeleteRangeResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty =
      some (pbDeleteRangeResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbStringValueRT_repReg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbStringValueRT_repReg_witness :
    grpcRepModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueRT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbStringValueST_reqReg` with the registry read as `streamReqModelOf.interp`. -/
theorem pbStringValueST_reqReg_witness :
    streamReqModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueST (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    ↓reduceIte]

/-- `pbSnapshotRequestT_reg` with the registry read as `streamReqModelOf.interp`. -/
theorem pbSnapshotRequestT_reg_witness :
    streamReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty =
      some (pbSnapshotRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbStringValueST_repReg` with the registry read as `streamRepModelOf.interp`. -/
theorem pbStringValueST_repReg_witness :
    streamRepModelOf.interp GF google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty =
      some (pbStringValueST (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    ↓reduceIte]

/-- `v3rpc.pbWatchResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem v3rpc.pbWatchResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty =
      some (v3rpc.pbWatchResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `v3rpc.pbRangeStreamResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem v3rpc.pbRangeStreamResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty =
      some (v3rpc.pbRangeStreamResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbSnapshotResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem pbSnapshotResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty =
      some (pbSnapshotResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbDowngradeRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty =
      some (etcd_dist.pbDowngradeRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]


theorem etcd_dist.pbStatusResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty =
      some (etcd_dist.pbStatusResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

theorem etcd_dist.pbDowngradeResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty =
      some (etcd_dist.pbDowngradeResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

end witness_none

section witness_client
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `pbTxnRequestT_reg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbTxnRequestT_reg_witness :
    grpcReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty =
      some (pbTxnRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcReqModelOf.interp,
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbTxnResponseT_reg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbTxnResponseT_reg_witness :
    grpcRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty =
      some (pbTxnResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [grpcRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty.eq_1,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

end witness_client

end EtcdGrove
end Perennial
