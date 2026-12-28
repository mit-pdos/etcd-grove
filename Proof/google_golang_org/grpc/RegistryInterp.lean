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

The Go message types: the fork's `api/etcdserverpb/rpc.pb.go` at the pin of `etc/goose.py`'s project `etcd`.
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
public import Proof.go_etcd_io.etcd.client.v3.PerTypeTxn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PerTypeLeaseKeepAlive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotModels

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section interp


/-- **The main tree's `grpcReqModelOf`**: no Go type is registered as a unary method's request (every model is
proved to be protobuf's codec, K-a2). -/
def grpcReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  fun _ => none

/-- **The main tree's `grpcRepModelOf`**: no Go type is registered as a unary method's reply (every model is
proved to be protobuf's codec, K-a2). -/
def grpcRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  fun _ => none


/-- **The main tree's `streamReqModelOf`**: the one model of each Go type registered as
a stream's request (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `etcdserverpb.SnapshotRequest` to `pbSnapshotRequestT` (`PerTypeSnapshotLinked.lean`, `pbSnapshotRequestT_reg`).
Each record's `StreamMsgT.ReqSat` is proved beside it. -/
def streamReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty then
      some (pbSnapshotRequestT (GF := GF) (hG := h))
    else none
  | _, _, _ => fun _ => none


/-- **The main tree's `streamRepModelOf`**: the one model of each Go type registered as
a stream's reply (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3),
`none` for every other type:
- `etcdserverpb.SnapshotResponse` to `pbSnapshotResponseT` (`PerTypeSnapshotLinked.lean`, `pbSnapshotResponseT_reg`).
Each record's `StreamMsgT.RepSat` is proved beside it. -/
def streamRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (StreamMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty then
      some (pbSnapshotResponseT (GF := GF) (hG := h))
    else none
  | _, _, _ => fun _ => none

end interp

section witness_none
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- `pbSnapshotRequestT_reg` with the registry read as `streamReqModelOf.interp`. -/
theorem pbSnapshotRequestT_reg_witness :
    streamReqModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty =
      some (pbSnapshotRequestT (GF := GF)) := by
  simp (config := { decide := true }) only [streamReqModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

/-- `pbSnapshotResponseT_reg` with the registry read as `streamRepModelOf.interp`. -/
theorem pbSnapshotResponseT_reg_witness :
    streamRepModelOf.interp GF go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty =
      some (pbSnapshotResponseT (GF := GF)) := by
  simp (config := { decide := true }) only [streamRepModelOf.interp,
    go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse.ty.eq_1,
    go.GoType.Named.injEq, ↓reduceIte]

end witness_none

end EtcdGrove
end Perennial
