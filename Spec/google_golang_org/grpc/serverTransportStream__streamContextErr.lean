/-
`s.streamContextErr()` (the grpc model's `model_transport.go`, http2Server's `streamContextErr`; #81
stage A6): the error a server stream's `SendHeader`, `WriteStatus` and `Write` return once the stream
is done. `errTransportClosing` (`connectionError{"transport is closing"}`, grpc's package fact) when the
stream's connection `s.st` is closed (its `done` channel, `srvTransIs`), else `contextErr(s.ctx.Err())`
(`contextErr`'s spec: a `*status.Error` of a code other than `OK`). Either is an end error
(`srvEndErr`). The fields `st` and `ctx` are read at any fraction.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- `errTransportClosing` as an `error`. -/
abbrev grpc.errTransportClosingVal : GoInterface :=
  interface.mkOk google_golang_org.grpc.connectionError.ty
    #(google_golang_org.grpc.connectionError.mk go!"transport is closing")

/-- See the file header. -/
abbrev grpc.serverTransportStream.streamContextErr.spec : Prop :=
  ∀ (s t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dq dq' : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      srvTransIs t Svc Ps sc γ ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq'}
        (GoInterface.ok ci) ∗
      context.isContext ci cd }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"streamContextErr")) (Val #()))
  {{ (e : GoError), RET #e;
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq'}
        (GoInterface.ok ci) ∗
      ⌜srvEndErr e⌝ ∗
      (⌜e = grpc.errTransportClosingVal⌝ ∨
        ⌜hasGRPCStatus e⌝ ∗ statusErrOk e ∗
        ∃ (m : GoString) (c : w32), ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ ∗ descIs e m ∗
          statusCodeIs e c) }}

end spec

end EtcdGrove
end Perennial
