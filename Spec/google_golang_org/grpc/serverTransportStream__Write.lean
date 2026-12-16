/-
`s.Write(hdr, data, opts)` (the grpc model's `model_transport.go`, http2Server's `write`; #81 stage A13): the
message `bs` (its header `hdr` read at `grpcMsgHdr bs`, its payload the buffers `data`, `memSlice`, holding
`bs`; `bs` under `2^32` bytes) as one data frame, the header first if it was not sent. Under `s.hdrMu`
(`srvHdrLk`) it reads `headerSent`: not sent, `SendHeader(nil)` (its error returned; the header frame's update
`srvBlockUpd … Qh` used when it writes the header); sent, the stream done gives `streamContextErr`'s error.
Then, the stream done, `streamContextErr`'s error; else the data frame `dataFrame bs` with `write` (its
update `srvFrameUpd … (.data bs) Qd`, used whenever `write` runs), a write error ending the stream
(`closeStream`, canceled) and returned. Every error is an end error (`srvEndErr`). Each update comes back unused when its
frame was not written (the data update then with a non-nil error); the header's can also be unused on success
(another call sent the header).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.google_golang_org.grpc.mem.BufDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.serverTransportStream.Write.spec : Prop :=
  ∀ (s t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (csub : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (dq : DFrac) (hdr : GoSlice) (dqh : DFrac) (data : GoSlice) (k : Nat) (cs : List (List w8))
    (bs : List w8) (wo : Loc) (Qh : SrvFrame → IProp GF) (Qd : IProp GF),
  cs.flatten = bs → bs.length < 2 ^ 32 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvStreamH s ∗
      (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransportStream go!"hdrMu" s)
        (srvHdrLk s)) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      srvTransIs t Svc Ps sc γ ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq}
        (go!"" : GoString) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      context.isContext ci cd ∗ (⌜sc.stats = GoInterface.nil⌝ ∨ statsCtxOk ci) ∗
      hdr ↦*{dqh} grpcMsgHdr bs ∗ grpc.mem.memSlice data k cs ∗
      srvBlockUpd Svc sc γ frameHeader (srvHdrFields csub) Qh ∗
      srvFrameUpd Svc sc γ (.data bs) Qd }}
    (App (App (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"Write")) (Val #hdr)) (Val #data)) (Val #wo))
  {{ (err : GoInterface), RET #err;
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq}
        (go!"" : GoString) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      hdr ↦*{dqh} grpcMsgHdr bs ∗ grpc.mem.memSlice data k cs ∗
      ⌜err = interface.nil ∨ srvEndErr err⌝ ∗
      ((∃ f, ⌜srvBlockFrame frameHeader (hfPairs (srvHdrFields csub)) f⌝ ∗ Qh f) ∨
        srvBlockUpd Svc sc γ frameHeader (srvHdrFields csub) Qh) ∗
      (Qd ∨ ⌜err ≠ interface.nil⌝ ∗ srvFrameUpd Svc sc γ (.data bs) Qd) }}

end spec

end EtcdGrove
end Perennial
