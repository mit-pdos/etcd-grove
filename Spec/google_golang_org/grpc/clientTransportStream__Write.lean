/-
`s.Write(hdr, data, opts)` (the grpc model's `model_transport.go`, http2Client.write): sends a message
(`hdr` and `data`, if any) and, with `opts.Last`, the end of the request. Under `s.mu`: the stream
must be active (else `errStreamDone`), and with `Last` it becomes `streamWriteDone`; then, under
`s.wmu`, one `conn.Write` of the data frame (`appendData`) and the close frame; a failed write closes
the connection there, and the stream is ended with `transportFailure`'s status (`closeStream`).

Over the stream's handle (`cliStreamH`, `InvGrpcCliConn.lean`) and the send side's halves of the send
counters (`γ.up` at `up`, `γ.cw` at `false`: no close frame written yet, the design's G2), with the
head written (`γ.hd` at `true`): the message `o` (its bytes `bs`, `hdr` its 5-byte header and `data`
materializing to `bs`, and the request `m` it encodes, at the position `up` of the up queue), and,
with `Last`, the up queue closed after the requests sent (`cliWriteFacts`). The caller gives the
update of the stream's meaning `E` from `streamActive` to `streamWriteDone` (with `Last`) and, for a
failed write, the update `readFailed`'s spec takes. Returns `errStreamDone` with the halves unchanged,
or the halves moved on (`nil`, or the write's error). Lean-first (#81 group C, row 12).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn
public import Proof.google_golang_org.grpc.mem.BufDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.clientTransportStream.Write.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (hdr : GoSlice) (dqh : DFrac) (data : GoSlice)
    (k : Nat) (chunks : List (List w8)) (op : Loc) (dqo : DFrac) (last : Bool) (up : Nat)
    (o : Option (List w8 × ent.wq.M)) (L : List ent.wq.M),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ dghostVar γ.hd DFrac.discard true ∗
      dghostVar γ.up (DFrac.own (1 : Qp).half) up ∗ dghostVar γ.cw (DFrac.own (1 : Qp).half) false ∗
      op ↦{dqo} google_golang_org.grpc.writeOptions.mk last ∗ grpc.mem.memSlice data k chunks ∗
      (match o with
       | some (bs, _) => hdr ↦*{dqh} grpcMsgHdr bs ∗ ⌜chunks.flatten = bs⌝
       | none => ⌜hdr = slice.nil ∧ chunks.flatten = []⌝) ∗
      cliWriteFacts κ ent up o last L ∗
      (if last then ∀ σ : CliSt, ⌜σ.state = W32 0⌝ -∗ E σ ={⊤}=∗ E { σ with state := W32 1 } else True) ∗
      (∀ (σ : CliSt) (st : Loc) (c : w32) (msg : GoString) (ei : GoInterfaceOk),
        ⌜σ.state ≠ W32 3⌝ -∗ ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ -∗
        status.grpcStatusIs ei st c msg -∗ E σ ={⊤}=∗
        E (cliEndSt σ st σ.trl) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem (GoInterface.ok ei)])) }}
    (App (App (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"Write")) (Val #hdr)) (Val #data)) (Val #op))
  {{ (r : GoInterface), RET #r;
      op ↦{dqo} google_golang_org.grpc.writeOptions.mk last ∗ grpc.mem.memSlice data k chunks ∗
      (match o with
       | some (bs, _) => hdr ↦*{dqh} grpcMsgHdr bs
       | none => True) ∗
      ((globalAddr google_golang_org.grpc.errStreamDone ↦□ r ∗
          dghostVar γ.up (DFrac.own (1 : Qp).half) up ∗ dghostVar γ.cw (DFrac.own (1 : Qp).half) false) ∨
        (dghostVar γ.up (DFrac.own (1 : Qp).half) (up + cliWriteCount (o.map Prod.fst)) ∗
          dghostVar γ.cw (DFrac.own (1 : Qp).half) last)) }}

end spec

end EtcdGrove
end Perennial
