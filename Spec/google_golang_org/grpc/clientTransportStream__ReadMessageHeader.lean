/-
`s.ReadMessageHeader(header)` (the grpc model's `model_transport.go`, recvBufferReader.readMessageHeader
for the client): takes the next item of the stream's queue; a message's 5-byte header is copied into
`header` (`gotMessage`) and the message kept pending, an end's error returned; while the queue is
empty, it waits for an item or for the context's end, which ends the stream first (`closeStream` with
`contextErr(ctx.Err())`'s status and a cancel), its error then read after what is queued.

Over the stream's handle (`cliStreamH`) and its context (`cliCtxOk`, `InvGrpcCliConn.lean`), with
`cliRstOk` for the cancel: the caller gives the queue's take update (`Q` of the item taken), and, as a
persistent law (the context's end may be seen more than once), the update of the stream's meaning `E`
and of its queue for the context's end: from any state not done, at the end error `e` (`contextErr`'s:
a `*status.Error` of a code other than `OK`) and the status `Convert` gives. Lean-first (#81 group C,
row 18).

`havePending` is false: the last message, if any, was read whole. After one the parser refused (over
the receive limit, `readUnread`), the next header is taken from the refused payload; this spec does
not cover that call, and no proof makes it.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.clientTransportStream.ReadMessageHeader.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (Q : google_golang_org.grpc.recvMsg → IProp GF)
    (ci : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF)) (hs : GoSlice)
    (h0 : List w8) (pm : google_golang_org.grpc.recvMsg),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ cliCtxOk cs ci cd ∗ cliRstOk γ ∗
      hs ↦* h0 ∗ ⌜h0.length = 5⌝ ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ pm ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ false ∗
      (∀ m items, I (m :: items) ={⊤}=∗ I (recvTakeRest m items) ∗ Q m) ∗
      □ (∀ (σ : CliSt) (e : GoInterface) (st : Loc) (c : w32) (msg : GoString),
          ⌜σ.state ≠ W32 3⌝ -∗ ⌜srvEndErr e ∧ hasGRPCStatus e⌝ -∗ statusErrOk e -∗
          ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ -∗ convStatusIs st c msg -∗ □ cd.PDone -∗
          E σ ={⊤}=∗ E (cliEndSt σ st σ.trl) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem e])) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"ReadMessageHeader")) (Val #hs))
  {{ (err : GoInterface), RET #err;
      (∃ m : google_golang_org.grpc.recvMsg, ⌜m.err' = interface.nil ∧ err = interface.nil⌝ ∗
          Q m ∗ hs ↦* m.hdr'.arr ∗
          structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ m ∗
          structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ true) ∨
       (∃ m : google_golang_org.grpc.recvMsg, ⌜m.err' ≠ interface.nil ∧ err = m.err'⌝ ∗
          Q m ∗ hs ↦* h0 ∗
          structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ pm ∗
          structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ false) }}

end spec

end EtcdGrove
end Perennial
