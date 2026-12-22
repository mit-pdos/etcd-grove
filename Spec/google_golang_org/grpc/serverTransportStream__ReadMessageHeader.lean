/-
`s.ReadMessageHeader(header)` (the grpc model's `model_transport.go`, grpc-go's
`recvBufferReader.readMessageHeader` for the server): the next item of the stream `s`'s receive queue
(`isRecvQueue q I`), waiting for one while the stream's context (`isContext`) is not done.
The caller's update `U` runs on the items when an item is taken (`recv.take`), giving `Q m`. Three
outcomes:
* a message (`m.err` nil): its 5-byte header is copied into `header` (of length 5) and `m` becomes
  the pending message (`pending`, `havePending`), which `Read` returns; the error is `nil`;
* the stream's end (`m.err` not nil, left in the queue by `take`): that error, nothing written;
* the context done (before an item arrived, or, at the model's choice, with items queued, as
  grpc-go's select may pick ctxDone): `contextErr` of its `Err()` (a `*status.Error`, with
  `contextErr`'s facts), with why it is done (`□ cd.PDone`), nothing written, the update given back.
The fields it reads are the caller's to hold: `recv` (read-only), `ctx` (at any fraction), `pending`
and `havePending` (the receive side's).

`havePending` is false: the last message, if any, was read whole. After one the parser refused (over
the receive limit, `readUnread`), the next header is taken from the refused payload; this spec does
not cover that call, and no proof makes it.
-/
module

public import Spec.google_golang_org.grpc.contextErr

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

/-- See the file header. -/
abbrev grpc.serverTransportStream.ReadMessageHeader.spec : Prop :=
  ∀ (s q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF)
    (Q : google_golang_org.grpc.recvMsg → IProp GF) (ci : GoInterfaceOk)
    (cd : _root_.Perennial.context.ContextDesc (IProp GF)) (dq : DFrac) (hs : GoSlice)
    (h0 : List w8) (pm : google_golang_org.grpc.recvMsg),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"recv" s ↦□ q ∗
      isRecvQueue q I ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      _root_.Perennial.context.isContext ci cd ∗
      hs ↦* h0 ∗ ⌜h0.length = 5⌝ ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"pending" s ↦ pm ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"havePending" s ↦ false ∗
      (∀ m items, I (m :: items) ={⊤}=∗ I (recvTakeRest m items) ∗ Q m) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"ReadMessageHeader")) (Val #hs))
  {{ (err : GoInterface), RET #err;
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      ((∃ m : google_golang_org.grpc.recvMsg, ⌜m.err' = interface.nil ∧ err = interface.nil⌝ ∗
          Q m ∗ hs ↦* m.hdr'.arr ∗
          structFieldRef google_golang_org.grpc.serverTransportStream go!"pending" s ↦ m ∗
          structFieldRef google_golang_org.grpc.serverTransportStream go!"havePending" s ↦ true) ∨
       (∃ m : google_golang_org.grpc.recvMsg, ⌜m.err' ≠ interface.nil ∧ err = m.err'⌝ ∗
          Q m ∗ hs ↦* h0 ∗
          structFieldRef google_golang_org.grpc.serverTransportStream go!"pending" s ↦ pm ∗
          structFieldRef google_golang_org.grpc.serverTransportStream go!"havePending" s ↦ false) ∨
       (⌜srvEndErr err ∧ hasGRPCStatus err⌝ ∗ statusErrOk err ∗
          (∃ (msg : GoString) (c : w32), ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ ∗
            descIs err msg ∗ statusCodeIs err c) ∗
          □ cd.PDone ∗ hs ↦* h0 ∗
          structFieldRef google_golang_org.grpc.serverTransportStream go!"pending" s ↦ pm ∗
          structFieldRef google_golang_org.grpc.serverTransportStream go!"havePending" s ↦ false ∗
          (∀ m items, I (m :: items) ={⊤}=∗ I (recvTakeRest m items) ∗ Q m))) }}

end spec

end EtcdGrove
end Perennial
