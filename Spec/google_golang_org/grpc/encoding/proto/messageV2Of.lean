/-
grpc's `encoding/proto.messageV2Of(v)` (#81 K-a1, 2026-12-04): the codec's conversion of its argument to a
protobuf v2 message, at a `*T` of a type with proved codec contracts.
-/
module

public import GeneratedProof.google_golang_org.grpc.encoding.proto
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`messageV2Of(v)` of a `*T` whose type meets `PbCodecOk`**: returns `v` itself (as a `proto.Message`),
never `nil`. Its type switch takes the `protoadapt.MessageV1` case when `*T` has the v1 methods
(`protoadapt.MessageV2Of`, which returns the message itself), and the `protoadapt.MessageV2` case
otherwise (`PbCodecOk`'s second conjunct: `*T` is a `proto.Message`). No resource: nothing is read. -/
abbrev grpc.encoding.proto.messageV2Of.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.encoding.proto }}
    (App (Val (@! google_golang_org.grpc.encoding.proto.messageV2Of))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l : GoInterface)))
  {{ RET #(interface.mkOk (go.GoType.PointerType I.data.ty) #l : GoInterface); True }}

end spec

end EtcdGrove
end Perennial
