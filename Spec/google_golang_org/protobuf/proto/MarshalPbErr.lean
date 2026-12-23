/-
`proto.Marshal` of a message whose content the generated marshal refuses, with the error it returns (#91, landing B,
2026-12-23): over a type meeting `PbMarshalErrOk` (`Proof/google_golang_org/protobuf/proto/PbMarshalErrOk.lean`).
Beside `proto.MarshalPbFail.spec`, which says only that the error is not `nil`. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalErrOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`proto.Marshal(m)` of a frozen `*T` holding a `refused` content `c`** (a `string` field that is not valid UTF-8),
with its size below `2^48` (`proto.MarshalPb.spec`'s bound: a larger allocation panics): the model's invalid-UTF-8 error,
a `*pbcodec.Error` kept for good. -/
abbrev proto.MarshalPbErr.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (refused : I.data.C → Prop), PbMarshalErrOk I refused →
  ∀ (l : Loc) (c : I.data.C), refused c → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err); pbUtf8Err err }}

end spec

end EtcdGrove
end Perennial
