/-
`proto.Marshal` of a message type at a content that does not marshal (#37, `PbMarshalFailOk`, 2026-12-04):
the failing sibling of `proto.MarshalPb.spec`, over a type meeting `PbMarshalFailOk` (`PbMarshalFailOk.lean`,
proved per type, never asserted). A theorem, proved generically (`Proof/.../proto/MarshalPbFail.lean`).
Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk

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

/-- **`proto.Marshal(m)` of a frozen `*T` of a `PbCodecOk` type meeting `PbMarshalFailOk`, holding a wire
content `c` that does not marshal**, with its size below `2^48`: a non-`nil` error. Against protobuf-go
v1.36.12 (`proto/encode.go:105`, `:174-210`): the size pass, then the append, which fails on invalid
UTF-8 in a proto3 string (`internal/impl/codec_gen.go`'s `appendStringValidateUTF8`), then the
required-field check; the model's `modelMarshal` (`models/protobuf-go/proto/model.go`) returns the
append's error. That "does not marshal" means the append fails is `PbMarshalFailOk`'s append clause,
proved from the generated method. **Premises**: `PbCodecOk I` for the dispatch, `PbMarshalFailOk I O`;
the size bound `proto.MarshalPb.spec`'s. -/
abbrev proto.MarshalPbFail.spec : Prop :=

  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbMarshalFailOk I O →
  ∀ (l : Loc) (c : I.data.C), ¬ I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err); ⌜err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
