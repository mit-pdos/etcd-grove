/-
`proto.MarshalOptions{UseCachedSize: true}.Marshal` of a message type at a content that does not marshal,
the message holding the failing marshal's witness `pbFailFresh` (#37, `PbMarshalFailOk`, 2026-12-04;
`PbFailFresh.lean`): the failing sibling of `proto.MarshalCachedPb.spec`. A theorem, proved generically.
For grpc's `codecV2.Marshal` of a frozen message on its failing branch, below the buffer-pooling threshold
(`proto.SizePbFail`, then this). **The call's form** is `proto.MarshalCachedPb`'s. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbFailFresh
public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedRecord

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

/-- **`o.Marshal(m)`, `o` holding `{UseCachedSize: true}`, of a frozen `*T` of a `PbCodecOk` type holding a
wire content `c` that does not marshal, with `pbFailFresh`** (as `proto.SizePbFail` gives it), its size
below `2^48`: a non-`nil` error. As `proto.MarshalPbFail.spec` (its docstring: protobuf-go's code), the
size pass a cached `PbModelSize(true)`, which the witness makes the size, and the append the witness's
(`proto.MarshalCachedPb.spec`'s reason for a witness). **Premises**: `PbCodecOk I` for the dispatch; the
witness carries `PbMarshalFailOk`'s clauses; the size bound `proto.MarshalCachedPb.spec`'s. -/
abbrev proto.MarshalCachedPbFail.spec : Prop :=

  ∀ (I : PbTypeC GF), PbCodecOk I →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C),
  ¬ I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ I.data.roC l c ∗ pbFailFresh I l c }}
    (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"Marshal"))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err);
      o ↦{dq} cachedSizeOpts ∗ ⌜err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
