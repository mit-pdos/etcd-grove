/-
`proto.MarshalOptions{UseCachedSize: true}.Marshal` of an owned message whose caches are fresh, at a content
that does not marshal (#37, `PbMarshalFailOk`, 2026-12-04): the failing sibling of
`proto.MarshalCachedPbOwned.spec`. A theorem, proved generically. For grpc's `codecV2.Marshal` of a request
the client owns, on its failing branch (`proto.SizePbOwned`, which needs no `marshals`, then this).
**The call's form** is `proto.MarshalCachedPb`'s. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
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

/-- **`o.Marshal(m)`, `o` holding `{UseCachedSize: true}`, of an owned `*T` holding a wire content `c` that
does not marshal, with every cache fresh** (`ownCFresh`, as `proto.SizePbOwned` leaves it, taken and given
back), its size below `2^48`: a non-`nil` error. As `proto.MarshalCachedPbOwned.spec` (its docstring), the
append `PbMarshalFailOk`'s owned clause. **Premises**: `proto.MarshalCachedPbOwned.spec`'s, and
`PbMarshalFailOk I O` (proved per type, never asserted). -/
abbrev proto.MarshalCachedPbOwnedFail.spec : Prop :=

  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O → PbMarshalFailOk I O →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C),
  ¬ I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c }}
    (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"Marshal"))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err);
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c ∗ ⌜err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
