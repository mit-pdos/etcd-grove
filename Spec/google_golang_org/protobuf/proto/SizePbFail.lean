/-
`proto.Size` of a message type whose content may not marshal, giving the failing marshal's size-cache
witness `pbFailFresh` (#37, `PbMarshalFailOk`, 2026-12-04; `PbFailFresh.lean`): the analogue of
`proto.SizePbFresh` over a type meeting `PbMarshalFailOk`. A theorem, proved generically
(`Proof/.../proto/SizePbFail.lean`). For grpc's `codecV2.Marshal` of a frozen message on its failing
branch (`proto.Size`, then a cached failing marshal: `proto.MarshalCachedPbFail`,
`proto.MarshalAppendCachedPbFail`). Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbFailFresh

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

/-- **`proto.Size(m)` of a frozen `*T` of a `PbCodecOk` type meeting `PbMarshalFailOk`, holding the wire
content `c`**, with `c`'s size below `2^48`: returns the size, and the failing marshal's witness
`pbFailFresh` (persistent). As `proto.SizePbFresh.spec` (its docstring: protobuf-go's code, and why the
witness, once reached, is forever), the witness `PbMarshalFailOk`'s, which its `PbModelSize(false)` clause
produces. **Premises**: `PbCodecOk I` for the dispatch (`modelOf`), `PbMarshalFailOk I O` (proved per
type, never asserted); the size bound `proto.SizePbFresh.spec`'s. `marshals` is not needed. -/
abbrev proto.SizePbFail.spec : Prop :=

  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbMarshalFailOk I O →
  ∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ ∗ pbFailFresh I l c }}

end spec

end EtcdGrove
end Perennial
