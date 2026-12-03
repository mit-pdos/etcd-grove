/-
`(*attributes.Attributes).Equal(o)` (grpc's `attributes/attributes.go:90`, translated with its body since
#81 group D stage 2, 2026-12-03): of two `nil` attribute sets. `resolver.Address.Equal` calls it, which
grpc's resolver wrapper dedups the reported addresses with (`ccResolverWrapper.update`), and the
addresses grpc's dial admits carry no attributes (`grpcAddrIn`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.attributes.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`a.Equal(o)` of two `nil` attribute sets returns `true`** (its first test, `a == nil && o == nil`).
Only the `nil` case is specified: the other cases range over the chains with `maps.Collect` and call
the values' own `Equal` methods, which no verified caller reaches. -/
abbrev attributes.Attributes.Equal.spec : Prop :=
  ∀ (a o : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.attributes ∗ ⌜a = null ∧ o = null⌝ }}
    (App (Val (a @!! go.GoType.PointerType google_golang_org.grpc.attributes.Attributes.ty @!!
      go!"Equal")) (Val #o))
  {{ RET #true; True }}

end spec

end EtcdGrove
end Perennial
