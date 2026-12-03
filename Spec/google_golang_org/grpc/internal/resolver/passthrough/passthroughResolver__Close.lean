/-
`(*passthroughResolver).Close()` (grpc's `internal/resolver/passthrough/passthrough.go:60`): does nothing.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.Init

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

open google_golang_org.grpc.internal.resolver.passthrough (passthroughBuilder passthroughResolver)

/-- **`r.Close()`**: returns. -/
abbrev grpc.internal.resolver.passthrough.passthroughResolver.Close.spec : Prop :=
  ∀ (r : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.resolver.passthrough }}
    (App (Val (r @!! go.GoType.PointerType passthroughResolver.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
