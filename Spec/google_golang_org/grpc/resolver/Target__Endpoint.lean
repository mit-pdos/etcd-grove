/-
`resolver.Target.Endpoint()` (grpc's `resolver/resolver.go:279`, translated with its body since #81 group
D, 2026-12-03): the endpoint of a parsed target, what the passthrough resolver reports. Lean-first (no
Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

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

/-- **`t.Endpoint()`** returns `targetEndpoint t`: the URL's path (its opaque part when the path is
empty), less a leading `/`. -/
abbrev resolver.Target.Endpoint.spec : Prop :=
  ∀ (t : google_golang_org.grpc.resolver.Target),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver }}
    (App (Val (t @!! google_golang_org.grpc.resolver.Target.ty @!! go!"Endpoint")) (Val #()))
  {{ RET #(targetEndpoint t); True }}

end spec

end EtcdGrove
end Perennial
