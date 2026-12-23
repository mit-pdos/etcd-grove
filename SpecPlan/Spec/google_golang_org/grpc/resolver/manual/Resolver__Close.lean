/-
`(*manual.Resolver).Close` (`google.golang.org/grpc/resolver/manual/manual.go`), as the main tree's
proved `Spec/google_golang_org/grpc/resolver/manual/Resolver__Close.lean`.

Users: `newClient`'s dial error path: `client.resolver.Close()`, promoted from the `*manual.Resolver`
that etcd's `EtcdManualResolver` embeds. The caller has the embedded resolver and its callback from
`resolverCloser` (1c), which `resolver.New` gives.

Proof sketch: `r.CloseCallback()`, the field loaded and called.

Changes: replaces `client/v3/internal/resolver/EtcdManualResolver__Close.lean`, stated on the outer
type (a promoted method resolves on the embedded object, perennial#759).

Margin: none.
-/
module

public import GeneratedProof.google_golang_org.grpc.resolver.manual

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Resolver

open Iris Iris.BI google_golang_org.grpc.resolver.manual

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `mr.Close()` calls `mr.CloseCallback` (`f`, never written again), a function that returns, and
returns. -/
def manual.Resolver.Close.spec : Prop :=
  ∀ (mr : Loc) (f : GoFunc),
  {{ mr.[Resolver, go!"CloseCallback"] ↦□ f ∗
      □ (∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #f) (Val #())) {{ Φ }}) }}
    (App (Val (mr @!! go.GoType.PointerType
      google_golang_org.grpc.resolver.manual.Resolver.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

end spec

end Resolver
end EtcdGrove
end Perennial
