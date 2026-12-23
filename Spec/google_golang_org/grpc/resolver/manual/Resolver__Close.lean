/-
`(*Resolver).Close()` (`google.golang.org/grpc/resolver/manual`): the method `r.Close()` of etcd's
`EtcdManualResolver`, which embeds a `*manual.Resolver`, calls (`newClient` closes the resolver when the
dial fails). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.grpc.resolver.manual

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `mr.Close()` calls `mr.CloseCallback` (`f`, never written again), a function that returns, and
returns. The `mr` of etcd's resolver `r` and its callback: `etcdResolverCloser r`, which `New` gives. -/
abbrev manual.Resolver.Close.spec : Prop :=
  ∀ (mr : Loc) (f : GoFunc),
  {{ mr.[Resolver, go!"CloseCallback"] ↦□ f ∗
      □ (∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #f) (Val #())) {{ Φ }}) }}
    (App (Val (mr @!! go.GoType.PointerType
      google_golang_org.grpc.resolver.manual.Resolver.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
