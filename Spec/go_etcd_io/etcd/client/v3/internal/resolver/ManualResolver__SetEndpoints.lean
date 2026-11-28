/-
`(*ManualResolver).SetEndpoints(eps)` (`client/v3/internal/resolver`, names only; item 5).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `r.SetEndpoints(eps, generation)` of a resolver not yet dialed, with the endpoints `eps` (read-only)
and any generation (etcd-io/etcd#22328's parameter, pr-nocrash/etcd-22328: a new generation clears the
resolver's leader hint, which the default balancer never reads): the resolver has them. -/
abbrev resolver.ManualResolver.SetEndpoints.spec : Prop :=
  ∀ (r : Loc) (eps0 : List GoString) (sl : GoSlice) (eps : List GoString) (gen : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.resolver ∗
      etcdResolverOwn r eps0 ∗ sl ↦*□ eps }}
    (App (App (Val (r @!! go.GoType.PointerType
      go_etcd_io.etcd.client.v3.internal.resolver.ManualResolver.ty @!! go!"SetEndpoints"))
      (Val #sl)) (Val #gen))
  {{ RET #(); etcdResolverOwn r eps }}

end spec

end EtcdGrove
end Perennial
