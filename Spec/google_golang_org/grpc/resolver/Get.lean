/-
`resolver.Get(scheme)` (grpc's `resolver/resolver.go:61`, translated with its body since #81 group D,
2026-12-03): the builder the global registry has at a scheme, or `nil`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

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

/-- **`resolver.Get(scheme)`** over the frozen registry `M` (`resolverRegistry M`, grpc's fact since #81
grpc registry, 2026-12-03): the builder `M` has at `scheme`, or `nil`. -/
abbrev resolver.Get.spec : Prop :=
  ∀ (scheme : GoString) (M : GMap GoString GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver ∗
      _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.resolver.resolverRegistry M }}
    (App (Val (@! google_golang_org.grpc.resolver.Get)) (Val #scheme))
  {{ RET #((M !! scheme).getD GoInterface.nil); True }}

end spec

end EtcdGrove
end Perennial
