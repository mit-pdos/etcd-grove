/-
`(*embed.Config).InferLocalAddr()` (`server/embed/config.go:1177`), with the feature `SetMemberLocalAddr` off. (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__InferLocalAddr.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__Enabled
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
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.InferLocalAddr()`** with `SetMemberLocalAddr` off (its default): `""`. -/
abbrev embed.Config.InferLocalAddr.spec : Prop :=
  ∀ (p g : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
  c.ServerFeatureGate' = interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #g →
  (K !! go!"SetMemberLocalAddr").isSome → featuregate.gateValue K E go!"SetMemberLocalAddr" = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ featuregate.isGate g K E ∗ p ↦{dq} c }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"InferLocalAddr")) (Val #()))
  {{ RET #(go!"" : GoString); p ↦{dq} c }}

end spec

end EtcdGrove
end Perennial
