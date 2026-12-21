/-
`(*featureGate).OverrideDefault(name, override)` (`pkg/featuregate/feature_gate.go:294-325`), on a gate its
caller owns (`ownGate`: `closed` false), of a registered feature not locked to its default: the feature's
default becomes `override` (`known` copied, the entry replaced, the copy stored), the features set
unchanged, and it returns `nil`. Lean-first (#99 option A, 2026-12-19: the dist server's `featureGate`
turns the corruption checks on so).

Not specified (no verified caller does it): an unregistered or locked feature (an error), a closed gate
(an error), a GA or deprecated feature (its `Warn` line formats the named `Feature` with `%s`, which
Perennial's `fmt` leaves stuck, `pp.printValue`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev featuregate.featureGate.OverrideDefault.spec : Prop :=
  ∀ (p : Loc) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E : GMap GoString Bool) (f : GoString) (b : Bool)
    (s : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec),
  K !! f = some s → s.LockToDefault' = false → s.PreRelease' ≠ go!"" → s.PreRelease' ≠ go!"DEPRECATED" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ featuregate.ownGate p K E }}
    (App (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"OverrideDefault")) (Val #f)) (Val #b))
  {{ RET #interface.nil; featuregate.ownGate p (<[f := { s with Default' := b }]> K) E }}

end spec

end EtcdGrove
end Perennial
