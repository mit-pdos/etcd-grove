/-
`(*featureGate).Set(value)` (`pkg/featuregate/feature_gate.go`), the `flag.Value` method that `flag` calls with
the text after `--feature-gates=`, on a gate its caller owns, closed or not (`AddFlag` closes it before): if
`value` is well formed (`parseGates`: `key=value` pieces between commas, each value a boolean, the last
value of a key winning) and its features may be set (`setOk`), it returns nil and the features set are
`setGates`'s; otherwise it returns an error, and the gate is as before. `Enabled` then answers
`gateValue_setGates` (`FlagLemmas.lean`). Lean-first (p2-su-gate, 2026-12-24).

The premise on `AllAlpha` and `AllBeta` is `SetFromMap`'s (its file header). The premise on the length is `strings.SplitN`'s (`len(s)+1` overflows at `2^63-1`, a length no machine has).

`spec` is not linked, as `SetFromMap.spec` is not (its file header); `specErr`, for a value that is malformed or
names a feature that cannot be set, is.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit
public import Spec.fmt.ErrorfErrs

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
abbrev featuregate.featureGate.Set.spec : Prop :=
  ∀ (p : Loc) (value : GoString) (c : Bool)
    (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
  value.length < 2 ^ 63 - 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗
      (⌜∀ M, featuregate.parseGates value = some M → featuregate.noSpecials M⌝ ∨ featuregate.gateSpecials p) }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"Set")) (Val #value))
  {{ (err : GoInterface), RET #err;
      (∃ M, ⌜featuregate.parseGates value = some M ∧ featuregate.setOk K M ∧ err = interface.nil⌝ ∗
          featuregate.ownGateAt p c K (featuregate.setGates K E M)) ∨
        (⌜∀ M, featuregate.parseGates value = some M → ¬ featuregate.setOk K M⌝ ∗
          featuregate.ownGateAt p c K E ∗ ∃ ei : GoInterfaceOk, ⌜err = interface.ok ei⌝ ∗ errOk ei) }}

/-- `spec` for a value that `Set` refuses: an error, and the gate as before. -/
abbrev featuregate.featureGate.Set.specErr : Prop :=
  ∀ (p : Loc) (value : GoString) (c : Bool)
    (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
  value.length < 2 ^ 63 - 1 → (∀ M, featuregate.parseGates value = some M → ¬ featuregate.setOk K M) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗
      (⌜∀ M, featuregate.parseGates value = some M → featuregate.noSpecials M⌝ ∨ featuregate.gateSpecials p) }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"Set")) (Val #value))
  {{ (ei : GoInterfaceOk), RET #(interface.ok ei); featuregate.ownGateAt p c K E ∗ errOk ei }}

end spec

end EtcdGrove
end Perennial
