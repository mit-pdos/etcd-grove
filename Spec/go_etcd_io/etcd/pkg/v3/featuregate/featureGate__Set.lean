/-
`(*featureGate).Set(value)` (`pkg/featuregate/feature_gate.go`), the `flag.Value` method that `flag` calls with
the text after `--feature-gates=`, on a gate its caller owns, closed or not (`AddFlag` closes it before): if
`value` is well formed (`parseGates`: `key=value` pieces between commas, each value a boolean, the last
value of a key winning) and its features may be set (`setOk`), it returns nil and the features set are
`setGates`'s; otherwise it returns an error, and the gate is as before. `Enabled` then answers
`gateValue_setGates` (`FlagLemmas.lean`). Lean-first (p2-su-gate, 2026-12-24).

The premise on `AllAlpha` and `AllBeta` is `SetFromMap`'s (its file header). The premise on the length is `strings.SplitN`'s (`len(s)+1` overflows at `2^63-1`, a length no machine has).

The other premise on a length is `SetFromMap`'s, for the map that `value` spells: the text of the features set after
the call, which `SetFromMap` logs, does not overflow.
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
  (∀ M, featuregate.parseGates value = some M → featuregate.setOk K M →
    (go!",".intercalate (featuregate.gateLines (featuregate.setGates K E M))).length < 2 ^ 61) →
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

end spec

end EtcdGrove
end Perennial
