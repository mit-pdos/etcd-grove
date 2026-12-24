/-
`(*featureGate).SetFromMap(m)` (`pkg/featuregate/feature_gate.go`), on a gate its caller owns, closed or not
(`ownGateAt`), and with what the method reads besides (`gateEnv`: `New`'s): if every feature of `m` is
registered and none locked to another value (`setOk`), it returns nil and the features set are `setGates K E M`
(`M`'s, over those set before; and `AllAlpha`, `AllBeta` in `M` set the alpha, beta features set by
neither); otherwise it returns an error, and the gate is as before. `m` is only read. Lean-first
(p2-su-gate, 2026-12-24).

For `AllAlpha` or `AllBeta` in `m` the method calls a function of the gate's `special` map, of which `gateEnv` says
only the keys: the premise is `gateSpecials`, which no spec gives yet (featuregate's package fact, which `New` reads,
has only the keys too). A map with neither (`noSpecials`), as the server's command line gives, needs nothing.

`spec` is not linked: on success the method logs `fmt.Sprintf("feature gates: %v", f.enabled)`, a struct (an
`atomic.Value`) that holds a map, at which Perennial's model of `fmt` is stuck (`reflect.Value.Field`). The proof
takes that one call as a hypothesis (`featuregate.sprintfEnabled.law`, `Proof/.../featuregate/SprintfEnabled.lean`).
`specErr`, the half that does not reach it (`setOk` false), is proved with no hypothesis.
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
abbrev featuregate.featureGate.SetFromMap.spec : Prop :=
  ∀ (p mm : Loc) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E M : GMap GoString Bool) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗
      (⌜featuregate.noSpecials M⌝ ∨ featuregate.gateSpecials p) ∗ mm ↦${dq} M }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"SetFromMap")) (Val #mm))
  {{ (err : GoInterface), RET #err; mm ↦${dq} M ∗
      ((⌜featuregate.setOk K M ∧ err = interface.nil⌝ ∗
          featuregate.ownGateAt p c K (featuregate.setGates K E M)) ∨
        (⌜¬ featuregate.setOk K M⌝ ∗ featuregate.ownGateAt p c K E ∗
          ∃ ei : GoInterfaceOk, ⌜err = interface.ok ei⌝ ∗ errOk ei)) }}

/-- `spec` for a map that `SetFromMap` refuses: an error, and the gate as before. -/
abbrev featuregate.featureGate.SetFromMap.specErr : Prop :=
  ∀ (p mm : Loc) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E M : GMap GoString Bool) (dq : DFrac),
  ¬ featuregate.setOk K M →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗
      (⌜featuregate.noSpecials M⌝ ∨ featuregate.gateSpecials p) ∗ mm ↦${dq} M }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"SetFromMap")) (Val #mm))
  {{ (ei : GoInterfaceOk), RET #(interface.ok ei); mm ↦${dq} M ∗
      featuregate.ownGateAt p c K E ∗ errOk ei }}

end spec

end EtcdGrove
end Perennial
