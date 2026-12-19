/-
`(*featureGate).SetFromMap(m)` (`pkg/featuregate/feature_gate.go:210-249`), on a gate its caller owns
(`ownGate`), with the gate's logger and special map (`gateEnv`), of a map of registered features it may
set (`setFromMapOk`): the features set become `m` over the ones set before (`M ∪ E`: `m`'s values win),
the registered ones are unchanged, and it returns `nil`. `m` is only read. Lean-first (#99 boot,
2026-12-19: the dist server's `featureGate` sets `InitialCorruptCheck` and `CompactHashCheck`).

Not specified (no verified caller does it): an unknown feature or one locked to another value (an
error), the special gates `AllAlpha`/`AllBeta` (their function also sets every alpha or beta gate), a GA
or deprecated feature (a `Warn` line printing the named `Feature` with `%s`, which Perennial's `fmt`
formats by reflection, `pp.printValue`, stuck).

**Not provable at the Perennial pin** (2026-12-19, `notes/perennial-changes.md`, "fmt: `%v` of a value
with no `String`/`Error` method"): the last line, `f.lg.Info(fmt.Sprintf("feature gates: %v",
f.enabled))`, formats an `atomic.Value` (a struct holding a `map[Feature]bool`), which Go prints by
reflection (`{map[CompactHashCheck:true ...]}`) and Perennial's `pp.printValue` leaves stuck.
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
abbrev featuregate.featureGate.SetFromMap.spec : Prop :=
  ∀ (p mp : Loc) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E M : GMap GoString Bool) (dq : DFrac),
  featuregate.setFromMapOk K M →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      featuregate.ownGate p K E ∗ featuregate.gateEnv p ∗ mp ↦${dq} M }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"SetFromMap")) (Val #mp))
  {{ RET #interface.nil; featuregate.ownGate p K (M ∪ E) ∗ mp ↦${dq} M }}

end spec

end EtcdGrove
end Perennial
