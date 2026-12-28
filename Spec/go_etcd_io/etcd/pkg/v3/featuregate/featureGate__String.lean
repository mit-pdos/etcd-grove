/-
`(*featureGate).String()` (`pkg/featuregate/feature_gate.go`), the `flag.Value` method (`flag.FlagSet.Var` calls
it for the flag's default text): `key=value` of each feature set (`gateLines`), sorted and joined by commas.
It only reads the gate (`gateMaps`, at any fraction). The premise on the length is `strings.Join`'s.
Lean-first (p2-su-gate, 2026-12-24).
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
abbrev featuregate.featureGate.String.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E : GMap GoString Bool),
  (go!",".intercalate (featuregate.gateLines E)).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ featuregate.gateMaps p dq K E }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"String")) (Val #()))
  {{ (l : List GoString), RET #(go!",".intercalate l); featuregate.gateMaps p dq K E ∗
      ⌜featuregate.sortedOf (featuregate.gateLines E) l⌝ }}

end spec

end EtcdGrove
end Perennial
