/-
`(*featureGate).KnownFeatures()` (`pkg/featuregate/feature_gate.go`): a line of text for each registered feature that is
neither GA nor deprecated (`knownLines`), sorted, in a slice the caller owns. It only reads the gate
(`gateMaps`, at any fraction). The premise on the number of lines is `sort.Strings`'s. Lean-first
(p2-su-gate, 2026-12-24).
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
abbrev featuregate.featureGate.KnownFeatures.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E : GMap GoString Bool),
  (featuregate.knownLines K).length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ featuregate.gateMaps p dq K E }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"KnownFeatures")) (Val #()))
  {{ (sl : GoSlice) (l : List GoString), RET #sl; featuregate.gateMaps p dq K E ∗ sl ↦* l ∗
      ⌜featuregate.sortedOf (featuregate.knownLines K) l⌝ }}

end spec

end EtcdGrove
end Perennial
