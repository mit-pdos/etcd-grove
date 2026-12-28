/-
`setUnsetAlphaGates(known, enabled, val)` (`pkg/featuregate/feature_gate.go`), what `SetFromMap` calls for the
feature `AllAlpha`: every known feature whose `PreRelease` is `Alpha` and that `enabled` does not have is set to
`val` in `enabled` (`stageGates`). `known` is only read. Lean-first (p2-su-gate, 2026-12-24).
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
abbrev featuregate.setUnsetAlphaGates.spec : Prop :=
  ∀ (km em : Loc) (dq : DFrac) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E : GMap GoString Bool) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ km ↦${dq} K ∗ em ↦$ E }}
    (App (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetAlphaGates))
      (Val #km)) (Val #em)) (Val #b))
  {{ RET #(); km ↦${dq} K ∗ em ↦$ (E ∪ featuregate.stageGates K go!"ALPHA" b) }}

end spec

end EtcdGrove
end Perennial
