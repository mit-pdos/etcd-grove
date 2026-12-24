/-
`(*featureGate).AddFlag(fs, flagName)` (`pkg/featuregate/feature_gate.go`): the gate is closed (`Add` then refuses new
features; `Set` still works) and registered in the flag set `fs` as the flag `flagName`, `feature-gates` if that
is empty: its value the gate itself, its default text the features set, its usage the lines of `KnownFeatures`. The gate
stays its caller's, who gives it to the flag set when it parses (`featuregate.flagValue_set`,
`Proof/.../featuregate/FlagValue.lean`). `fs.Var`'s premises are the caller's: a name `flag` accepts and that `fs` does not
have. The premises on lengths are `strings.Join`'s. Lean-first (p2-su-gate, 2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit
public import Proof.flag.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

/-- The name `AddFlag` registers: `flagName`, or `feature-gates` if it is empty. -/
def featuregate.addFlagName (flagName : GoString) : GoString :=
  if flagName = go!"" then go!"feature-gates" else flagName

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev featuregate.featureGate.AddFlag.spec : Prop :=
  ∀ (p fs : Loc) (flagName : GoString) (st : flag.FlagSetSt) (c : Bool)
    (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
  flag.nameOk (featuregate.addFlagName flagName) → featuregate.addFlagName flagName ∉ st.flags.map (·.Name') →
  (go!",".intercalate (featuregate.gateLines E)).length < 2 ^ 61 →
  (go!"\n".intercalate (featuregate.knownLines K)).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ featuregate.ownGateAt p c K E ∗ flag.ownFlagSet fs st }}
    (App (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
      @!! go!"AddFlag")) (Val #fs)) (Val #flagName))
  {{ (gates known : List GoString), RET #(); featuregate.ownGateAt p true K E ∗
      ⌜featuregate.sortedOf (featuregate.gateLines E) gates ∧
        featuregate.sortedOf (featuregate.knownLines K) known⌝ ∗
      flag.ownFlagSet fs (st.add ⟨featuregate.addFlagName flagName,
        go!"A set of key=value pairs that describe feature gates for alpha/experimental features. Options are:\n" ++
          go!"\n".intercalate known,
        interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p, go!",".intercalate gates⟩) }}

end spec

end EtcdGrove
end Perennial
