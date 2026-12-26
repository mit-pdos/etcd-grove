/-
**A feature gate as a `flag.Value`** (p2-su-gate, 2026-12-24): the three facts `flag`'s specs ask of a flag's value
(`Proof/flag/Defs.lean`: `isFlagValue`, `valueString`, `valueSet`), of a `*featureGate` its caller owns, over the
specs of its methods `String` and `Set`, taken as hypotheses. `Type` and `IsBoolFlag` play no part (`*featureGate` has
no `IsBoolFlag`). Lean-first.
-/
module

public import Proof.flag.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__String
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__Set

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

/-- The gate `p` as a `flag.Value`. -/
abbrev featuregate.flagValue [GooseExts] [GoGlobalContext] (p : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p

section values
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

theorem featuregate.flagValue_ok (p : Loc) :
    ⊢ flag.isFlagValue (GF := GF) (featuregate.flagValue p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

/-- `String` of an owned gate: the features set, sorted. -/
theorem featuregate.flagValue_string (wp_String : featuregate.featureGate.String.spec (GF := GF) (hG := hG))
    (p : Loc) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool) (l : List GoString)
    (hl : featuregate.sortedOf (featuregate.gateLines E) l)
    (hlen : (go!",".intercalate (featuregate.gateLines E)).length < 2 ^ 61) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ⊢ flag.valueString (featuregate.flagValue p) (go!",".intercalate l) (featuregate.ownGateAt p c K E) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hg HΦ
  unfold featuregate.ownGateAt
  icases Hg with ⟨#Hmu, Hmaps, Hcl⟩
  iapply (wp_String p (DFrac.own 1) K E hlen) $$ [Hmaps]
  · iframe Hmaps; iexact Hpkg
  inext
  iintro %l' ⟨Hmaps, %hl'⟩
  rw [featuregate.sortedOf_unique hl' hl]
  iapply HΦ
  iframe Hmaps Hcl
  iexact Hmu

/-- `Set` of an owned gate, with a value it accepts that sets neither `AllAlpha` nor `AllBeta`: nil, and the features set. -/
theorem featuregate.flagValue_set (wp_Set : featuregate.featureGate.Set.spec (GF := GF) (hG := hG))
    (p : Loc) (value : GoString) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E M : GMap GoString Bool)
    (hlen : value.length < 2 ^ 63 - 1) (hM : featuregate.parseGates value = some M) (hok : featuregate.setOk K M)
    (hsp : featuregate.noSpecials M)
    (hfit : (go!",".intercalate (featuregate.gateLines (featuregate.setGates K E M))).length < 2 ^ 61) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ featuregate.gateEnv p ⊢
      flag.valueSet (featuregate.flagValue p) value (featuregate.ownGateAt p c K E)
        (featuregate.ownGateAt p c K (featuregate.setGates K E M)) := by
  iintro ⟨#Hpkg, #Henv⟩
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hg HΦ
  iapply (wp_Set p value c K E hlen (fun M' h _ => by rw [hM] at h; cases h; exact hfit)) $$ [Hg]
  · iframe Hg; isplitr
    · iexact Hpkg
    isplitr
    · iexact Henv
    · ileft; ipureintro; intro M' h; rw [hM] at h; cases h; exact hsp
  inext
  iintro %err H
  icases H with (⟨%M', %h, Hg⟩ | ⟨%h, -⟩)
  · obtain ⟨h1, h2, rfl⟩ := h
    rw [hM] at h1; cases h1
    iapply HΦ $$ Hg
  · exact absurd hok (h M hM)

end values

end EtcdGrove
end Perennial
