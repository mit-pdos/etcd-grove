/-
`features.NewDefaultServerFeatureGate` (see its spec): `featuregate.New` of `fmt.Sprintf`'s name,
`Add(DefaultEtcdServerFeatureGates)` (the server's features are not featuregate's own: `addCompat`,
so no error and no panic); (#99 boot, 2026-12-19) the gate returned owned (`ownFeatureGate`), with
`Enabled`'s and `GetAll`'s specs packaged for when the caller gives it up (until then given up here,
`ownGate_freeze`). featuregate-3, 2026-11-23; until then a
trust-boundary axiom (2026-10-18, item 9, point 7).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.features.NewDefaultServerFeatureGate
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.New
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__Add
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__Enabled
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__GetAll
public import Perennial.Proof.fmt.Results
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map go_etcd_io.etcd.server.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : features.Assumptions]

theorem features.NewDefaultServerFeatureGate.wp_proof [HasExt reflectExt]
    (wp_New : featuregate.New.spec (GF := GF) (hG := hG))
    (wp_Add : featuregate.featureGate.Add.spec (GF := GF) (hG := hG))
    (wp_Enabled : featuregate.featureGate.Enabled.spec (GF := GF) (hG := hG))
    (wp_GetAll : featuregate.featureGate.GetAll.spec (GF := GF) (hG := hG)) :
    features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG) := by
  intro name lg
  wp_start as Hlg
  ihave #Hfact : featuresInit (GF := GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold featuresInit at Hfact
  icases Hfact with ⟨%m, #Hdm, #Hm⟩
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #name]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%sServerFeatureGate"
    [.dir none _root_.Perennial.fmt.verb_s, .lit go!"ServerFeatureGate"] _ _ _ _ (by fmt_encode)
    (by fmt_fits) (.str name _ _ .nil) $$ [$Hsl] as %gname -
  wp_apply wp_New $$ [Hlg] as %p ⟨%Hpnn, Hg, #Henv⟩
  · iframe Hlg; try iPkgInit
  wp_apply +noauto (wp_Add p m featuregate.defaultKnown serverFeatureSpecs ∅ DFrac.discard
    serverFeatureSpecs_addCompat) $$ [Hg] as ⟨Hg, -⟩
  · iframe Hg; iexact Hm
  ihave #Hfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate $$ []
  · iPkgInit
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact Hpnn
  unfold ownFeatureGate
  isplitr
  · ipureintro; exact ⟨Hpnn, serverFeatures_registered, serverGate_featureLabelsOk⟩
  iframe Hg Henv
  -- (#99 boot) once given up at any known features `K'` (the server's registered, valid labels) and features
  -- set `E'`: `Enabled`'s and `GetAll`'s specs
  iintro !> %K' %E' %hK' #Hgate
  isplitl []
  · unfold isFeatureGate
    iexists _, K'
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact hK'
    isplitr
    · iintro %f
      imodintro
      iintro %Φ' %hf
      imodintro
      iintro HΦ'
      wp_apply (wp_Enabled p _ E' f (Or.inr hf))
      · iexact Hgate
      iapply HΦ'
      itrivial
    · iintro !> %Φ'
      imodintro
      iintro - HΦ'
      wp_apply (wp_GetAll p _ E') as %m Hm
      · iexact Hgate
      iapply HΦ'
      iexact Hm
  · iintro !> %f %hf
    unfold featureIs
    iexists _
    isplitr
    · ipureintro; rfl
    iintro !> %Φ'
    imodintro
    iintro - HΦ'
    wp_apply (wp_Enabled p _ E' f (Or.inr hf))
    · iexact Hgate
    iapply HΦ'
    itrivial

end proof

end EtcdGrove
end Perennial
