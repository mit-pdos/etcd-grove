/-
TODO
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__SetFromMap
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetAlphaGates
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetBetaGates
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Perennial.Spec.fmt.Sprintf
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.SprintfEnabled
public import Spec.maps.Copy
public import Proof.maps.CopyPrefix
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.sync.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

theorem featuregate.featureGate.SetFromMap.wp_core
    (wp_Copy : maps.Copy.spec (GF := GF) (hG := hG))
    (wp_Alpha : featuregate.setUnsetAlphaGates.spec (GF := GF) (hG := hG))
    (wp_Beta : featuregate.setUnsetBetaGates.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (p mm : Loc) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E M : GMap GoString Bool) (dq : DFrac)
    (hlaw : featuregate.setOk K M → featuregate.sprintfEnabled.law (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
        featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗ mm ↦${dq} M }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
        @!! go!"SetFromMap")) (Val #mm))
    {{ (err : GoInterface), RET #err; mm ↦${dq} M ∗
        ((⌜featuregate.setOk K M ∧ err = interface.nil⌝ ∗
            featuregate.ownGateAt p c K (featuregate.setGates K E M)) ∨
          (⌜¬ featuregate.setOk K M⌝ ∗ featuregate.ownGateAt p c K E ∗
            ∃ ei : GoInterfaceOk, ⌜err = interface.ok ei⌝ ∗ errOk ei)) }} := by
  unfold featuregate.ownGateAt featuregate.gateMaps featuregate.gateEnv
  wp_start
  icases Hpre with ⟨⟨#Hmu, ⟨%km, %em, Hkn, #HK, Hen, #HE⟩, Hcl⟩, ⟨%lg, %sm, #Hlg, #Hlgok, #Hsp, #Hsm⟩, Hmm⟩
  wp_alloc res as Hres
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock _ _ _ $$ [$Hmu] as ⟨Hlocked, -⟩
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec.ty) as %nk Hnk
  try wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists _
  iframe Hkn
  iintro Hkn
  imod Hclose with -
  imodintro
  try wp_auto
  wp_apply (wp_Copy (K := GoString) (V := _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) nk km DFrac.discard ∅ K) $$ [Hnk] as ⟨Hnk, -⟩
  · iframe Hnk; iexact HK
  try wp_auto
  rw [GMap.map_union_empty]
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty go.bool) as %ne Hne
  try wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists _
  iframe Hen
  iintro Hen
  imod Hclose with -
  imodintro
  try wp_auto
  wp_apply (wp_Copy (K := GoString) (V := Bool) ne em DFrac.discard ∅ E) $$ [Hne] as ⟨Hne, -⟩
  · iframe Hne; iexact HE
  try wp_auto
  rw [GMap.map_union_empty]
  trace_state
  sorry

end proof

end EtcdGrove
end Perennial
