/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/featureGate.lean` (#99 boot, 2026-12-19):
`NewDefaultServerFeatureGate` gives the gate owned (`ownFeatureGate`); the assertion to `MutableFeatureGate`
succeeds (a `*featureGate` implements it); `SetFromMap` of the two corruption checks' features (registered,
alpha, not locked, not special: `setFromMapOk_checks`); the gate given up (`ownFeatureGate_freeze`) at the
features set, whose values are the map's (`gateValue_checks_*`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.featureGate
public import Spec.go_etcd_io.etcd.server.v3.features.NewDefaultServerFeatureGate
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__SetFromMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode map Net

section pure
variable [GooseExts]

/-- The two checks' features may be set on the server's gate. -/
theorem setFromMapOk_checks (b1 b2 : Bool) :
    featuregate.setFromMapOk serverGateKnown
      (<[go!"CompactHashCheck" := b2]> (<[go!"InitialCorruptCheck" := b1]> (∅ : GMap GoString Bool))) := by
  intro k v h
  rw [GMap.lookup_insert_eq_iff] at h
  by_cases h1 : go!"CompactHashCheck" = k
  · subst h1
    refine ⟨featuregate.spec false go!"ALPHA", ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) [serverGateKnown, serverFeatureSpecs,
        GMap.lookup_insert_eq_iff, featuregate.spec]
  simp only [h1, ↓reduceIte] at h
  rw [GMap.lookup_insert_eq_iff] at h
  by_cases h2 : go!"InitialCorruptCheck" = k
  · subst h2
    refine ⟨featuregate.spec false go!"ALPHA", ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) [serverGateKnown, serverFeatureSpecs,
        GMap.lookup_insert_eq_iff, featuregate.spec]
  simp [h2] at h

theorem gateValue_checks_initial (b1 b2 : Bool) :
    featuregate.gateValue serverGateKnown
      (<[go!"CompactHashCheck" := b2]> (<[go!"InitialCorruptCheck" := b1]> (∅ : GMap GoString Bool)) ∪ ∅)
      go!"InitialCorruptCheck" = b1 := by
  simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, GMap.lookup_union]

theorem gateValue_checks_compact (b1 b2 : Bool) :
    featuregate.gateValue serverGateKnown
      (<[go!"CompactHashCheck" := b2]> (<[go!"InitialCorruptCheck" := b1]> (∅ : GMap GoString Bool)) ∪ ∅)
      go!"CompactHashCheck" = b2 := by
  simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, GMap.lookup_union]

theorem gateValue_checks_lease (b1 b2 : Bool) :
    featuregate.gateValue serverGateKnown
      (<[go!"CompactHashCheck" := b2]> (<[go!"InitialCorruptCheck" := b1]> (∅ : GMap GoString Bool)) ∪ ∅)
      go!"LeaseCheckpoint" = false := by
  simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, GMap.lookup_union,
    serverGateKnown, serverFeatureSpecs, featuregate.spec]

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

theorem featureGate.wp_proof
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_SFM : featuregate.featureGate.SetFromMap.spec (GF := GF) (hG := hG)) :
    featureGate.spec (GF := GF) (hG := hG) := by
  intro cv lg
  wp_start as #Hzl
  ihave #Pfeat : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.features $$ []
  · iPkgInit
  ihave #Pfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_FG $$ [] as %p ⟨%Hpnn, Hown⟩
  · (try isplitl []); (try iPkgInit); iright; iexact Hzl
  (try wp_auto)
  have hset : go.typeSetContains
      (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty)
      _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.MutableFeatureGate.ty = true := by
    go_type_set
  simp only [hset, ↓reduceIte]
  (try wp_auto)
  iunfold ownFeatureGate at Hown
  icases Hown with ⟨-, Hg, #Henv, #Hfz⟩
  -- the map literal `{InitialCorruptCheck: ..., CompactHashCheck: ...}`
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %mm Hmm
  (try wp_auto)
  wp_apply wp_mapInsert $$ Hmm as Hmm
  (try wp_auto)
  wp_apply wp_mapInsert $$ Hmm as Hmm
  (try wp_auto)
  wp_apply (wp_SFM p mm serverGateKnown ∅ _ (DFrac.own 1) (setFromMapOk_checks _ _)) $$ [Hg Hmm] as ⟨Hg, -⟩
  · iframe Hg Henv Hmm
  (try wp_auto)
  ihave Hg := featuregate.ownGate_freeze (GF := GF) (hG := hG) p _ _ $$ Hg
  imod Hg with #Hgate
  ihave ⟨#Hfg, #Hv⟩ := Hfz $$ Hgate
  iapply HΦ
  isplitr
  · ipureintro; exact Hpnn
  iframe Hfg
  isplitl []
  · ihave #H1 := Hv $$ %go!"InitialCorruptCheck"
    ihave #H2 := H1 $$ []
    · ipureintro; exact serverFeatures_registered _ (by simp [serverFeatures])
    iExactEq H2
    congr 1
    simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, GMap.lookup_union]
  isplitl []
  · ihave #H1 := Hv $$ %go!"CompactHashCheck"
    ihave #H2 := H1 $$ []
    · ipureintro; exact serverFeatures_registered _ (by simp [serverFeatures])
    iExactEq H2
    congr 1
    simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, GMap.lookup_union]
    try word
  · ihave #H1 := Hv $$ %go!"LeaseCheckpoint"
    ihave #H2 := H1 $$ []
    · ipureintro; exact serverFeatures_registered _ (by simp [serverFeatures])
    iExactEq H2
    congr 1
    simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, GMap.lookup_union, serverGateKnown, serverFeatureSpecs, featuregate.spec]

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
