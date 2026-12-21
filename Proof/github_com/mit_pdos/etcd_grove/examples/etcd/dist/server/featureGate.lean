/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/featureGate.lean` (#99 boot, 2026-12-19):
`NewDefaultServerFeatureGate` gives the gate owned (`ownFeatureGate`); the assertion to `MutableFeatureGate`
succeeds (a `*featureGate` implements it); (#99 option A) `OverrideDefault` of both checks and the member's defrag mode
(registered, unlocked alpha or beta), the known features `knownChecks`; the gate given up at them, each feature's value its
new default (`gateValue_override_*`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.featureGate
public import Spec.go_etcd_io.etcd.server.v3.features.NewDefaultServerFeatureGate
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__OverrideDefault

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode map Net

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The server's gate's known features with the two checks' defaults overridden. -/
abbrev knownChecks (b1 b2 : Bool) : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec :=
  <[go!"CompactHashCheck" := { featuregate.spec false go!"ALPHA" with Default' := b2 }]>
    (<[go!"InitialCorruptCheck" := { featuregate.spec false go!"ALPHA" with Default' := b1 }]> serverGateKnown)

theorem known_initial : serverGateKnown !! go!"InitialCorruptCheck" = some (featuregate.spec false go!"ALPHA") := by
  simp (config := { decide := true }) [serverGateKnown, serverFeatureSpecs, GMap.lookup_insert_eq_iff,
    featuregate.spec]

theorem known_compact (b1 : Bool) :
    (<[go!"InitialCorruptCheck" := { featuregate.spec false go!"ALPHA" with Default' := b1 }]> serverGateKnown)
      !! go!"CompactHashCheck" = some (featuregate.spec false go!"ALPHA") := by
  simp (config := { decide := true }) [serverGateKnown, serverFeatureSpecs, GMap.lookup_insert_eq_iff,
    featuregate.spec]

theorem knownChecks_ok (b1 b2 : Bool) :
    (∀ g ∈ serverFeatures, ((knownChecks b1 b2) !! g).isSome) ∧ featureLabelsOk (knownChecks b1 b2) :=
  featureOk_override _ _ _ b2 (known_compact b1)
    (featureOk_override _ _ _ b1 known_initial ⟨serverFeatures_registered, serverGate_featureLabelsOk⟩)

theorem known_defrag (b1 b2 : Bool) :
    (knownChecks b1 b2) !! go!"NonBlockingDefrag" = some (featuregate.spec true go!"BETA") := by
  simp (config := { decide := true }) [knownChecks, serverGateKnown, serverFeatureSpecs,
    GMap.lookup_insert_eq_iff, featuregate.spec]

theorem knownGate_ok (b1 b2 nb : Bool) :
    let K := <[go!"NonBlockingDefrag" := { featuregate.spec true go!"BETA" with Default' := nb }]>
      (knownChecks b1 b2)
    (∀ g ∈ serverFeatures, (K !! g).isSome) ∧ featureLabelsOk K :=
  featureOk_override _ _ _ nb (known_defrag b1 b2) (knownChecks_ok b1 b2)

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

theorem featureGate.wp_proof
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_OD : featuregate.featureGate.OverrideDefault.spec (GF := GF) (hG := hG)) :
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
  icases Hown with ⟨-, Hg, -, #Hfz⟩
  -- (#99 option A) `m.OverrideDefault(InitialCorruptCheck, ...)`, then `(CompactHashCheck, ...)`
  wp_apply (wp_OD p _ ∅ _ _ _ known_initial rfl (by simp (config := { decide := true }) [featuregate.spec])
    (by simp (config := { decide := true }) [featuregate.spec])) $$ [Hg] as Hg
  · iframe Hg
  (try wp_auto)
  wp_apply (wp_OD p _ ∅ _ _ _ (known_compact _) rfl (by simp (config := { decide := true }) [featuregate.spec])
    (by simp (config := { decide := true }) [featuregate.spec])) $$ [Hg] as Hg
  · iframe Hg
  (try wp_auto)
  wp_apply (wp_OD p _ ∅ _ _ _ (known_defrag _ _) rfl (by simp (config := { decide := true }) [featuregate.spec])
    (by simp (config := { decide := true }) [featuregate.spec])) $$ [Hg] as Hg
  · iframe Hg
  imod (featuregate.ownGate_freeze _ _ _) $$ Hg with #Hgate
  (try wp_auto)
  ihave ⟨#Hfg, #Hv⟩ := Hfz $$ %_ %∅ %(knownGate_ok _ _ _) Hgate
  iapply HΦ
  isplitr
  · ipureintro; exact Hpnn
  iframe Hfg
  isplitl []
  · ihave #H1 := Hv $$ %go!"InitialCorruptCheck"
    ihave #H2 := H1 $$ []
    · ipureintro; exact (knownGate_ok _ _ _).1 _ (by simp [serverFeatures])
    iExactEq H2
    try congr 1
    try simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff]
  isplitl []
  · ihave #H1 := Hv $$ %go!"CompactHashCheck"
    ihave #H2 := H1 $$ []
    · ipureintro; exact (knownGate_ok _ _ _).1 _ (by simp [serverFeatures])
    iExactEq H2
    try congr 1
    try simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff]
    try word
  isplitl []
  · ihave #H1 := Hv $$ %go!"LeaseCheckpoint"
    ihave #H2 := H1 $$ []
    · ipureintro; exact (knownGate_ok _ _ _).1 _ (by simp [serverFeatures])
    iExactEq H2
    try congr 1
    try simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, serverGateKnown, serverFeatureSpecs, featuregate.spec]
  · ihave #H1 := Hv $$ %go!"NonBlockingDefrag"
    ihave #H2 := H1 $$ []
    · ipureintro; exact (knownGate_ok _ _ _).1 _ (by simp [serverFeatures])
    iExactEq H2
    try congr 1
    try simp (config := { decide := true }) [featuregate.gateValue, GMap.lookup_insert_eq_iff, serverGateKnown, serverFeatureSpecs, featuregate.spec]

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
