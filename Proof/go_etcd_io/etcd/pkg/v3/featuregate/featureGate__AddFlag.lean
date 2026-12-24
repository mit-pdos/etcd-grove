/-
`(*featureGate).AddFlag` (see its spec): `closed` set under the lock (no invariant: the caller owns the gate), then
`KnownFeatures`, `strings.Join` and `flag.FlagSet.Var` with the gate as the value (`featuregate.flagValue_string`).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__AddFlag
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__KnownFeatures
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagValue
public import Spec.flag.FlagSet__Var
public import Perennial.Spec.strings.Join
public import Perennial.Proof.sync.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

theorem featuregate.featureGate.AddFlag.wp_proof
    (wp_KnownFeatures : featuregate.featureGate.KnownFeatures.spec (GF := GF) (hG := hG))
    (wp_String : featuregate.featureGate.String.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG))
    (wp_Var : flag.FlagSet.Var.spec (GF := GF) (hG := hG)) :
    featuregate.featureGate.AddFlag.spec (GF := GF) (hG := hG) := by
  intro p fs flagName st c K E Hname Hnew HlenE HlenK
  wp_start as ⟨Hg, Hfs⟩
  have hcount := featuregate.length_le_intercalate go!"\n" (by decide) (featuregate.knownLines K)
  obtain ⟨gates, hgates⟩ := featuregate.sortedOf_exists (featuregate.gateLines E)
  ihave #Hflag : isPkgInit (PROP := IProp GF) pkg_id.flag $$ []
  · iPkgInit
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ flagName_ptr ↦ featuregate.addFlagName flagName)))
    $$ [flagName]
  · unfold featuregate.addFlagName
    wp_if_destruct
    · unfold _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.defaultFlagName
      wp_auto
      iframe
      ipureintro; rfl
    · rw [ite_eq_right Hif]
      iframe
  iintro %v ⟨%hv, flagName⟩
  subst hv
  try wp_auto
  unfold featuregate.ownGateAt
  icases Hg with ⟨#Hmu, Hmaps, Hcl⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock _ _ _ $$ [$Hmu] as ⟨Hlocked, -⟩
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hmu $Hlocked]
  · itrivial
  try wp_auto
  wp_apply (wp_KnownFeatures p (DFrac.own 1) K E (by omega)) $$ [$Hmaps] as %sl %known ⟨Hmaps, Hsl, %hknown⟩
  try wp_auto
  wp_apply wp_Join $$ [$Hsl] as -
  · ipureintro; rw [← featuregate.length_intercalate_perm go!"\n" hknown.1]; omega
  try wp_auto
  wp_apply (wp_Var fs st (featuregate.flagValue p) (featuregate.addFlagName flagName) _ (go!",".intercalate gates)
    (featuregate.ownGateAt p true K E) Hname Hnew) $$ [$Hfs Hmaps Hcl] as ⟨Hfs, Hg⟩
  · isplitr
    · iapply featuregate.flagValue_ok
    isplitr
    · iapply (featuregate.flagValue_string wp_String p true K E gates hgates HlenE); iexact Hpkg
    unfold featuregate.ownGateAt
    iframe Hmaps Hcl
    iexists _; iexact Hmu
  try wp_auto
  iapply HΦ $$ %gates %known
  unfold featuregate.ownGateAt
  iframe Hg Hfs
  ipureintro
  exact ⟨hgates, hknown⟩

end proof

end EtcdGrove
end Perennial
