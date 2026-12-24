/-
`(*featureGate).KnownFeatures` (see its spec): `known` loaded, the range over it appending a line per feature
that is neither GA nor deprecated (`fmt.Sprintf`), then `sort.Strings`.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__KnownFeatures
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas
public import Perennial.Spec.sort.Strings
public import Perennial.Spec.fmt.Sprintf
public import Perennial.Proof.sync.atomic.Link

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

theorem featuregate.featureGate.KnownFeatures.wp_proof
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Strings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG)) :
    featuregate.featureGate.KnownFeatures.spec (GF := GF) (hG := hG) := by
  intro p dq K E Hlen
  unfold featuregate.gateMaps
  wp_start
  icases Hpre with ⟨%km, %em, Hk, #HK, He, #HE⟩
  wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ dq $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hcl
  inext
  iexists _
  iframe Hk
  iintro Hk
  imod Hcl with -
  imodintro
  try wp_auto
  wp_apply (wp_map_for_range (fun keys i => iprop(
      ∃ (sl : GoSlice) (vv : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (kv : GoString),
      "known" ∷ known_ptr ↦ sl ∗
      "Hsl" ∷ sl ↦* ((keys.take i.toNat).filterMap fun k => (K !! k).bind (featuregate.knownLine k)) ∗
      "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗
      "v" ∷ v_ptr ↦ vv ∗ "k" ∷ k_ptr ↦ kv ∗
      "%Hi" ∷ ⌜0 ≤ i⌝))) $$ HK
  iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
  isplitl [known v k]
  · iexists _, _, _
    simp only [Int.toNat_zero, List.take_zero, List.filterMap_nil]
    iframe
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    ipureintro; simp
  isplitr
  · imodintro
    iintro %i %key %vl ⟨%Hkey, %Hlook⟩ ⟨%sl, %vv, %kv, known, Hsl, Hcap, v, k, %Hi⟩
    wp_auto
    have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
    by_cases hskip : vl.PreRelease' = go!"" ∨ vl.PreRelease' = go!"DEPRECATED"
    · have hl : featuregate.knownLine key vl = none := by unfold featuregate.knownLine; rw [ite_eq_left hskip]
      rcases hskip with h | h
      · rw [decide_eq_true h]
        try wp_auto
        unfold forMapPostcondition
        ileft
        isplitr
        · ipureintro; rfl
        iexists sl, _, _
        rw [htake, List.filterMap_append]
        simp only [List.filterMap_cons, List.filterMap_nil, Hlook, Option.bind_some, hl, List.append_nil]
        iframe
        ipureintro; omega
      · rw [decide_eq_false (show ¬ vl.PreRelease' = go!"" by rw [h]; simp)]
        try wp_auto
        rw [decide_eq_true h]
        try wp_auto
        unfold forMapPostcondition
        ileft
        isplitr
        · ipureintro; rfl
        iexists sl, _, _
        rw [htake, List.filterMap_append]
        simp only [List.filterMap_cons, List.filterMap_nil, Hlook, Option.bind_some, hl, List.append_nil]
        iframe
        ipureintro; omega
    have hl : featuregate.knownLine key vl = some (key ++ go!"=true|false (" ++ vl.PreRelease' ++
        go!" - default=" ++ featuregate.boolStr vl.Default' ++ go!")") := by
      unfold featuregate.knownLine; rw [ite_eq_right hskip]
    have h1 : ¬ vl.PreRelease' = go!"" := fun h => hskip (Or.inl h)
    have h2 : ¬ vl.PreRelease' = go!"DEPRECATED" := fun h => hskip (Or.inr h)
    rw [decide_eq_false h1]
    try wp_auto
    rw [decide_eq_false h2]
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty #key,
      interface.mkOk _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.prerelease.ty #vl.PreRelease', interface.mkOk go.bool #vl.Default']
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    try wp_auto
    wp_apply (_root_.Perennial.fmt.Sprintf_pure_of wp_Sprintf go!"%s=true|false (%s - default=%t)"
      [.dir none _root_.Perennial.fmt.verb_s, .lit go!"=true|false (", .dir none _root_.Perennial.fmt.verb_s,
        .lit go!" - default=", .dir none _root_.Perennial.fmt.verb_t, .lit go!")"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.strArg _ _ _ _ (featuregate.feature_strArg key)
        (.strArg _ _ _ _ (featuregate.prerelease_strArg vl.PreRelease') (.bool vl.Default' _ _ .nil))))
      $$ [$Hasl] as %s ⟨-, %Hs⟩
    have hs : featuregate.knownLine key vl = some s := by
      rw [Hs.2 (by fmt_noquote), hl]
      cases vl.Default' <;> simp (config := { decide := true }) [_root_.Perennial.fmt.render,
        _root_.Perennial.fmt.dirOutFn, featuregate.boolStr]
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [s]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    try wp_auto
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hlsl] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists sl', _, _
    rw [htake, List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, Hlook, Option.bind_some, hs]
    iframe
    ipureintro; omega
  · iintro ⟨%sl, %vv, %kv, known, Hsl, Hcap, v, k, %Hi⟩ -
    rw [show ((GMap.size K : Nat) : Int).toNat = keys.length by omega, List.take_length]
    have hperm := featuregate.toList_perm_keys K keys featuregate.knownLine Hmem Hnd
    replace hperm : (featuregate.knownLines K).Perm _ := hperm
    generalize (keys.filterMap fun k => (K !! k).bind (featuregate.knownLine k)) = l0 at hperm
    have hl2 := hperm.length_eq
    wp_auto
    wp_apply wp_Strings $$ [$Hsl] as %l ⟨Hsl, %Hp, %Hsorted⟩
    · ipureintro; omega
    try wp_auto
    iapply HΦ
    iframe Hsl
    isplitl
    · iexists km, em
      iframe
      isplitl []
      · iexact HK
      · iexact HE
    ipureintro
    exact ⟨hperm.trans Hp, Hsorted⟩

end proof

end EtcdGrove
end Perennial
