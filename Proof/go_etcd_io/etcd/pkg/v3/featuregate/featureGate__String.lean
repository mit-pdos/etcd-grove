/-
`(*featureGate).String` (see its spec): `enabled` loaded, the range over it appending a line per feature
(`fmt.Sprintf`), then `sort.Strings` and `strings.Join`.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__String
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas
public import Perennial.Spec.sort.Strings
public import Perennial.Spec.strings.Join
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

theorem featuregate.featureGate.String.wp_proof
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Strings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    featuregate.featureGate.String.spec (GF := GF) (hG := hG) := by
  intro p dq K E Hlen
  unfold featuregate.gateMaps
  wp_start
  icases Hpre with ⟨%km, %em, Hk, #HK, He, #HE⟩
  wp_auto
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %sl0 ⟨Hsl, Hcap⟩
  try wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ dq $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hcl
  inext
  iexists _
  iframe He
  iintro He
  imod Hcl with -
  imodintro
  try wp_auto
  wp_apply (wp_map_for_range (fun keys i => iprop(
      ∃ (sl : GoSlice) (vv : Bool) (kv : GoString),
      "pairs" ∷ pairs_ptr ↦ sl ∗
      "Hsl" ∷ sl ↦* ((keys.take i.toNat).filterMap fun k =>
        (E !! k).bind fun v => some (featuregate.gateLine k v)) ∗
      "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗
      "v" ∷ v_ptr ↦ vv ∗ "k" ∷ k_ptr ↦ kv ∗
      "%Hi" ∷ ⌜0 ≤ i⌝))) $$ HE
  iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
  isplitl [pairs Hsl Hcap v k]
  · iexists _, _, _
    simp only [Int.toNat_zero, List.take_zero, List.filterMap_nil]
    iframe
    ipureintro; simp
  isplitr
  · imodintro
    iintro %i %key %vl ⟨%Hkey, %Hlook⟩ ⟨%sl, %vv, %kv, pairs, Hsl, Hcap, v, k, %Hi⟩
    wp_auto
    have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty #key, interface.mkOk go.bool #vl]
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    try wp_auto
    wp_apply (_root_.Perennial.fmt.Sprintf_pure_of wp_Sprintf go!"%s=%t"
      [.dir none _root_.Perennial.fmt.verb_s, .lit go!"=", .dir none _root_.Perennial.fmt.verb_t] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.strArg _ _ _ _ (featuregate.feature_strArg key) (.bool vl _ _ .nil)))
      $$ [$Hasl] as %s ⟨-, %Hs⟩
    have hs : s = featuregate.gateLine key vl := by
      rw [Hs.2 (by fmt_noquote)]
      cases vl <;> simp (config := { decide := true }) [_root_.Perennial.fmt.render,
        _root_.Perennial.fmt.dirOutFn, featuregate.gateLine, featuregate.boolStr]
    subst hs
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [featuregate.gateLine key vl]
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
    simp only [List.filterMap_cons, List.filterMap_nil, Hlook, Option.bind_some]
    iframe
    ipureintro; omega
  · iintro ⟨%sl, %vv, %kv, pairs, Hsl, Hcap, v, k, %Hi⟩ -
    rw [show ((GMap.size E : Nat) : Int).toNat = keys.length by omega, List.take_length]
    have hperm := featuregate.toList_perm_keys E keys (fun k v => some (featuregate.gateLine k v)) Hmem Hnd
    rw [List.filterMap_eq_map'] at hperm
    replace hperm : (featuregate.gateLines E).Perm _ := hperm
    generalize (keys.filterMap fun k => (E !! k).bind fun v => some (featuregate.gateLine k v)) = l0 at hperm
    have hl := featuregate.length_intercalate_perm go!"," hperm
    have hl2 := featuregate.length_le_intercalate go!"," (by decide) l0
    wp_auto
    wp_apply wp_Strings $$ [$Hsl] as %l ⟨Hsl, %Hp, %Hsorted⟩
    · ipureintro; omega
    try wp_auto
    wp_apply wp_Join $$ [$Hsl] as -
    · ipureintro; rw [← featuregate.length_intercalate_perm go!"," Hp]; omega
    try wp_auto
    iapply HΦ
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
