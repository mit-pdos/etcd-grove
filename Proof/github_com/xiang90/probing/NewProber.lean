/- NewProber constructs a mutex protecting the map and one close right per
target. Each removal consumes exactly the rights for the deleted entries. -/
module

public import Spec.github_com.xiang90.probing.NewProber
public import Perennial.Proof.sync.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

local notation "pr" => github_com.xiang90.probing.prober
local notation "stTy" => github_com.xiang90.probing.status.ty

private theorem remove_one (p : Loc) (id : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗
       ∃ γ, sync.isMutex γ (structFieldRef pr go!"mu" p) (probing.targets p) }}
      (App (Val (p @!! go.GoType.PointerType github_com.xiang90.probing.prober.ty @!! go!"Remove")) (Val #id))
    {{ (e : GoInterface), RET #e; True }} := by
  wp_start as ⟨%γ, #Hmu⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing $$ []
  · iPkgInit
  ihave Hf : (github_com.xiang90.probing.proberInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hi
  iunfold github_com.xiang90.probing.proberInit at Hf
  icases Hf with ⟨%err, %_, #Herr, -⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold probing.targets at HR
  icases HR with ⟨%m, %M, Hrec, Hm, Hchs⟩
  try wp_auto
  wp_apply wp_map_lookup2 $$ [$Hm] as Hm
  cases hM : M !! id with
  | some s =>
    icases (BigSepM.bigSepM_delete (Φ := fun _ s => probing.target s) hM).1 $$ Hchs with ⟨Hs, Hchs⟩
    iunfold probing.target at Hs
    icases Hs with ⟨%c, %γc, #Hfield, Hch, -⟩
    simp only [Option.isSome_some, Option.getD_some, decide_true]
    try wp_auto
    wp_apply wp_broadcast_chan_close c γc iprop(True) $$ [$Hch] as -
    · imodintro; itrivial
    wp_apply wp_mapDelete $$ [$Hm] as Hm
    wp_apply sync.Mutex.wp_Unlock _ _ (probing.targets p) $$ [$Hmu $Hlk Hrec Hm Hchs]
    · inext; iunfold probing.targets; iexists _, _; iframe
    iapply HΦ; itrivial
  | none =>
    try wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ (probing.targets p) $$ [$Hmu $Hlk Hrec Hm Hchs]
    · inext; iunfold probing.targets; iexists _, _; iframe
    iapply HΦ; itrivial

private theorem remove_all (p : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗
       ∃ γ, sync.isMutex γ (structFieldRef pr go!"mu" p) (probing.targets p) }}
      (App (Val (p @!! go.GoType.PointerType github_com.xiang90.probing.prober.ty @!! go!"RemoveAll")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨%γ, #Hmu⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold probing.targets at HR
  icases HR with ⟨%m, %M, Hrec, Hm, Hchs⟩
  try wp_auto
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  wp_func_lits
  iapply wp_map_for_range (K := GoString) (V := Loc) (fun keys i => iprop(
    ∃ (x : Loc) (rest : GMap GoString Loc), s_ptr ↦ x ∗
      ([∗map] _id ↦ t ∈ rest, probing.target t) ∗
      ⌜0 ≤ i ∧ ∀ j k, i.toNat ≤ j → keys[j]? = some k → rest !! k = M !! k⌝))
    _ go.string (go.GoType.PointerType stTy) m M (DFrac.own 1) $$ Hm
  iintro %keys ⟨%_, %_, %Hnd⟩
  isplitl [s Hchs]
  · iexists _, M
    iframe
    ipureintro; exact ⟨by decide, fun _ _ _ _ => rfl⟩
  isplitr
  · imodintro
    iintro %i %k %v ⟨%Hk, %Hv⟩ ⟨%x, %rest, s, Hchs, %Hi, %Hrest⟩
    have h : rest !! k = some v := (Hrest _ k (Nat.le_refl _) Hk).trans Hv
    icases (BigSepM.bigSepM_delete (Φ := fun _ s => probing.target s) h).1 $$ Hchs with ⟨Hs, Hchs⟩
    iunfold probing.target at Hs
    icases Hs with ⟨%c, %γc, #Hfield, Hch, -⟩
    wp_auto
    wp_apply wp_broadcast_chan_close c γc iprop(True) $$ [$Hch] as -
    · imodintro; itrivial
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists v, GMap.delete k rest
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    intro j k' hj hk'
    have hne : k ≠ k' := by
      obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 Hk
      obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hk'
      exact List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 Hnd) _ _ hn hm (by omega)
    rw [GMap.lookup_delete_ne _ hne]
    exact Hrest _ _ (by omega) hk'
  iintro - -
  wp_apply (wp_map_make1 (K := GoString) (V := Loc)) as %m' Hm'
  wp_apply sync.Mutex.wp_Unlock _ _ (probing.targets p) $$ [$Hmu $Hlk Hrec Hm']
  · inext; iunfold probing.targets; iexists m', ∅; iframe
    iapply BigSepM.bigSepM_empty.2; itrivial
  iapply HΦ; itrivial

theorem probing.NewProber.wp_proof : probing.NewProber.spec (GF := GF) (hG := hG) := by
  intro rt hrt
  wp_start
  iapply wp_fupd
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Loc)) as %m Hm
  irename tr => Harg
  irename «$r0» => Hp
  generalize «$r0_ptr» = l at *
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  cases rt
  case nil => exact False.elim (hrt rfl)
  simp only
  wp_auto
  ipersist tr
  imod sync.init_Mutex (probing.targets l) ⊤ (structFieldRef pr go!"mu" l) $$ mu [targets Hm] with #Hmu
  · inext; iunfold probing.targets; iexists m, ∅; iframe
    iapply BigSepM.bigSepM_empty.2; itrivial
  imodintro
  iapply HΦ
  iunfold probing.newProberOk
  iexists ⟨go.GoType.PointerType github_com.xiang90.probing.prober.ty, #l⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro %Ψ !> - HΨ
    wp_apply remove_all l $$ [Hmu]
    · iexact Hmu
    iapply HΨ; itrivial
  isplitr
  · iintro %id %Ψ !> - HΨ
    wp_apply remove_one l id $$ [Hmu] as %e -
    · iexact Hmu
    iapply HΨ; itrivial
  iunfold probing.newProberRet
  icases Hmu with ⟨%γ, #Hmu⟩
  iexists l, γ
  isplitr
  · ipureintro; exact ⟨Hnn, rfl⟩
  iframe #

end proof

end EtcdGrove
end Perennial
