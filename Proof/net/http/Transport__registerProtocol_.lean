/-
`(*http.Transport).registerProtocol` (see its spec): under `altMu`, owned; the map loaded, cloned (`maps.Clone`; `nil`
of none, so a fresh map), extended and stored.
-/
module

public import Spec.net.http.Transport__registerProtocol_
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.sync.MutexOwned
public import Perennial.Proof.maps.Link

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
variable [package_sem : _root_.Perennial.net.http.Assumptions]

theorem http.Transport.registerProtocol.wp_proof :
    http.Transport.registerProtocol.spec (GF := GF) (hG := hG) := by
  intro t scheme rt v M Hh2 Hh3 HM
  wp_start as ⟨Hmu, Hv, HM⟩
  wp_alloc res as Hres
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply sync.wp_Mutex_Lock_owned $$ Hmu as Hmu
  try wp_auto
  rw [decide_eq_false Hh2]
  try wp_auto
  rw [decide_eq_false Hh3]
  try wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists _
  iframe Hv
  iintro Hv
  imod Hclose with -
  imodintro
  unfold http.altProtosAt
  icases HM with (⟨%hv, %hM⟩ | ⟨%m, %hv, Hm⟩)
  · subst hv; subst hM
    try wp_auto
    rw [show (zero_val GoMap) = map.nil from rfl]
    try wp_auto
    wp_apply (_root_.Perennial.maps.wp_Clone (K := GoString) (V := GoInterface)).2
    try wp_auto
    wp_apply (wp_map_make1 (K := GoString) (V := GoInterface) go.string _root_.Perennial.net.http.RoundTripper.ty) as %nm Hnm
    try wp_auto
    wp_apply wp_mapInsert $$ Hnm as Hnm
    wp_apply_core sync.atomic.Value.wp_Store _ _ (by simp [interface.mkOk]) $$ [] [-]
    · iPkgInit
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    inext
    iexists _
    iframe Hv
    isplitr
    · ipureintro; trivial
    iintro Hv
    imod Hclose with -
    imodintro
    try wp_auto
    wp_apply sync.wp_Mutex_Unlock_owned $$ Hmu as Hmu
    try wp_auto
    iapply HΦ
    iframe
  · subst hv
    try wp_auto
    wp_apply +noauto wp_map_lookup2 $$ Hm as Hm
    rw [HM]
    simp only [Option.isSome_none, Option.getD_none]
    try wp_auto
    wp_apply (_root_.Perennial.maps.wp_Clone (K := GoString) (V := GoInterface)).1 $$ Hm as %nm ⟨-, Hnm⟩
    ihave %Hnn := ownMap_not_nil _ _ _ $$ Hnm
    try wp_auto
    rw [decide_eq_false Hnn]
    try wp_auto
    wp_apply wp_mapInsert $$ Hnm as Hnm
    wp_apply_core sync.atomic.Value.wp_Store _ _ (by simp [interface.mkOk]) $$ [] [-]
    · iPkgInit
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    inext
    iexists _
    iframe Hv
    isplitr
    · ipureintro; rfl
    iintro Hv
    imod Hclose with -
    imodintro
    try wp_auto
    wp_apply sync.wp_Mutex_Unlock_owned $$ Hmu as Hmu
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
