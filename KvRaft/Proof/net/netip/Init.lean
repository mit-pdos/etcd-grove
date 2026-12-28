-- The copy for the part `KvRaft/` of `Proof/net/netip/Init.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Package initialization of `net.netip`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`netipInit`, `netip/PkgInit.lean`): `z0` is the zero handle and `z4` a handle of the IPv4
detail, for good. Its initializer makes the handles of `z4` and `z6noz` (`unique.Make`: the local fact `hMake`,
over `netip/DetailKeys.lean`).
-/
module

public import KvRaft.Proof.net.netip.PkgInit
public import Perennial.Proof.internal.bytealg.Link
public import Perennial.Proof.internal.byteorder.Link
public import Perennial.Proof.strconv.Link
public import KvRaft.Proof.unique.Init
public import KvRaft.Proof.net.netip.DetailKeys
public import Perennial.Proof.sync.Link
public import Proof.runtime.PkgInitExt

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.netip.Assumptions]

namespace net.netip

theorem wp_initialize'_lb [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.net.netip get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.net.netip }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := unique.Handle addrDetail) z6noz _ as Hz6noz
  wp_apply wp_GlobalAlloc (V := unique.Handle addrDetail) z4 _ as Hz4
  wp_apply wp_GlobalAlloc (V := unique.Handle addrDetail) z0 _ as Hz0
  wp_apply (_root_.Perennial.unique.wp_initialize'_lb _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.internal.byteorder _root_.Perennial.internal.byteorder.initialize'
      EtcdGrove.ExternalInit.internal_byteorder _root_.Perennial.internal.byteorder.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.internal.bytealg _root_.Perennial.internal.bytealg.initialize'
      EtcdGrove.ExternalInit.internal_bytealg _root_.Perennial.internal.bytealg.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of z4))
  have hMake : ∀ d : addrDetail, {{ isPkgInit (PROP := IProp GF) pkg_id.unique }}
        (App (Val #(functions unique.Make [addrDetail.ty])) (Val #d))
      {{ (p : Loc), RET #(⟨p⟩ : unique.Handle addrDetail); unique.handleOf p d }} := by
    letI := unique.detailKeys
    intro d
    wp_start as #Hpkg
    ihave #Hi := unique.handlesInit_access $$ Hpkg
    ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
    · iPkgInit
    unfold unique.handlesInit
    icases Hi with ⟨%mref, %γ, #Hh, #Hmu⟩
    try wp_auto
    try wp_auto
    wp_apply wp_with_defer as %defer defer
    try wp_auto
    wp_apply _root_.Perennial.sync.Mutex.wp_Lock _ _ _ $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
    ihave ⟨%m, Hm, #Hents⟩ := (unique.handlesInv_open mref).1 $$ Hinv
    try wp_auto
    haveI := unique.detailKey_safe (GF := GF) d
    wp_apply wp_map_lookup2 go.any go.any mref m (unique.detailKey d) $$ Hm as Hm
    try wp_auto
    rcases hd : m !! (unique.detailKey d) with _ | v
    · rw [show decide ((none : Option GoInterface).isSome = true) = false from rfl]
      wp_auto
      wp_apply wp_mapInsert go.any mref m (unique.detailKey d) $$ Hm as Hm
      try wp_auto
      irename «$r0» => Hp
      ipersist Hp
      wp_apply _root_.Perennial.sync.Mutex.wp_Unlock γ (globalAddr unique.handlesMu) (unique.handlesInv mref) $$ [$Hsync $Hmu $Hown Hm]
      · iapply (unique.handlesInv_open mref).2
        iexists _
        iframe Hm
        imodintro
        iintro %d' %v %hv
        by_cases he : unique.detailKey d = unique.detailKey d'
        · rw [← he, GMap.lookup_insert] at hv
          cases hv
          have hd' := (unique.detailKey_inj (GF := GF) d d').1 he
          subst hd'
          iexists _
          isplitr
          · ipureintro; rfl
          · unfold unique.handleOf; iexact Hp
        · rw [GMap.lookup_insert_ne _ _ he] at hv
          iapply Hents $$ %d' %v %hv
      try wp_auto
      iapply HΦ
      unfold unique.handleOf; iexact Hp
    · ihave ⟨%p, %hv, #Hp⟩ := Hents $$ %d %v %hd
      subst hv
      simp only [Option.isSome_some, _root_.decide_true, Option.getD_some]
      wp_auto
      wp_apply _root_.Perennial.sync.Mutex.wp_Unlock γ (globalAddr unique.handlesMu) (unique.handlesInv mref) $$ [$Hsync $Hmu $Hown Hm]
      · iapply (unique.handlesInv_open mref).2
        iexists m
        iframe Hm
        iexact Hents
      try wp_auto
      iapply HΦ $$ Hp
  try wp_auto
  wp_apply hMake _ as %pz4 #Pz4
  try wp_auto
  -- translated initializer of z6noz))
  try wp_auto
  wp_apply hMake _ as %pz6noz #Pz6noz
  try wp_auto
  ipersist Hz0
  ipersist Hz4
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  try (isplitl []; · (imodintro; itrivial))
  imodintro
  unfold netipInit
  isplitl []
  · iexact Hz0
  iexists _
  iframe Hz4
  iexact Pz4

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.net.netip get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.net.netip }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end net.netip

end init

end Perennial
