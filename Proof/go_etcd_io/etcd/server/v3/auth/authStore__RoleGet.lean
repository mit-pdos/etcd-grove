/-
Proof of the spec of the same name (the auth plan's E2j, 2026-10-26). Lean-first (no Rocq
counterpart). The backend's `GetRole` answers from the latest state; the reply is `root`'s fixed
permission for `root`, else a copy of the role's permissions (`append` onto the response's nil
slice).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleGet
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminLemmas
public import Proof.go_etcd_io.etcd.server.v3.auth.RoleOutX

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.RoleGet.wp_proof :
    auth.authStore.RoleGet.spec (GF := GF) (hG := hG) := by
  intro st R M T hs r name bf sc be
  wp_start as ⟨#Hinv, Hreq, Hown, HWR⟩
  iunfold roleGetReqIs at Hreq
  icases Hreq with ⟨%Hr, #Hname⟩
  ihave #Hroot : rootPermOk $$ []
  · ihave Hai : (authInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hai with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, #H⟩, -⟩
    iexact H
  icases authErrVar_of_init .roleNotFound $$ Hpkg with ⟨%eNF, #HeNF⟩
  simp only [AuthErr.var]
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hen⟩
  ihave #Hbeok' := Hbeok
  iunfold authGetUserOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, -, #HGR, -⟩
  subst Hbi
  (try wp_auto)
  wp_bind (App (Val #(methods bi.ty go!"GetRole" bi.v)) (Val #name))
  iapply HGR $$ %hs %name [$HT $Hown]
  inext
  iintro %ro ⟨HT, Hown, %sta, %Hl, Hro⟩
  (try wp_auto)
  wp_if_destruct
  · -- no such role
    ihave %Hnone := auth.roleOutX_null sta name $$ Hro
    (try wp_auto)
    iapply HΦ
    iframe Hown
    isplitl [Hbe HT Hen]
    · iunfold authWRxU; iframe HT Hen Hbe Hbeok
    iexists sta
    isplitr
    · ipureintro; exact Hl
    iunfold roleGetOut
    simp only [show sta.roles.lookup name = none from Hnone]
    isplitr
    · ipureintro; trivial
    iunfold authErrOf
    simp only [AuthErr.var]
    iexists eNF
    iframe HeNF
    ipureintro; rfl
  ihave Hro' := auth.roleOutX_some _ sta name Hif $$ Hro
  icases Hro' with ⟨%ps, %rr, %Hrr, Hro⟩
  obtain ⟨Hlook, Hrrn, Hrrp, -⟩ := Hrr
  iunfold ownRoleX at Hro
  icases Hro with ⟨%rms, %rnm, %rkp, %pl, %rsc, Hrp, #Hrnm, Hrkp, -, %Hpl, Hperms⟩
  icases typedPointsto_split _ _ _ $$ Hrp with Hrp
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hrp
  (try wp_auto)
  wp_apply wp_bytes_to_string rnm rr.name DFrac.discard $$ [Hrnm] as -
  · iexact Hrnm
  (try wp_auto)
  obtain ⟨rt, hrt⟩ : ∃ x : GoString, x = go!"root" := ⟨_, rfl⟩
  rw [← hrt]
  wp_if_destruct
  · -- `root`: its fixed permission
    (try wp_auto)
    wp_apply wp_slice_literal (V := Loc) [_]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    ihave Hnil := ownSlice_nil (V := Loc) (DFrac.own 1)
    ihave Hnilc := ownSliceCap_nil (V := Loc)
    wp_apply (wp_slice_append slice.nil ([] : List Loc) _ [globalAddr rootPerm] (DFrac.own 1))
      $$ [$Hnil $Hnilc $Hlsl] as %sl' ⟨Hsl, -, -⟩
    (try wp_auto)
    iapply HΦ
    iframe Hown
    isplitl [Hbe HT Hen]
    · iunfold authWRxU; iframe HT Hen Hbe Hbeok
    iexists sta
    isplitr
    · ipureintro; exact Hl
    iunfold roleGetOut
    simp only [show sta.roles.lookup name = some ps from Hlook]
    isplitr
    · ipureintro; trivial
    iexists _, [globalAddr rootPerm], [⟨W32 2, [], [W8 0], []⟩]
    simp only [List.nil_append] at *
    iframe
    isplitr
    · ipureintro; trivial
    isplitr
    · ipureintro; left
      rw [← Hrrn]
      first | exact hrt | (unfold rootRole; exact hrt) | (subst Hif; exact hrt)
    iapply BigSepL2.bigSepL2_singleton.2
    iunfold rootPermOk at Hroot
    iexact Hroot
  -- another role: a copy of its permissions
  (try wp_auto)
  imod auth.ownPermsX_roC ⊤ pl rr.perms Hpl.1 $$ Hperms with Hperms
  ihave Hnil := ownSlice_nil (V := Loc) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := Loc)
  wp_apply (wp_slice_append slice.nil ([] : List Loc) rkp pl (DFrac.own 1))
    $$ [$Hnil $Hnilc $Hrkp] as %sl' ⟨Hsl, -, -⟩
  (try wp_auto)
  iapply HΦ
  iframe Hown
  isplitl [Hbe HT Hen]
  · iunfold authWRxU; iframe HT Hen Hbe Hbeok
  iexists sta
  isplitr
  · ipureintro; exact Hl
  iunfold roleGetOut
  simp only [show sta.roles.lookup name = some ps from Hlook]
  isplitr
  · ipureintro; trivial
  iexists _, pl, rr.perms.map auth.permCOf
  simp only [List.nil_append]
  iframe
  ipureintro; refine ⟨rfl, Or.inr ?_⟩
  rw [← Hrrp]
  unfold RoleRec.toRole
  rw [List.map_map]
  rfl

end proof

end EtcdGrove
end Perennial
