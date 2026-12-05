/-
**`etcdserverpb.AuthRoleGrantPermissionRequest` meets `PbMarshalFailOk`** (#37, 2026-12-05; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a content whose `Name` is valid UTF-8 (`appendOk`, its `marshals`; from
`AuthRoleGrantPermissionRequest.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`authRoleGrantPermissionReqFresh`, the one `pbAuthRoleGrantPermissionReqC_codecOk` uses; the size clauses and the appends are proved as there
(`PbAuthRoleGrantPermissionRequestCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequestCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbAuthRoleGrantPermissionReqC_marshalFailOk
    (wp_Size : AuthRoleGrantPermissionRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : AuthRoleGrantPermissionRequest.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleGrantPermissionRequest.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbAuthRoleGrantPermissionReqC (GF := GF)) pbAuthRoleGrantPermissionReqO := by
  unfold PbMarshalFailOk
  simp only [pbAuthRoleGrantPermissionReqC_ty, pbAuthRoleGrantPermissionReqC_roC, pbAuthRoleGrantPermissionReqC_size, pbAuthRoleGrantPermissionReqO_ownCFresh]
  try dsimp only [pbAuthRoleGrantPermissionReqO]
  refine ⟨fun (c : AuthRoleGrantPermissionReqC) => authRoleGrantPermissionReqStrOk c, authRoleGrantPermissionReqFresh,
    fun c ha => ha, fun l c => authRoleGrantPermissionReqFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleGrantPermissionReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authRoleGrantPermissionReqFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthRoleGrantPermissionReqC) b bs hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleGrantPermissionReqSubs at Hsubs
    icases Hsubs with ⟨%ph, #HN, #HH, #Hh⟩
    ihave #Hsf := authRoleGrantPermissionReqFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HN $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthRoleGrantPermissionReqC) b bs hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authRoleGrantPermissionReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hnm, hph, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, NMv, PH, us, S⟩
    simp only at hnm hph hsc
    subst NMv PH S
    iStructNamed Hl
    wp_apply (wp_AppendFail l (DFrac.own 1) du ph us c b bs true Hl0 hbs)
      $$ [$Hat $Name $Perm $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Name, Perm, HU, HUs, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hbuf Hkp]
    · unfold authRoleGrantPermissionReqOwnFresh authRoleGrantPermissionReqOwnP
      iexists ph
      iframe Hsf
      iexists (etcdserverpb.AuthRoleGrantPermissionRequest.mk st c.name ph us
        (cacheStore (authRoleGrantPermissionReqSize c)))
      isplitl [state Name Perm HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
