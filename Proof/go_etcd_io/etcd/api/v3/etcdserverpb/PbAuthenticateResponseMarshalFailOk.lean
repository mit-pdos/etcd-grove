/-
**`etcdserverpb.AuthenticateResponse` meets `PbMarshalFailOk`** (#37, 2026-12-04; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a valid UTF-8 `token` (`appendOk`, its `marshals`; from
`AuthenticateResponse.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`authenticateRespFresh`, the one `pbAuthenticateRespC_codecOk` uses; the size clauses and the appends are proved as there
(`PbAuthenticateResponseCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponseCodecOk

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
/-- **`etcdserverpb.AuthenticateResponse`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbAuthenticateRespC_marshalFailOk
    (wp_Size : AuthenticateResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : AuthenticateResponse.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : AuthenticateResponse.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbAuthenticateRespC (GF := GF)) pbAuthenticateRespO := by
  unfold PbMarshalFailOk
  simp only [pbAuthenticateRespC_ty, pbAuthenticateRespC_roC, pbAuthenticateRespC_size, pbAuthenticateRespO_ownCFresh]
  try dsimp only [pbAuthenticateRespO]
  refine ⟨fun (c : AuthenticateRespC) => models_lab.pbcodec.utf8Valid c.token = true, authenticateRespFresh,
    fun c ha => ha, fun l c => authenticateRespFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthenticateRespC)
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
  · intro l (c : AuthenticateRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authenticateRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthenticateRespC) b bs hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authenticateRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HE, #Hh⟩
    ihave #Hsf := authenticateRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $HE $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthenticateRespC) b bs hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authenticateRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, ERv, us, S⟩
    simp only at hph her hsc
    subst PH ERv S
    iStructNamed Hl
    wp_apply (wp_AppendFail l (DFrac.own 1) du ph us c b bs true Hl0 hbs)
      $$ [$Hat $Header $Token $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Token, HU, HUs, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hbuf Hkp]
    · unfold authenticateRespOwnFresh authenticateRespOwnP
      iexists ph
      iframe Hsf
      iexists (etcdserverpb.AuthenticateResponse.mk st ph c.token us (cacheStore (authenticateRespSize c)))
      isplitl [state Header Token HU sizeCache]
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
  · intro l (c : AuthenticateRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : AuthenticateRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
