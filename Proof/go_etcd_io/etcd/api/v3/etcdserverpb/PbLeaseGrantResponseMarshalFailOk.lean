/-
**`etcdserverpb.LeaseGrantResponse` meets `PbMarshalFailOk`** (#37, 2026-12-04; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a valid UTF-8 `error` (`appendOk`, its `marshals`; from
`LeaseGrantResponse.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`leaseGrantRespFresh`, the one `pbLeaseGrantRespC_codecOk` uses; the size clauses and the appends are proved as there
(`PbLeaseGrantResponseCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponseCodecOk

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
/-- **`etcdserverpb.LeaseGrantResponse`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbLeaseGrantRespC_marshalFailOk
    (wp_Size : LeaseGrantResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : LeaseGrantResponse.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : LeaseGrantResponse.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbLeaseGrantRespC (GF := GF)) pbLeaseGrantRespO := by
  unfold PbMarshalFailOk
  simp only [pbLeaseGrantRespC_ty, pbLeaseGrantRespC_roC, pbLeaseGrantRespC_size, pbLeaseGrantRespO_ownCFresh]
  try dsimp only [pbLeaseGrantRespO]
  refine ⟨fun (c : LeaseGrantRespC) => models_lab.pbcodec.utf8Valid c.error = true, leaseGrantRespFresh,
    fun c ha => ha, fun l c => leaseGrantRespFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : LeaseGrantRespC)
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
  · intro l (c : LeaseGrantRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then leaseGrantRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : LeaseGrantRespC) b bs hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseGrantRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseGrantRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HI, #HT, #HE, #Hh⟩
    ihave #Hsf := leaseGrantRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $HI $HT $HE $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : LeaseGrantRespC) b bs hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseGrantRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold leaseGrantRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hid, httl, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, IDv, TTLv, ERv, us, S⟩
    simp only at hph hid httl her hsc
    subst PH IDv TTLv ERv S
    iStructNamed Hl
    wp_apply (wp_AppendFail l (DFrac.own 1) du ph us c b bs true Hl0 hbs)
      $$ [$Hat $Header $ID $TTL $Error $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, ID, TTL, Error, HU, HUs, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hbuf Hkp]
    · unfold leaseGrantRespOwnFresh leaseGrantRespOwnP
      iexists ph
      iframe Hsf
      iexists (etcdserverpb.LeaseGrantResponse.mk st ph c.id c.ttl c.error us (cacheStore (leaseGrantRespSize c)))
      isplitl [state Header ID TTL Error HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : LeaseGrantRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : LeaseGrantRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
