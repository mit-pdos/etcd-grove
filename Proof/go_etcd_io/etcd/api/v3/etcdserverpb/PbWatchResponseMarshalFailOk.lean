/-
**`etcdserverpb.WatchResponse` meets `PbMarshalFailOk`** (#37, 2026-12-05; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a valid UTF-8 `CancelReason` (`appendOk`, its `marshals`; from
`WatchResponse.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`watchRespFresh`, the one `pbWatchRespC_codecOk` uses; the size clauses and the appends are proved as there
(`PbWatchResponseCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseCodecOk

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
/-- **`etcdserverpb.WatchResponse`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbWatchRespC_marshalFailOk
    (wp_Size : WatchResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : WatchResponse.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : WatchResponse.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbWatchRespC (GF := GF)) pbWatchRespO := by
  unfold PbMarshalFailOk
  simp only [pbWatchRespC_ty, pbWatchRespC_roC, pbWatchRespC_size, pbWatchRespO_ownCFresh]
  try dsimp only [pbWatchRespO]
  refine ⟨fun (c : WatchRespC) => models_lab.pbcodec.utf8Valid c.cancelReason = true, watchRespFresh,
    fun c ha => ha, fun l c => watchRespFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : WatchRespC)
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
      ipureintro; first | rfl | exact fun _ => trivial | trivial
  -- PbModelSize(true), fresh: the size
  · intro l (c : WatchRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then watchRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : WatchRespC) b bs hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold watchRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HW, #HCr, #HCa, #HR, #HN, #HF, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := watchRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl hbs)
      $$ [$Hat $HH $HW $HCr $HCa $HR $HN $HF $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap]
      as %b' %err ⟨-, -, -, -, -, -, -, -, -, -, -, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : WatchRespC) b bs hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    iunfold watchRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hwi, hcr, hca, hcrv, hcn, hfr, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, WI, CR, CA, CRV, CN, FR, SS, us, S⟩
    simp only at hph hwi hcr hca hcrv hcn hfr hss hsc
    subst PH WI CR CA CRV CN FR SS S
    iStructNamed Hl
    wp_apply (wp_AppendFail l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0 hbs)
      $$ [$Hat $Header $WatchId $Created $Canceled $CompactRevision $CancelReason $Fragment $Events $HS $Hh $Hks
        $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, WatchId, Created, Canceled, CompactRevision, CancelReason, Fragment, Events, HS, HU, HUs, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hbuf Hkp]
    · unfold watchRespOwnFresh watchRespOwnP
      iexists ph, ss, ps
      iframe Hsf
      iexists (etcdserverpb.WatchResponse.mk st ph c.watchId c.created c.canceled c.compactRevision c.cancelReason
        c.fragment ss us (cacheStore (watchRespSize c)))
      isplitl [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : WatchRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : WatchRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
