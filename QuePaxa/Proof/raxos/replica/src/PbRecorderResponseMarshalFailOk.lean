/-
**`raxos.replica.src.RecorderResponse` meets `PbMarshalFailOk`** (#37, 2026-12-05; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a content meeting `qpRrMarshals` (its `F`'s and `M`'s `Ids` valid UTF-8) (`appendOk`, its `marshals`; from
`QpxRecorderResponse.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`qpRrFresh`, the one `pbQpRrC_codecOk` uses; the size clauses and the appends are proved as there
(`PbQpxRecorderResponseCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponseCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
/-- **`raxos.replica.src.RecorderResponse`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbQpRrC_marshalFailOk
    (wp_Size : QpxRecorderResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : QpxRecorderResponse.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : QpxRecorderResponse.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbQpRrC (GF := GF)) pbQpRrO := by
  unfold PbMarshalFailOk
  simp only [pbQpRrC_ty, pbQpRrC_roC, pbQpRrC_size, pbQpRrO_ownCFresh]
  try dsimp only [pbQpRrO]
  refine ⟨fun (c : QpRrC) => qpRrMarshals c, qpRrFresh,
    fun c ha => ha, fun l c => qpRrFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpRrC)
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
  · intro l (c : QpRrC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpRrFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpRrC) b bs hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpRrSubs at Hsubs
    icases Hsubs with ⟨%pk, %pp, #HT, #HH, #HP, #HB, #Hh, #Hk⟩
    ihave #Hsf := qpRrFresh_sub l c pk pp $$ HH HP Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard pk pp us c b bs true Hl hbs)
      $$ [$Hat $HT $HH $HP $HB $Hh $Hk $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpRrC) b bs hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrOwnFresh at Hown
    icases Hown with ⟨%pk, %pp, Hown, #Hsf⟩
    iunfold qpRrOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hty, hph, hpk, hnf, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SC, us, TY, PH, PK, NF⟩
    simp only at hty hph hpk hnf hsc
    subst TY PH PK NF SC
    iStructNamed Hl
    wp_apply (wp_AppendFail l (DFrac.own 1) du pk pp us c b bs true Hl0 hbs)
      $$ [$Hat $S $F $M $ClientBatchesNotFound $Hh $Hk $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨S, F, M, ClientBatchesNotFound, HU, HUs, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hbuf Hkp]
    · unfold qpRrOwnFresh qpRrOwnP
      iexists pk, pp
      iframe Hsf
      iexists (raxos.replica.src.RecorderResponse.mk st (cacheStore (qpRrSize c)) us c.s pk pp c.nf)
      isplitl [state S F M ClientBatchesNotFound HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hk
      iexists du; iexact HUs
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : QpRrC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : QpRrC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
