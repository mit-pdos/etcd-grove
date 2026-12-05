/-
**`raxos.replica.src.ProposerMessage` meets `PbMarshalFailOk`** (#37, 2026-12-05; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a content meeting `qpPmMarshals` (its `P`'s and every slot's strings valid UTF-8) (`appendOk`, its `marshals`; from
`QpxProposerMessage.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`qpPmFresh`, the one `pbQpPmC_codecOk` uses; the size clauses and the appends are proved as there
(`PbQpxProposerMessageCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessageCodecOk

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
/-- **`raxos.replica.src.ProposerMessage`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbQpPmC_marshalFailOk
    (wp_Size : QpxProposerMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : QpxProposerMessage.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : QpxProposerMessage.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbQpPmC (GF := GF)) pbQpPmO := by
  unfold PbMarshalFailOk
  simp only [pbQpPmC_ty, pbQpPmC_roC, pbQpPmC_size, pbQpPmO_ownCFresh]
  try dsimp only [pbQpPmO]
  refine ⟨fun (c : QpPmC) => qpPmMarshals c, qpPmFresh,
    fun c ha => ha, fun l c => qpPmFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpPmC)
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
  · intro l (c : QpPmC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpPmFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpPmC) b bs hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpPmSubs at Hsubs
    icases Hsubs with ⟨%pk, %ss, %ps, #HT, #HI, #HH, #HS0, #HP, #HS, #Hh, #Hk⟩
    ihave #Hsf := qpPmFresh_sub l c pk ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard DFrac.discard pk ss ps us c b bs true Hl hbs)
      $$ [$Hat $HT $HI $HH $HS0 $HP $HS $Hh $Hk $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, -, -, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpPmC) b bs hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmOwnFresh at Hown
    icases Hown with ⟨%pk, %ss, %ps, Hown, #Hsf⟩
    iunfold qpPmOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, hpk, hX3, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SC, us, X1, X2, PK, X3, SS⟩
    simp only at hX1 hX2 hpk hX3 hss hsc
    subst X1 X2 PK X3 SS SC
    iStructNamed Hl
    wp_apply (wp_AppendFail l (DFrac.own 1) ds du pk ss ps us c b bs true Hl0 hbs)
      $$ [$Hat $Sender $Index $P $S $DecidedSlots $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Sender, Index, P, S, DecidedSlots, HS, HU, HUs, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hbuf Hkp]
    · unfold qpPmOwnFresh qpPmOwnP
      iexists pk, ss, ps
      iframe Hsf
      iexists (raxos.replica.src.ProposerMessage.mk st (cacheStore (qpPmSize c)) us c.sender c.index pk c.s ss)
      isplitl [state Sender Index P S DecidedSlots HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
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
  · intro l (c : QpPmC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : QpPmC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
