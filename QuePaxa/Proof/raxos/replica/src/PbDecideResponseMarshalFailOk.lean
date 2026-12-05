/-
**`raxos.replica.src.DecideResponse` meets `PbMarshalFailOk`** (#37, 2026-12-05; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a content whose every batch's `Id` and messages are valid UTF-8 (`appendOk`, its `marshals`; from
`QpxDecideResponse.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`qpDecRespFresh`, the one `pbQpDecRespC_codecOk` uses; the size clauses and the appends are proved as there
(`PbQpxDecideResponseCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponseCodecOk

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
/-- **`raxos.replica.src.DecideResponse`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbQpDecRespC_marshalFailOk
    (wp_Size : QpxDecideResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : QpxDecideResponse.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideResponse.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbQpDecRespC (GF := GF)) pbQpDecRespO := by
  unfold PbMarshalFailOk
  simp only [pbQpDecRespC_ty, pbQpDecRespC_roC, pbQpDecRespC_size, pbQpDecRespO_ownCFresh]
  try dsimp only [pbQpDecRespO]
  refine ⟨fun (c : QpDecRespC) => ∀ k ∈ c.batches, models_lab.pbcodec.utf8Valid k.id = true ∧ ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true, qpDecRespFresh,
    fun c ha => ha, fun l c => qpDecRespFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDecRespC)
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
  · intro l (c : QpDecRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpDecRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpDecRespC) b bs hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpDecRespSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
    ihave #Hsf := qpDecRespFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl hbs)
      $$ [$Hat $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpDecRespC) b bs hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    iunfold qpDecRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, S, us, SS⟩
    simp only at hss hsc
    subst SS S
    iStructNamed Hl
    wp_apply (wp_AppendFail l (DFrac.own 1) ds du ss ps us c b bs true Hl0 hbs)
      $$ [$Hat $ClientBatches $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨ClientBatches, HS, HU, HUs, Hbuf, Hkp, %Herr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hbuf Hkp]
    · unfold qpDecRespOwnFresh qpDecRespOwnP
      iexists ss, ps
      iframe Hsf
      iexists (raxos.replica.src.DecideResponse.mk st (cacheStore (qpDecRespSize c)) us ss)
      isplitl [state ClientBatches HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : QpDecRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : QpDecRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
