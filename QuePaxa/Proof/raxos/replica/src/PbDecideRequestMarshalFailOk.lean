/-
**`raxos.replica.src.DecideRequest` meets `PbMarshalFailOk`** (#37, 2026-12-05; `PbMarshalFailOk.lean`): its generated
`PbModelAppend` returns `nil` only for a content whose `Ids` are valid UTF-8 (`appendOk`, its `marshals`; from
`QpxDecideRequest.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The witness is
`qpDecReqFresh`, the one `pbQpDecReqC_codecOk` uses; the size clauses and the appends are proved as there
(`PbQpxDecideRequestCodecOk.lean`), the appends over `specFail`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestCodecOk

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
/-- **`raxos.replica.src.DecideRequest`'s generated marshal refuses a content that does not marshal** (see the file
header). -/
theorem pbQpDecReqC_marshalFailOk
    (wp_Size : QpxDecideRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : QpxDecideRequest.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideRequest.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbQpDecReqC (GF := GF)) pbQpDecReqO := by
  unfold PbMarshalFailOk
  simp only [pbQpDecReqC_ty, pbQpDecReqC_roC, pbQpDecReqC_size, pbQpDecReqO_ownCFresh]
  try dsimp only [pbQpDecReqO]
  refine ⟨fun (c : QpDecReqC) => ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true, qpDecReqFresh,
    fun c ha => ha, fun l c => qpDecReqFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDecReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn (Or.inl rfl)
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpDecReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : QpDecReqC) b bs _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold qpDecReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpDecReqCells at Hc
    icases Hc with ⟨%s1, #Hf, #HS1⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard DFrac.discard s1 us c b bs true Hl)
      $$ [$Hf $HS1 $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hbuf, Hkp, %Herr⟩
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpDecReqC) b bs _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpDecReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpDecReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HS1⟩, ⟨%du, HUs⟩, %Huf⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, S, us, IDS⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : qpDecReqFields (GF := GF) l (DFrac.own 1) IDS c $$ [Ids]
    · unfold qpDecReqFields; iframe
    wp_apply (wp_AppendFail l (DFrac.own 1) d1 du IDS us c b bs true Hl0)
      $$ [$Hf $HS1 $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HS1, HU, HUs, Hbuf, Hkp, %Herr⟩
    iapply HΦ
    isplitr [Hbuf Hkp]
    · iunfold qpDecReqFields at Hf
      icases Hf with Ids
      unfold qpDecReqOwnAt qpDecReqOwnV
      iexists (raxos.replica.src.DecideRequest.mk st (cacheStore (qpDecReqSize c)) us IDS)
      isplitl [state Ids HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HS1]
        · iexists d1; iexact HS1
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact Huf
      ipureintro; rfl
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : QpDecReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : QpDecReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
