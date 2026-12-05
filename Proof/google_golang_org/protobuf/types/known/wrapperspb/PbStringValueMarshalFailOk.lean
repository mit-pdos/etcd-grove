/-
**`wrapperspb.StringValue` meets `PbMarshalFailOk`** (#37, 2026-12-04; `PbMarshalFailOk.lean`, the amended
text): its generated `PbModelAppend` returns `nil` only for a valid UTF-8 `Value` (`appendOk`, from
`StringValue.PbModelAppend.specFail`), frozen or owned; its `PbModelIsInit` is the constant `true`. The
witness is `strValFresh`, the one `pbStrValC_codecOk` uses, and the two size clauses are proved as there.
`appendOk` is its `marshals` (`utf8Valid c.value`). The type of #81's attack F (`pbStrValBad`: a stricter
`marshals` cannot meet this, since Go appends a valid `Value` with `nil`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelSize
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelAppend
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelIsInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb WrappersPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`wrapperspb.StringValue`'s generated marshal refuses a content that does not marshal** (see the
file header): `appendOk c` = `Value` valid UTF-8, the witness `strValFresh`. -/
theorem pbStrValC_marshalFailOk
    (wp_Size : StringValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendFail : StringValue.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : StringValue.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbStrValC (GF := GF)) pbStrValO := by
  unfold PbMarshalFailOk
  simp only [pbStrValC_ty, pbStrValC_roC, pbStrValC_size]
  refine ⟨fun (c : StrValC) => models_lab.pbcodec.utf8Valid c.value = true, strValFresh,
    fun c ha => (pbStrValC_marshals c).2 ha, fun l c => strValFresh_persistent l c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : StrValC)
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
  · intro l (c : StrValC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true), frozen and fresh: the fields of the frozen message, at `□`
  · intro l (c : StrValC) b bs _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold strValRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold strValCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hbuf, Hkp, %Herr⟩
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelAppend(b, true), owned and fresh: its struct split into its fields, then put back
  · intro l (c : StrValC) b bs _
    dsimp only [pbStrValO]
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold strValOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold strValOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, S, us, X1⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : strValFields (GF := GF) l (DFrac.own 1) c $$ [Value]
    · unfold strValFields; iframe
    wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, Hbuf, Hkp, %Herr⟩
    iapply HΦ
    iunfold strValFields at Hf
    icases Hf with Value
    isplitr [Hbuf Hkp]
    · unfold strValOwnAt strValOwnV
      iexists (wrapperspb.StringValue.mk st c.value us (cacheStore (strValSize c)))
      isplitl [state Value HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; rfl
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : StrValC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned and fresh
  · intro l (c : StrValC)
    dsimp only [pbStrValO]
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
