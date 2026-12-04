/-
**`wrapperspb.StringValue` meets `PbMarshalFailOk`** (#37, 2026-12-04; `PbMarshalFailOk.lean`): its
generated `PbModelAppend` returns `nil` only for a valid UTF-8 `Value` (`appendOk`, from
`StringValue.PbModelAppend.specFail`), at any `cached` (the type has no message field: the method never
reads a size cache), frozen or owned; its `PbModelIsInit` is the constant `true` (`initOk := True`). The
two together are its `marshals` (`utf8Valid c.value`). The type of #81's attack F (`pbStrValBad`: a
stricter `marshals` cannot meet this, since Go appends a valid `Value` with `nil`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue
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

set_option maxHeartbeats 2000000 in
/-- **`wrapperspb.StringValue`'s generated marshal refuses a content that does not marshal** (see the
file header): `appendOk c` = `Value` valid UTF-8, `initOk` = `True`. -/
theorem pbStrValC_marshalFailOk
    (wp_AppendFail : StringValue.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_IsInit : StringValue.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    PbMarshalFailOk (pbStrValC (GF := GF)) pbStrValO := by
  unfold PbMarshalFailOk
  refine ⟨fun (c : StrValC) => models_lab.pbcodec.utf8Valid c.value = true, fun _ => True,
    fun c ha _ => (pbStrValC_marshals c).2 ha, ?_, ?_, ?_, ?_⟩
  -- PbModelAppend(b, cached), frozen: the fields of the frozen message, at `□`
  · intro l (c : StrValC) b bs cached _
    simp only [pbStrValC_ty, pbStrValC_roC]
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold strValRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold strValCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_AppendFail l DFrac.discard DFrac.discard us c b bs cached Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, %Herr⟩
    iapply HΦ
    ipureintro; exact Herr
  -- PbModelAppend(b, cached), owned: its struct split into its fields, then put back
  · intro l (c : StrValC) b bs cached _
    simp only [pbStrValC_ty]
    dsimp only [pbStrValO]
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold strValOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold strValOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold strValOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, S, us, X1⟩
    simp only at hX1 Hsc
    subst hX1
    iStructNamed Hl
    ihave Hf : strValFields (GF := GF) l (DFrac.own 1) c $$ [Value]
    · unfold strValFields; iframe
    wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs cached Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, %Herr⟩
    iapply HΦ
    iunfold strValFields at Hf
    icases Hf with Value
    isplitl
    · unfold strValOwnC strValOwnAt strValOwnV
      iexists sc, (wrapperspb.StringValue.mk st c.value us X1)
      isplitl [state Value HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; exact Hsc
    ipureintro; exact Herr
  -- PbModelIsInit(), frozen: the constant `true`
  · intro l (c : StrValC)
    simp only [pbStrValC_ty, pbStrValC_roC]
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; trivial
  -- PbModelIsInit(), owned
  · intro l (c : StrValC)
    simp only [pbStrValC_ty]
    dsimp only [pbStrValO]
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; trivial

end proof

end EtcdGrove
end Perennial
