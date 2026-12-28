/-
The linked results of `models.lab/pbtext`, the text encoder that the protobuf model's generated `PbModelText`
methods call (`models/README.md`, "The text format"), over `models.lab/pbcodec`'s decoders and Perennial's
`strconv` and `unicode/utf8`: a linking module of the main tree imports them from here.
-/
module

public import Net.Proof.models_lab.pbtext.AppendCompactString
public import Net.Proof.models_lab.pbtext.Choose
public import Net.Proof.models_lab.pbtext.Encoder__String
public import Net.Proof.models_lab.pbtext.Encoder__prepareNext
public import Net.Proof.models_lab.pbtext.NewEncoder
public import Net.Proof.models_lab.pbtext.groupBody
public import Net.Proof.models_lab.pbtext.hexDigit
public import Net.Proof.models_lab.pbtext.length
public import Net.Proof.models_lab.pbtext.sliceFrom
public import Net.Proof.models_lab.pbtext.Encoder__EndMessage
public import Net.Proof.models_lab.pbtext.Encoder__StartMessage
public import Net.Proof.models_lab.pbtext.Encoder__WriteInt
public import Net.Proof.models_lab.pbtext.Encoder__WriteLiteral
public import Net.Proof.models_lab.pbtext.Encoder__WriteName
public import Net.Proof.models_lab.pbtext.Encoder__WriteUint
public import Net.Proof.models_lab.pbtext.appendString
public import Net.Proof.models_lab.pbtext.Encoder__WriteBool
public import Net.Proof.models_lab.pbtext.Encoder__WriteString
public import Net.Proof.models_lab.pbtext.Encoder__WriteUnknown
public import Net.Proof.models_lab.pbcodec.ConsumeTag
public import Net.Proof.models_lab.pbcodec.ConsumeVarint
public import Net.Proof.models_lab.pbcodec.ConsumeFixed32
public import Net.Proof.models_lab.pbcodec.ConsumeFixed64
public import Net.Proof.models_lab.pbcodec.ConsumeBytes
public import Net.Proof.models_lab.pbcodec.skipScalar
public import Net.Proof.models_lab.pbcodec.SkipField
public import Net.Proof.models_lab.pbcodec.SizeVarint
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.unicode.utf8

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem pbtext.Choose.wp [pbtext.Assumptions] :
    pbtext.Choose.spec (GF := GF) (hG := hG) :=
  pbtext.Choose.wp_proof

theorem pbtext.Encoder.String.wp [pbtext.Assumptions] :
    pbtext.Encoder.String.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.String.wp_proof

theorem pbtext.Encoder.prepareNext.wp [pbtext.Assumptions] :
    pbtext.Encoder.prepareNext.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.prepareNext.wp_proof
    pbtext.Choose.wp

theorem pbtext.NewEncoder.wp [pbtext.Assumptions] :
    pbtext.NewEncoder.spec (GF := GF) (hG := hG) :=
  pbtext.NewEncoder.wp_proof

theorem pbtext.groupBody.wp [pbtext.Assumptions] :
    pbtext.groupBody.spec (GF := GF) (hG := hG) :=
  pbtext.groupBody.wp_proof
    pbcodec.SizeVarint.wp_proof

theorem pbtext.hexDigit.wp [pbtext.Assumptions] :
    pbtext.hexDigit.spec (GF := GF) (hG := hG) :=
  pbtext.hexDigit.wp_proof

theorem pbtext.length.wp [pbtext.Assumptions] :
    pbtext.length.spec (GF := GF) (hG := hG) :=
  pbtext.length.wp_proof

theorem pbtext.sliceFrom.wp [pbtext.Assumptions] :
    pbtext.sliceFrom.spec (GF := GF) (hG := hG) :=
  pbtext.sliceFrom.wp_proof

theorem pbtext.Encoder.EndMessage.wp [pbtext.Assumptions] :
    pbtext.Encoder.EndMessage.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.EndMessage.wp_proof
    pbtext.Encoder.prepareNext.wp

theorem pbtext.Encoder.StartMessage.wp [pbtext.Assumptions] :
    pbtext.Encoder.StartMessage.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.StartMessage.wp_proof
    pbtext.Encoder.prepareNext.wp

theorem pbtext.Encoder.WriteInt.wp [pbtext.Assumptions] :
    pbtext.Encoder.WriteInt.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.WriteInt.wp_proof
    pbtext.Encoder.prepareNext.wp
    _root_.Perennial.strconv.wp_AppendInt

theorem pbtext.Encoder.WriteLiteral.wp [pbtext.Assumptions] :
    pbtext.Encoder.WriteLiteral.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.WriteLiteral.wp_proof
    pbtext.Encoder.prepareNext.wp

theorem pbtext.Encoder.WriteName.wp [pbtext.Assumptions] :
    pbtext.Encoder.WriteName.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.WriteName.wp_proof
    pbtext.Encoder.prepareNext.wp

theorem pbtext.Encoder.WriteUint.wp [pbtext.Assumptions] :
    pbtext.Encoder.WriteUint.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.WriteUint.wp_proof
    pbtext.Encoder.prepareNext.wp
    _root_.Perennial.strconv.wp_AppendUint

theorem pbtext.appendString.wp [pbtext.Assumptions] :
    pbtext.appendString.spec (GF := GF) (hG := hG) :=
  pbtext.appendString.wp_proof
    pbtext.hexDigit.wp
    _root_.Perennial.unicode.utf8.wp_DecodeRuneInString

theorem pbtext.Encoder.WriteBool.wp [pbtext.Assumptions] :
    pbtext.Encoder.WriteBool.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.WriteBool.wp_proof
    pbtext.Encoder.WriteLiteral.wp

theorem pbtext.Encoder.WriteString.wp [pbtext.Assumptions] :
    pbtext.Encoder.WriteString.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.WriteString.wp_proof
    pbtext.Encoder.prepareNext.wp
    pbtext.appendString.wp

theorem pbtext.Encoder.WriteUnknown.wp [pbtext.Assumptions] :
    pbtext.Encoder.WriteUnknown.spec (GF := GF) (hG := hG) :=
  pbtext.Encoder.WriteUnknown.wp_proof
    (pbcodec.ConsumeTag.wp_proof pbcodec.ConsumeVarint.wp_proof)
    pbcodec.ConsumeVarint.wp_proof
    pbcodec.ConsumeFixed32.wp_proof
    pbcodec.ConsumeFixed64.wp_proof
    (pbcodec.ConsumeBytes.wp_proof pbcodec.ConsumeVarint.wp_proof)
    (pbcodec.SkipField.wp_proof (pbcodec.ConsumeTag.wp_proof pbcodec.ConsumeVarint.wp_proof)
      (pbcodec.skipScalar.wp_proof pbcodec.ConsumeVarint.wp_proof pbcodec.ConsumeFixed32.wp_proof pbcodec.ConsumeFixed64.wp_proof
        (pbcodec.ConsumeBytes.wp_proof pbcodec.ConsumeVarint.wp_proof)))
    _root_.Perennial.strconv.wp_FormatInt
    _root_.Perennial.strconv.wp_FormatUint
    pbtext.sliceFrom.wp
    pbtext.length.wp
    pbtext.groupBody.wp
    pbtext.Encoder.WriteName.wp
    pbtext.Encoder.WriteUint.wp
    pbtext.Encoder.WriteLiteral.wp
    pbtext.Encoder.WriteString.wp
    pbtext.Encoder.StartMessage.wp
    pbtext.Encoder.EndMessage.wp

theorem pbtext.AppendCompactString.wp [pbtext.Assumptions] :
    pbtext.AppendCompactString.spec (GF := GF) (hG := hG) :=
  pbtext.AppendCompactString.wp_proof

end results

end models_lab

end Perennial
