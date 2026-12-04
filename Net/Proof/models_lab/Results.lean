/-
The results of `models.lab`'s codec helpers (`models/`, project models; phase 5 item 1 of
notes/dsverify-net-port-plan.md), restated, with `#print axioms` of each (none beyond Lean's):

* `jsoncodec`: `IsSpace`, `AppendRaw`, `AppendBool`, `AppendString` (with `appendEscapedASCII`,
  `htmlByte`, `seqLen`, `seqLenOf`), `AppendUint`, `(*Error).Error`, and its package
  initialization; `Error_errAny` (a kept `*jsoncodec.Error` is some error); dsverify-lab's scanner
  `SkipSpace`, `Scan` (`JsonScan.scanF`) and `scanOk_scanF`, `Valid`, the decoding helpers `ValueEnd`,
  `At`, `Next`, `Empty`, `Str`, `Member`, `Digits`, `Uint`, `QuotedUint`, `String`, `Bool` (ours) (at valid input),
  `AppendQuotedUint`, `Nesting` and `AppendCompact` (linked in `jsoncodec/Linked.lean`);
* `pbcodec`: `(*Error).Error`, its package initialization, and `Error_errAny`; (#37 stage S3) the
  encoder's `SizeVarint`, `AppendVarint`, `AppendTag`, `AppendBytes`, against `Wire.lean`'s varints
  and records (what the protobuf model's generated methods call); (stage S3c) the decoder's
  `ConsumeVarint`, `ConsumeTag`, `ConsumeFieldTag`, `ConsumeBytes`, `ConsumeFixed32`,
  `ConsumeFixed64`, `skipScalar`, `SkipField` (groups) and `CopyBytes`, against `Wire.lean`'s reader
  (`readVarint`, `readTag`, `readLen`, `readFixed`, `skip`); (#37 S4.1) `CopyBytesOrNil` (a proto3
  `bytes` field's copy) and `EncodeBool`; (#37 S5, QuePaxa's `ClientBatch`) the proto3 strings'
  `AppendString` and their UTF-8 check `ValidString`, `ValidUTF8`, `cont` (`utf8Valid`, `Utf8Defs.lean`).

The codec obligations (`pbcodec.PbCodec`, `marshalOk`, `unmarshalOk`; `jsoncodec.JsonCodec`,
`jsonValid`, `marshalOk`, `unmarshalOk`, `scanOk`) are definitions, in `pbcodec/Codec.lean` and
`jsoncodec/Codec.lean`: each program proves them of its generated codec.
-/
module

public import Net.Proof.models_lab.pbcodec.Codec
public import Proof.models_lab.pbcodec.Init
public import Net.Proof.models_lab.jsoncodec.Codec
public import Proof.models_lab.jsoncodec.Init
public import Net.Proof.models_lab.jsoncodec.Linked
public import Net.Proof.models_lab.jsoncodec.IsSpace
public import Net.Proof.models_lab.jsoncodec.Error__Error
public import Net.Proof.models_lab.pbcodec.Error__Error
public import Net.Proof.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.AppendTag
public import Net.Proof.models_lab.pbcodec.AppendBytes
public import Net.Proof.models_lab.pbcodec.ConsumeVarint
public import Net.Proof.models_lab.pbcodec.ConsumeTag
public import Net.Proof.models_lab.pbcodec.ConsumeFieldTag
public import Net.Proof.models_lab.pbcodec.ConsumeBytes
public import Net.Proof.models_lab.pbcodec.ConsumeFixed32
public import Net.Proof.models_lab.pbcodec.ConsumeFixed64
public import Net.Proof.models_lab.pbcodec.skipScalar
public import Net.Proof.models_lab.pbcodec.SkipField
public import Net.Proof.models_lab.pbcodec.CopyBytes
public import Net.Proof.models_lab.pbcodec.CopyBytesOrNil
public import Net.Proof.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.cont
public import Net.Proof.models_lab.pbcodec.ValidUTF8
public import Net.Proof.models_lab.pbcodec.ValidString
public import Net.Proof.models_lab.pbcodec.AppendString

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

theorem jsoncodec.IsSpace.wp [jsoncodec.Assumptions] :
    jsoncodec.IsSpace.spec (GF := GF) (hG := hG) :=
  jsoncodec.IsSpace.wp_proof

theorem jsoncodec.Error.Error.wp [jsoncodec.Assumptions] :
    jsoncodec.Error.Error.spec (GF := GF) (hG := hG) :=
  jsoncodec.Error.Error.wp_proof

theorem pbcodec.Error.Error.wp [pbcodec.Assumptions] :
    pbcodec.Error.Error.spec (GF := GF) (hG := hG) :=
  pbcodec.Error.Error.wp_proof

theorem pbcodec.SizeVarint.wp [pbcodec.Assumptions] :
    pbcodec.SizeVarint.spec (GF := GF) (hG := hG) :=
  pbcodec.SizeVarint.wp_proof

theorem pbcodec.AppendVarint.wp [pbcodec.Assumptions] :
    pbcodec.AppendVarint.spec (GF := GF) (hG := hG) :=
  pbcodec.AppendVarint.wp_proof

theorem pbcodec.AppendTag.wp [pbcodec.Assumptions] :
    pbcodec.AppendTag.spec (GF := GF) (hG := hG) :=
  pbcodec.AppendTag.wp_proof pbcodec.AppendVarint.wp_proof

theorem pbcodec.AppendBytes.wp [pbcodec.Assumptions] :
    pbcodec.AppendBytes.spec (GF := GF) (hG := hG) :=
  pbcodec.AppendBytes.wp_proof pbcodec.AppendVarint.wp_proof

theorem pbcodec.ConsumeVarint.wp [pbcodec.Assumptions] :
    pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG) :=
  pbcodec.ConsumeVarint.wp_proof

theorem pbcodec.ConsumeTag.wp [pbcodec.Assumptions] :
    pbcodec.ConsumeTag.spec (GF := GF) (hG := hG) :=
  pbcodec.ConsumeTag.wp_proof pbcodec.ConsumeVarint.wp

theorem pbcodec.ConsumeFieldTag.wp [pbcodec.Assumptions] :
    pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG) :=
  pbcodec.ConsumeFieldTag.wp_proof pbcodec.ConsumeVarint.wp

theorem pbcodec.ConsumeBytes.wp [pbcodec.Assumptions] :
    pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG) :=
  pbcodec.ConsumeBytes.wp_proof pbcodec.ConsumeVarint.wp

theorem pbcodec.ConsumeFixed32.wp [pbcodec.Assumptions] :
    pbcodec.ConsumeFixed32.spec (GF := GF) (hG := hG) :=
  pbcodec.ConsumeFixed32.wp_proof

theorem pbcodec.ConsumeFixed64.wp [pbcodec.Assumptions] :
    pbcodec.ConsumeFixed64.spec (GF := GF) (hG := hG) :=
  pbcodec.ConsumeFixed64.wp_proof

theorem pbcodec.skipScalar.wp [pbcodec.Assumptions] :
    pbcodec.skipScalar.spec (GF := GF) (hG := hG) :=
  pbcodec.skipScalar.wp_proof pbcodec.ConsumeVarint.wp pbcodec.ConsumeFixed32.wp
    pbcodec.ConsumeFixed64.wp pbcodec.ConsumeBytes.wp

theorem pbcodec.SkipField.wp [pbcodec.Assumptions] :
    pbcodec.SkipField.spec (GF := GF) (hG := hG) :=
  pbcodec.SkipField.wp_proof pbcodec.ConsumeTag.wp pbcodec.skipScalar.wp

theorem pbcodec.CopyBytes.wp [pbcodec.Assumptions] :
    pbcodec.CopyBytes.spec (GF := GF) (hG := hG) :=
  pbcodec.CopyBytes.wp_proof

theorem pbcodec.CopyBytesOrNil.wp [pbcodec.Assumptions] :
    pbcodec.CopyBytesOrNil.spec (GF := GF) (hG := hG) :=
  pbcodec.CopyBytesOrNil.wp_proof pbcodec.CopyBytes.wp

theorem pbcodec.EncodeBool.wp [pbcodec.Assumptions] :
    pbcodec.EncodeBool.spec (GF := GF) (hG := hG) :=
  pbcodec.EncodeBool.wp_proof

theorem pbcodec.cont.wp [pbcodec.Assumptions] :
    pbcodec.cont.spec (GF := GF) (hG := hG) :=
  pbcodec.cont.wp_proof

theorem pbcodec.ValidUTF8.wp [pbcodec.Assumptions] :
    pbcodec.ValidUTF8.spec (GF := GF) (hG := hG) :=
  pbcodec.ValidUTF8.wp_proof pbcodec.cont.wp_proof

theorem pbcodec.ValidString.wp [pbcodec.Assumptions] :
    pbcodec.ValidString.spec (GF := GF) (hG := hG) :=
  pbcodec.ValidString.wp_proof pbcodec.ValidUTF8.wp

theorem pbcodec.AppendString.wp [pbcodec.Assumptions] :
    pbcodec.AppendString.spec (GF := GF) (hG := hG) :=
  pbcodec.AppendString.wp_proof pbcodec.AppendVarint.wp_proof

/-- A kept `*jsoncodec.Error` is some error (`jsoncodec.Error_errAny`, linked). -/
theorem jsoncodec.Error_errAny' [jsoncodec.Assumptions] (e : Loc) (v : jsoncodec.Error) :
    (e ↦□ v : IProp GF) ⊢
      errAny (interface.mkOk (go.GoType.PointerType jsoncodec.Error.ty) #e) :=
  jsoncodec.Error_errAny jsoncodec.Error.Error.wp_proof e v

/-- A kept `*pbcodec.Error` is some error (`pbcodec.Error_errAny`, linked). -/
theorem pbcodec.Error_errAny' [pbcodec.Assumptions] (e : Loc) (v : pbcodec.Error) :
    (e ↦□ v : IProp GF) ⊢
      errAny (interface.mkOk (go.GoType.PointerType pbcodec.Error.ty) #e) :=
  pbcodec.Error_errAny pbcodec.Error.Error.wp_proof e v

end results

end models_lab
end Perennial

#print axioms Perennial.models_lab.jsoncodec.IsSpace.wp
#print axioms Perennial.models_lab.jsoncodec.AppendRaw.wp
#print axioms Perennial.models_lab.jsoncodec.htmlByte.wp
#print axioms Perennial.models_lab.jsoncodec.appendEscapedASCII.wp
#print axioms Perennial.models_lab.jsoncodec.seqLenOf.wp
#print axioms Perennial.models_lab.jsoncodec.seqLen.wp
#print axioms Perennial.models_lab.jsoncodec.AppendString.wp
#print axioms Perennial.models_lab.jsoncodec.AppendUint.wp
#print axioms Perennial.models_lab.jsoncodec.AppendBool.wp
#print axioms Perennial.models_lab.jsoncodec.SkipSpace.wp
#print axioms Perennial.models_lab.jsoncodec.Scan.wp
#print axioms Perennial.models_lab.jsoncodec.scanOk_scanF
#print axioms Perennial.models_lab.jsoncodec.Valid.wp
#print axioms Perennial.models_lab.jsoncodec.AppendQuotedUint.wp
#print axioms Perennial.models_lab.jsoncodec.ValueEnd.wp
#print axioms Perennial.models_lab.jsoncodec.At.wp
#print axioms Perennial.models_lab.jsoncodec.Next.wp
#print axioms Perennial.models_lab.jsoncodec.Empty.wp
#print axioms Perennial.models_lab.jsoncodec.unquote.wp
#print axioms Perennial.models_lab.jsoncodec.Str.wp
#print axioms Perennial.models_lab.jsoncodec.Member.wp
#print axioms Perennial.models_lab.jsoncodec.Digits.wp
#print axioms Perennial.models_lab.jsoncodec.Uint.wp
#print axioms Perennial.models_lab.jsoncodec.QuotedUint.wp
#print axioms Perennial.models_lab.jsoncodec.String.wp
#print axioms Perennial.models_lab.jsoncodec.Bool.wp
#print axioms Perennial.models_lab.jsoncodec.Error.Error.wp
#print axioms Perennial.models_lab.jsoncodec.Error_errAny'
#print axioms Perennial.models_lab.jsoncodec.wp_initialize'
#print axioms Perennial.models_lab.pbcodec.Error.Error.wp
#print axioms Perennial.models_lab.pbcodec.Error_errAny'
#print axioms Perennial.models_lab.pbcodec.wp_initialize'
#print axioms Perennial.models_lab.jsoncodec.SkipSpace.wp
#print axioms Perennial.models_lab.jsoncodec.Scan.wp
#print axioms Perennial.models_lab.jsoncodec.ValueEnd.wp
#print axioms Perennial.models_lab.jsoncodec.At.wp
#print axioms Perennial.models_lab.jsoncodec.Next.wp
#print axioms Perennial.models_lab.jsoncodec.Empty.wp
#print axioms Perennial.models_lab.jsoncodec.unquote.wp
#print axioms Perennial.models_lab.jsoncodec.Str.wp
#print axioms Perennial.models_lab.jsoncodec.Member.wp
#print axioms Perennial.models_lab.jsoncodec.Digits.wp
#print axioms Perennial.models_lab.jsoncodec.Uint.wp
#print axioms Perennial.models_lab.jsoncodec.QuotedUint.wp
#print axioms Perennial.models_lab.jsoncodec.String.wp
#print axioms Perennial.models_lab.jsoncodec.AppendQuotedUint.wp
#print axioms Perennial.models_lab.jsoncodec.Valid.wp
#print axioms Perennial.models_lab.jsoncodec.scanOk_scanF
#print axioms Perennial.models_lab.jsoncodec.Nesting.wp
#print axioms Perennial.models_lab.jsoncodec.AppendCompact.wp
#print axioms Perennial.models_lab.pbcodec.SizeVarint.wp
#print axioms Perennial.models_lab.pbcodec.AppendVarint.wp
#print axioms Perennial.models_lab.pbcodec.AppendTag.wp
#print axioms Perennial.models_lab.pbcodec.AppendBytes.wp
#print axioms Perennial.models_lab.pbcodec.ConsumeVarint.wp
#print axioms Perennial.models_lab.pbcodec.ConsumeTag.wp
#print axioms Perennial.models_lab.pbcodec.ConsumeFieldTag.wp
#print axioms Perennial.models_lab.pbcodec.ConsumeBytes.wp
#print axioms Perennial.models_lab.pbcodec.ConsumeFixed32.wp
#print axioms Perennial.models_lab.pbcodec.ConsumeFixed64.wp
#print axioms Perennial.models_lab.pbcodec.skipScalar.wp
#print axioms Perennial.models_lab.pbcodec.SkipField.wp
#print axioms Perennial.models_lab.pbcodec.CopyBytes.wp
#print axioms Perennial.models_lab.pbcodec.CopyBytesOrNil.wp
#print axioms Perennial.models_lab.pbcodec.EncodeBool.wp
#print axioms Perennial.models_lab.pbcodec.cont.wp
#print axioms Perennial.models_lab.pbcodec.ValidUTF8.wp
#print axioms Perennial.models_lab.pbcodec.ValidString.wp
#print axioms Perennial.models_lab.pbcodec.AppendString.wp
