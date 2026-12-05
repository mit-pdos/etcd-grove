/-
The linked results of `models.lab/jsoncodec`'s encoders (#24 J2) and of its scanner and decoding
helpers (dsverify-lab's, from `dsv-vr`), `Nesting` and `AppendCompact`, apart from `Results.lean` so that
a main-tree linking module (the server's `Link`, whose membership JSON proofs take them) imports
them without the part's package initializers (`Init`, Net's `PkgInitExt`).
-/
module

public import Net.Proof.models_lab.jsoncodec.htmlByte
public import Net.Proof.models_lab.jsoncodec.appendEscapedASCII
public import Net.Proof.models_lab.jsoncodec.seqLenOf
public import Net.Proof.models_lab.jsoncodec.seqLen
public import Net.Proof.models_lab.jsoncodec.AppendString
public import Net.Proof.models_lab.jsoncodec.AppendUint
public import Net.Proof.models_lab.jsoncodec.AppendInt
public import Net.Proof.models_lab.jsoncodec.AppendRaw
public import Net.Proof.models_lab.jsoncodec.AppendBool
public import Net.Proof.models_lab.jsoncodec.IsSpace
public import Net.Proof.models_lab.jsoncodec.SkipSpace
public import Net.Proof.models_lab.jsoncodec.Scan
public import Net.Proof.models_lab.jsoncodec.ScanOk
public import Net.Proof.models_lab.jsoncodec.Valid
public import Net.Proof.models_lab.jsoncodec.Nesting
public import Net.Proof.models_lab.jsoncodec.AppendCompact
public import Net.Proof.models_lab.jsoncodec.AppendQuotedUint
public import Net.Proof.models_lab.jsoncodec.ValueEnd
public import Net.Proof.models_lab.jsoncodec.At
public import Net.Proof.models_lab.jsoncodec.Next
public import Net.Proof.models_lab.jsoncodec.Empty
public import Net.Proof.models_lab.jsoncodec.byteAt
public import Net.Proof.models_lab.jsoncodec.hexVal
public import Net.Proof.models_lab.jsoncodec.hex4
public import Net.Proof.models_lab.jsoncodec.appendRune
public import Net.Proof.models_lab.jsoncodec.seqLenBytes
public import Net.Proof.models_lab.jsoncodec.unqEsc
public import Net.Proof.models_lab.jsoncodec.unqStep
public import Net.Proof.models_lab.jsoncodec.unquote
public import Net.Proof.models_lab.jsoncodec.Str
public import Net.Proof.models_lab.jsoncodec.Member
public import Net.Proof.models_lab.jsoncodec.Digits
public import Net.Proof.models_lab.jsoncodec.Uint
public import Net.Proof.models_lab.jsoncodec.QuotedUint
public import Net.Proof.models_lab.jsoncodec.String
public import Net.Proof.models_lab.jsoncodec.Bool
public import Net.Proof.models_lab.jsoncodec.FoldEq
public import Net.Proof.models_lab.jsoncodec.signedParts
public import Net.Proof.models_lab.jsoncodec.statusOf
public import Net.Proof.models_lab.jsoncodec.signed
public import Net.Proof.models_lab.jsoncodec.Int
public import Perennial.Proof.strings.Link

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

theorem jsoncodec.htmlByte.wp [jsoncodec.Assumptions] :
    jsoncodec.htmlByte.spec (GF := GF) (hG := hG) :=
  jsoncodec.htmlByte.wp_proof

theorem jsoncodec.appendEscapedASCII.wp [jsoncodec.Assumptions] :
    jsoncodec.appendEscapedASCII.spec (GF := GF) (hG := hG) :=
  jsoncodec.appendEscapedASCII.wp_proof jsoncodec.htmlByte.wp

theorem jsoncodec.seqLenOf.wp [jsoncodec.Assumptions] :
    jsoncodec.seqLenOf.spec (GF := GF) (hG := hG) :=
  jsoncodec.seqLenOf.wp_proof

theorem jsoncodec.seqLen.wp [jsoncodec.Assumptions] :
    jsoncodec.seqLen.spec (GF := GF) (hG := hG) :=
  jsoncodec.seqLen.wp_proof jsoncodec.seqLenOf.wp

theorem jsoncodec.AppendString.wp [jsoncodec.Assumptions] :
    jsoncodec.AppendString.spec (GF := GF) (hG := hG) :=
  jsoncodec.AppendString.wp_proof jsoncodec.appendEscapedASCII.wp jsoncodec.seqLen.wp

theorem jsoncodec.AppendUint.wp [jsoncodec.Assumptions] :
    jsoncodec.AppendUint.spec (GF := GF) (hG := hG) :=
  jsoncodec.AppendUint.wp_proof

-- (#85, 2026-12-04) `AppendInt`, over `AppendUint` (etcdserverpb's `HashKVResponse` codec)
theorem jsoncodec.AppendInt.wp [jsoncodec.Assumptions] :
    jsoncodec.AppendInt.spec (GF := GF) (hG := hG) :=
  jsoncodec.AppendInt.wp_proof jsoncodec.AppendUint.wp

theorem jsoncodec.AppendRaw.wp [jsoncodec.Assumptions] :
    jsoncodec.AppendRaw.spec (GF := GF) (hG := hG) :=
  jsoncodec.AppendRaw.wp_proof

theorem jsoncodec.AppendBool.wp [jsoncodec.Assumptions] :
    jsoncodec.AppendBool.spec (GF := GF) (hG := hG) :=
  jsoncodec.AppendBool.wp_proof

theorem jsoncodec.SkipSpace.wp [jsoncodec.Assumptions] :
    jsoncodec.SkipSpace.spec (GF := GF) (hG := hG) :=
  jsoncodec.SkipSpace.wp_proof jsoncodec.IsSpace.wp_proof

theorem jsoncodec.Scan.wp [jsoncodec.Assumptions] :
    jsoncodec.Scan.spec (GF := GF) (hG := hG) :=
  jsoncodec.Scan.wp_proof jsoncodec.SkipSpace.wp

theorem jsoncodec.ValueEnd.wp [jsoncodec.Assumptions] :
    jsoncodec.ValueEnd.spec (GF := GF) (hG := hG) :=
  jsoncodec.ValueEnd.wp_proof jsoncodec.Scan.wp

theorem jsoncodec.At.wp [jsoncodec.Assumptions] :
    jsoncodec.At.spec (GF := GF) (hG := hG) :=
  jsoncodec.At.wp_proof jsoncodec.SkipSpace.wp

theorem jsoncodec.Next.wp [jsoncodec.Assumptions] :
    jsoncodec.Next.spec (GF := GF) (hG := hG) :=
  jsoncodec.Next.wp_proof jsoncodec.SkipSpace.wp

theorem jsoncodec.Empty.wp [jsoncodec.Assumptions] :
    jsoncodec.Empty.spec (GF := GF) (hG := hG) :=
  jsoncodec.Empty.wp_proof jsoncodec.SkipSpace.wp

theorem jsoncodec.byteAt.wp [jsoncodec.Assumptions] :
    jsoncodec.byteAt.spec (GF := GF) (hG := hG) :=
  jsoncodec.byteAt.wp_proof

theorem jsoncodec.hexVal.wp [jsoncodec.Assumptions] :
    jsoncodec.hexVal.spec (GF := GF) (hG := hG) :=
  jsoncodec.hexVal.wp_proof

theorem jsoncodec.hex4.wp [jsoncodec.Assumptions] :
    jsoncodec.hex4.spec (GF := GF) (hG := hG) :=
  jsoncodec.hex4.wp_proof jsoncodec.byteAt.wp jsoncodec.hexVal.wp

theorem jsoncodec.appendRune.wp [jsoncodec.Assumptions] :
    jsoncodec.appendRune.spec (GF := GF) (hG := hG) :=
  jsoncodec.appendRune.wp_proof

theorem jsoncodec.seqLenBytes.wp [jsoncodec.Assumptions] :
    jsoncodec.seqLenBytes.spec (GF := GF) (hG := hG) :=
  jsoncodec.seqLenBytes.wp_proof jsoncodec.seqLenOf.wp jsoncodec.byteAt.wp

theorem jsoncodec.unqEsc.wp [jsoncodec.Assumptions] :
    jsoncodec.unqEsc.spec (GF := GF) (hG := hG) :=
  jsoncodec.unqEsc.wp_proof jsoncodec.byteAt.wp jsoncodec.hex4.wp jsoncodec.appendRune.wp

theorem jsoncodec.unqStep.wp [jsoncodec.Assumptions] :
    jsoncodec.unqStep.spec (GF := GF) (hG := hG) :=
  jsoncodec.unqStep.wp_proof jsoncodec.byteAt.wp jsoncodec.unqEsc.wp jsoncodec.seqLenBytes.wp

theorem jsoncodec.unquote.wp [jsoncodec.Assumptions] :
    jsoncodec.unquote.spec (GF := GF) (hG := hG) :=
  jsoncodec.unquote.wp_proof jsoncodec.byteAt.wp jsoncodec.unqStep.wp

theorem jsoncodec.Str.wp [jsoncodec.Assumptions] :
    jsoncodec.Str.spec (GF := GF) (hG := hG) :=
  jsoncodec.Str.wp_proof jsoncodec.byteAt.wp jsoncodec.unquote.wp

theorem jsoncodec.Member.wp [jsoncodec.Assumptions] :
    jsoncodec.Member.spec (GF := GF) (hG := hG) :=
  jsoncodec.Member.wp_proof jsoncodec.SkipSpace.wp jsoncodec.Str.wp

theorem jsoncodec.Digits.wp [jsoncodec.Assumptions] :
    jsoncodec.Digits.spec (GF := GF) (hG := hG) :=
  jsoncodec.Digits.wp_proof

theorem jsoncodec.Uint.wp [jsoncodec.Assumptions] :
    jsoncodec.Uint.spec (GF := GF) (hG := hG) :=
  jsoncodec.Uint.wp_proof jsoncodec.At.wp jsoncodec.ValueEnd.wp jsoncodec.Digits.wp

theorem jsoncodec.QuotedUint.wp [jsoncodec.Assumptions] :
    jsoncodec.QuotedUint.spec (GF := GF) (hG := hG) :=
  jsoncodec.QuotedUint.wp_proof jsoncodec.At.wp jsoncodec.ValueEnd.wp jsoncodec.Digits.wp

theorem jsoncodec.String.wp [jsoncodec.Assumptions] :
    jsoncodec.String.spec (GF := GF) (hG := hG) :=
  jsoncodec.String.wp_proof jsoncodec.At.wp jsoncodec.Str.wp jsoncodec.ValueEnd.wp

theorem jsoncodec.Bool.wp [jsoncodec.Assumptions] :
    jsoncodec.Bool.spec (GF := GF) (hG := hG) :=
  jsoncodec.Bool.wp_proof jsoncodec.At.wp jsoncodec.ValueEnd.wp

theorem jsoncodec.AppendQuotedUint.wp [jsoncodec.Assumptions] :
    jsoncodec.AppendQuotedUint.spec (GF := GF) (hG := hG) :=
  jsoncodec.AppendQuotedUint.wp_proof jsoncodec.AppendUint.wp

theorem jsoncodec.Valid.wp [jsoncodec.Assumptions] :
    jsoncodec.Valid.spec (GF := GF) (hG := hG) :=
  jsoncodec.Valid.wp_proof jsoncodec.Scan.wp jsoncodec.SkipSpace.wp

/-- `jsoncodec.Scan` computes `JsonScan.scanF` (`jsoncodec.scanOk_of`, linked). -/
theorem jsoncodec.scanOk_scanF [jsoncodec.Assumptions] :
    ⊢ jsoncodec.scanOk (GF := GF) JsonScan.scanF jsoncodec.scanFn :=
  jsoncodec.scanOk_of jsoncodec.Scan.wp

theorem jsoncodec.Nesting.wp [jsoncodec.Assumptions] :
    jsoncodec.Nesting.spec (GF := GF) (hG := hG) :=
  jsoncodec.Nesting.wp_proof

theorem jsoncodec.AppendCompact.wp [jsoncodec.Assumptions] :
    jsoncodec.AppendCompact.spec (GF := GF) (hG := hG) :=
  jsoncodec.AppendCompact.wp_proof jsoncodec.Valid.wp jsoncodec.IsSpace.wp_proof
    jsoncodec.htmlByte.wp

-- (json-member, 2026-12-04) `FoldEq`, over Perennial's `strings.EqualFold`
theorem jsoncodec.FoldEq.wp [jsoncodec.Assumptions] :
    jsoncodec.FoldEq.spec (GF := GF) (hG := hG) :=
  jsoncodec.FoldEq.wp_proof strings.wp_EqualFold

-- (#85 hashkv2, 2026-12-04) `Int` (a signed integer field: `HashKVRequest.Revision`), over any bytes
theorem jsoncodec.signedParts.wp [jsoncodec.Assumptions] :
    jsoncodec.signedParts.spec (GF := GF) (hG := hG) :=
  jsoncodec.signedParts.wp_proof

theorem jsoncodec.statusOf.wp [jsoncodec.Assumptions] :
    jsoncodec.statusOf.spec (GF := GF) (hG := hG) :=
  jsoncodec.statusOf.wp_proof jsoncodec.signedParts.wp jsoncodec.Digits.wp

theorem jsoncodec.signed.wp [jsoncodec.Assumptions] :
    jsoncodec.signed.spec (GF := GF) (hG := hG) :=
  jsoncodec.signed.wp_proof jsoncodec.signedParts.wp jsoncodec.Digits.wp

theorem jsoncodec.Int.wp [jsoncodec.Assumptions] :
    jsoncodec.Int.spec (GF := GF) (hG := hG) :=
  jsoncodec.Int.wp_proof jsoncodec.At.wp jsoncodec.ValueEnd.wp jsoncodec.signed.wp
    jsoncodec.statusOf.wp

end results

end models_lab
end Perennial
