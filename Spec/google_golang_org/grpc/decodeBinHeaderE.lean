/-
`decodeBinHeader(v)` (the grpc model's `model_http_util.go`), as `grpc.decodeBinHeader.spec` with the
error formattable too (`fmtErrorOkOrNil`: `nil` or base64's `CorruptInputError`, which `fmt` prints by its
`Error()`): what the server transport's `operateHeaders` needs to format a malformed binary header's
error (#81 stage A7, 2026-12-04; base64's package fact gives it since then, ledger). A variant of
`Spec/google_golang_org/grpc/decodeBinHeader.lean`; proved in
`Proof/google_golang_org/grpc/decodeBinHeaderE.lean`.
-/
module

public import Proof.google_golang_org.grpc.HeaderFields
public import Spec.fmt.ErrorOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `grpc.decodeBinHeader.spec`, with `fmtErrorOkOrNil err` in the post. -/
abbrev grpc.decodeBinHeaderE.spec : Prop :=
  ∀ (v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.decodeBinHeader)) (Val #v))
  {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err); ∃ bs : List w8, b ↦* bs ∗
      ⌜(err = GoInterface.nil ↔ (grpcHdr.binHdrDec v).isSome) ∧
        ∀ out, grpcHdr.binHdrDec v = some out → bs = out⌝ ∗ fmtErrorOkOrNil err }}

end spec

end EtcdGrove
end Perennial
