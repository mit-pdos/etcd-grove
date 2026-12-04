/-
`decodeMetadataHeader(k, v)` (the grpc model's `model_http_util.go`), as `grpc.decodeMetadataHeader.spec`
with the error formattable too (`fmtErrorOkOrNil`: `nil` or base64's `CorruptInputError`): what the server
transport's `operateHeaders` needs for `status.Newf(codes.Internal, "malformed binary metadata %q in header
%q: %v", ...)` (#81 stage A7, 2026-12-04). A variant of `Spec/google_golang_org/grpc/decodeMetadataHeader.lean`;
proved in `Proof/google_golang_org/grpc/decodeMetadataHeaderE.lean`.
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

/-- `grpc.decodeMetadataHeader.spec`, with `fmtErrorOkOrNil err` in the post. -/
abbrev grpc.decodeMetadataHeaderE.spec : Prop :=
  ∀ (k v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (App (Val (@! google_golang_org.grpc.decodeMetadataHeader)) (Val #k)) (Val #v))
  {{ (r : GoString) (err : GoInterface), RET (PairV #r #err);
      ⌜(err = GoInterface.nil ↔ (grpcHdr.mdHdrDec k v).isSome) ∧
        ∀ out, grpcHdr.mdHdrDec k v = some out → r = out⌝ ∗ fmtErrorOkOrNil err }}

end spec

end EtcdGrove
end Perennial
