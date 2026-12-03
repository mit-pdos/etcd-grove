/-
`decodeMetadataHeader(k, v)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): a
metadata header's value as the server delivers it, a `-bin` key's decoded (`decodeBinHeader`), any
other as it is. Lean-first (#81 group S, 2026-12-03: the server's reading of a head,
`operateHeaders`). Proved in `Proof/google_golang_org/grpc/decodeMetadataHeader.lean`.
-/
module

public import Proof.google_golang_org.grpc.HeaderFields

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

/-- `decodeMetadataHeader(k, v)` returns a string and an error: the error is `nil` exactly when the
value decodes (`grpcHdr.mdHdrDec k v` is some string: always, for a key without the `-bin` suffix),
and then the string is the decoded value. -/
abbrev grpc.decodeMetadataHeader.spec : Prop :=
  ∀ (k v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (App (Val (@! google_golang_org.grpc.decodeMetadataHeader)) (Val #k)) (Val #v))
  {{ (r : GoString) (err : GoInterface), RET (PairV #r #err);
      ⌜(err = GoInterface.nil ↔ (grpcHdr.mdHdrDec k v).isSome) ∧
        ∀ out, grpcHdr.mdHdrDec k v = some out → r = out⌝ }}

end spec

end EtcdGrove
end Perennial
