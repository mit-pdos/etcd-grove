/-
`decodeBinHeader(v)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): a `-bin`
header's value decoded, `base64.StdEncoding.DecodeString(v)` when `len(v)%4 == 0`, else
`base64.RawStdEncoding.DecodeString(v)`. Lean-first (#81 group S, 2026-12-03: the server's reading of a
head, `operateHeaders`). Proved in `Proof/google_golang_org/grpc/decodeBinHeader.lean`.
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

/-- `decodeBinHeader(v)` returns a fresh slice and an error: the error is `nil` exactly when `v`
decodes (`grpcHdr.binHdrDec v` is some bytes), and then the slice holds those bytes. -/
abbrev grpc.decodeBinHeader.spec : Prop :=
  ∀ (v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.decodeBinHeader)) (Val #v))
  {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err); ∃ bs : List w8, b ↦* bs ∗
      ⌜(err = GoInterface.nil ↔ (grpcHdr.binHdrDec v).isSome) ∧
        ∀ out, grpcHdr.binHdrDec v = some out → bs = out⌝ }}

end spec

end EtcdGrove
end Perennial
