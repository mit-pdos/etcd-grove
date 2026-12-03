/-
`decodeTimeout(s)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): the server's
reading of a `grpc-timeout` header value (`operateHeaders`), as `grpcHdr.timeoutOf`.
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

/-- `decodeTimeout(s)` returns the duration `timeoutOf s` and a `nil` error when `s` is a timeout,
else `0` and an error (`fmt.Errorf`'s, or `strconv.ParseUint`'s `*NumError`) that `fmt` formats by its
`Error()` (`operateHeaders` formats it into its status, `%v`). -/
abbrev grpc.decodeTimeout.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.decodeTimeout)) (Val #s))
  {{ (d : w64) (err : GoInterface), RET (PairV #d #err);
      ⌜d = (grpcHdr.timeoutOf s).getD (W64 0) ∧ (err = .nil ↔ (grpcHdr.timeoutOf s).isSome)⌝ ∗
      fmtErrorOkOrNil err }}

end spec

end EtcdGrove
end Perennial
