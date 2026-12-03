/-
`timeoutUnitToDuration(u)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): the
duration of a `grpc-timeout` unit byte, for `decodeTimeout`.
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

/-- `timeoutUnitToDuration(u)` returns `timeoutUnitDur u` and `true` for a unit byte it knows, `0`
and `false` for any other. -/
abbrev grpc.timeoutUnitToDuration.spec : Prop :=
  ∀ (u : w8),
  {{ (True : IProp GF) }}
    (App (Val (@! google_golang_org.grpc.timeoutUnitToDuration)) (Val #u))
  {{ RET (PairV #((grpcHdr.timeoutUnitDur u).getD (W64 0)) #((grpcHdr.timeoutUnitDur u).isSome));
      True }}

end spec

end EtcdGrove
end Perennial
