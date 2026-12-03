/-
`isWhitelistedHeader(hdr)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): whether a
reserved header key still goes into the metadata the server delivers (`operateHeaders`' default case).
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

/-- `isWhitelistedHeader(h)` returns whether `h` is one of `whitelistedHdrs` (`:authority`,
`user-agent`). -/
abbrev grpc.isWhitelistedHeader.spec : Prop :=
  ∀ (h : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! google_golang_org.grpc.isWhitelistedHeader)) (Val #h))
  {{ RET #(decide (h ∈ grpcHdr.whitelistedHdrs)); True }}

end spec

end EtcdGrove
end Perennial
