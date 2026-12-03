/-
`grpcutil.ContentSubtype(ct)` (grpc's `internal/grpcutil/method.go:61-78`, with its body; grpc-s0,
2026-12-03, #81 group S stage 0: the server transport's `operateHeaders` validates a request's
`content-type` with it). Proved in `Proof/google_golang_org/grpc/internal/grpcutil/ContentSubtype.lean`.
-/
module

public import Proof.google_golang_org.grpc.internal.grpcutil.Defs
public import Proof.google_golang_org.grpc.HeaderFields

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `ContentSubtype(ct)`, once the package is initialized, returns `grpcutil.contentSubtypeOf ct`,
for any string (Go's index `contentType[16]` is in bounds: it is reached only when `ct` has the
16-byte prefix and is longer). -/
abbrev grpcutil.ContentSubtype.spec : Prop :=
  ∀ (ct : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.grpcutil }}
    (App (Val (@! google_golang_org.grpc.internal.grpcutil.ContentSubtype)) (Val #ct))
  {{ RET (PairV #(grpcutil.contentSubtypeOf ct).1 #(grpcutil.contentSubtypeOf ct).2); True }}

end spec

end EtcdGrove
end Perennial
