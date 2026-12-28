/-
`combineLoggers(lower, higher)` (`google.golang.org/grpc/grpclog/internal`, `loggerv2.go`): one of the two writers if the other is `io.Discard`, else
their `io.MultiWriter`. The comparisons do not panic whatever the writers, `io.Discard`'s type being comparable. Internal to `NewLoggerV2`.
Proved in `Proof/google_golang_org/grpc/grpclog/internal/combineLoggers.lean`. (p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import GeneratedProof.google_golang_org.grpc.grpclog.internal
public import Spec.io.MultiWriter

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

/-- See the file header. -/
abbrev grpclog.internal.combineLoggers.spec : Prop :=
  ∀ (lower higher : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.writerArgOk lower ∗ io.writerArgOk higher }}
    (App (App (Val (@! google_golang_org.grpc.grpclog.internal.combineLoggers)) (Val #lower)) (Val #higher))
  {{ (w : GoInterface), RET #w; io.writerArgOk w }}

end spec

end EtcdGrove
end Perennial
