/-
`NewLoggerV2(infoW, warningW, errorW, c)` (`google.golang.org/grpc/grpclog/internal`, `loggerv2.go`): a new `*loggerT`, whose four `log.Logger`s keep
the writers combined by severity. The writers are any that `io.MultiWriter` may be given. The spec gives the dynamic type only, as
`grpclog.NewLoggerV2`'s. Proved in `Proof/google_golang_org/grpc/grpclog/internal/NewLoggerV2.lean`. (p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import GeneratedProof.google_golang_org.grpc.grpclog.internal
public import Spec.io.MultiWriter
public import Perennial.Proof.log.Base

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
abbrev grpclog.internal.NewLoggerV2.spec : Prop :=
  ∀ (infoW warningW errorW : GoInterface) (c : google_golang_org.grpc.grpclog.internal.LoggerV2Config),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.log ∗
      io.writerArgOk infoW ∗ io.writerArgOk warningW ∗ io.writerArgOk errorW }}
    (App (App (App (App (Val (@! google_golang_org.grpc.grpclog.internal.NewLoggerV2)) (Val #infoW)) (Val #warningW)) (Val #errorW)) (Val #c))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.grpclog.internal.loggerT.ty) #l); True }}

end spec

end EtcdGrove
end Perennial
