/-
`grpclog.NewLoggerV2(infoW, warningW, errorW)` (`google.golang.org/grpc/grpclog`, `loggerv2.go`): a new logger of `grpclog/internal`'s type
`*loggerT`. It compares the writers with `io.Discard` and hands them to `log.New`, which only keeps them, and to `io.MultiWriter`, which reads the
writers of one that is a `*multiWriter`: so each must be one `io.MultiWriter` may be given (`io.writerArgOk`; any writer of another type is).
The logger's dynamic type is what a caller needs: not `*componentData`, which `SetLoggerV2` refuses (`grpclog.SetLoggerV2.spec`).
Proved in `Proof/google_golang_org/grpc/grpclog/NewLoggerV2.lean`. (p2-su-main, p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import GeneratedProof.google_golang_org.grpc.grpclog
public import Proof.go_etcd_io.etcd.cache.v3.Base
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
abbrev grpclog.NewLoggerV2.spec : Prop :=
  ∀ (infoW warningW errorW : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog ∗
      io.writerArgOk infoW ∗ io.writerArgOk warningW ∗ io.writerArgOk errorW }}
    (App (App (App (Val (@! google_golang_org.grpc.grpclog.NewLoggerV2)) (Val #infoW)) (Val #warningW)) (Val #errorW))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.grpclog.internal.loggerT.ty) #l); True }}

end spec

end EtcdGrove
end Perennial
