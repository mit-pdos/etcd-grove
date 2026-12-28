/-
`ccr.ReportError(err)` (the grpc model's `model_clientconn.go`, resolver.ClientConn.ReportError):
`ccr.update(nil, err)`, the resolver's error recorded with no address. Lean-first (#81 group C).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcDialOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **`ccr.ReportError(err)`** of a wrapper of addresses among `addrs` (`ccrOk`), of a connection whose
addresses admit the client preface (`ccrDialOk`, as `update`'s): returns.

The error is not constrained, and the connection's calls fail with it: this spec must not be handed to a resolver
(`grpcResolverCCOk`) without excluding the descriptions in `handlerDescs`, which only a handler's run gives
(`etc/grpcdesc-check.py` refuses an axiom that mentions `ReportError` without it). -/
abbrev grpc.ccResolverWrapper.ReportError.spec : Prop :=
  ∀ (ccr cc : Loc) (addrs : List GoString) (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ccrOk ccr cc addrs ∗
      ccrDialOk cc addrs }}
    (App (Val (ccr @!! go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty @!!
      go!"ReportError")) (Val #err))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
