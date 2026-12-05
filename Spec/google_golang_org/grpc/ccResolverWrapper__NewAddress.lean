/-
`ccr.NewAddress(addrs)` (the grpc model's `model_clientconn.go`, resolver.ClientConn.NewAddress):
`ccr.update(addrs, errors.New("produced zero addresses"))`. Lean-first (#81 group C).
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

/-- **`ccr.NewAddress(sl)`** of a wrapper of addresses among `addrs` (`ccrOk`), with addresses among
them (`grpcAddrIn`), of a connection whose addresses admit the client preface (`ccrDialOk`): returns,
as `update`'s spec. -/
abbrev grpc.ccResolverWrapper.NewAddress.spec : Prop :=
  ∀ (ccr cc : Loc) (addrs : List GoString) (sl : GoSlice) (dq : DFrac)
    (ads : List google_golang_org.grpc.resolver.Address),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ccrOk ccr cc addrs ∗
      ccrDialOk cc addrs ∗ sl ↦*{dq} ads ∗ ⌜∀ a ∈ ads, grpcAddrIn addrs a⌝ }}
    (App (Val (ccr @!! go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty @!!
      go!"NewAddress")) (Val #sl))
  {{ RET #(); sl ↦*{dq} ads }}

end spec

end EtcdGrove
end Perennial
