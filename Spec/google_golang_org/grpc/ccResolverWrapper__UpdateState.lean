/-
`ccr.UpdateState(s)` (the grpc model's `model_clientconn.go:105`, grpc's `resolver.ClientConn.UpdateState`):
records the state's addresses. Lean-first (no Rocq counterpart).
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

/-- **`ccr.UpdateState(st)`** of a wrapper of addresses among `addrs` (`ccrOk`), of a state of addresses
among them with grpc's service config, or none (`grpcStateOk`), of a connection whose addresses admit the
client preface (`ccrDialOk`, #81's F1: `update` connects to each new one): returns `nil`. -/
abbrev grpc.ccResolverWrapper.UpdateState.spec : Prop :=
  ∀ (ccr cc : Loc) (addrs : List GoString) (st : google_golang_org.grpc.resolver.State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ccrOk ccr cc addrs ∗
      ccrDialOk cc addrs ∗ grpcStateOk addrs st }}
    (App (Val (ccr @!! go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty @!!
      go!"UpdateState")) (Val #st))
  {{ RET #GoInterface.nil; True }}

end spec

end EtcdGrove
end Perennial
