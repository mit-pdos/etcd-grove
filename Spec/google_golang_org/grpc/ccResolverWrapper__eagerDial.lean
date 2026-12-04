/-
`ccr.eagerDial(addr)` (the grpc model's `model_clientconn.go`, #81's F1, 2026-12-04): the connection the
resolver wrapper makes, with no RPC, to an address a resolver update newly reported (as grpc-go's
pick_first `SubConn.Connect()`): `dialAddr(addr)` (dial, handshake, the client preface out, the server's
in), the connection closed if made; then, at the model's choice, again, unless the wrapper is closed.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcDialOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **`ccr.eagerDial(a)`** of a wrapper of addresses among `addrs` (`ccrOk`) of a connection whose
addresses admit the client preface (`ccrDialOk`), for an address `a` among them (`grpcAddrIn`): returns. -/
abbrev grpc.ccResolverWrapper.eagerDial.spec : Prop :=
  ∀ (ccr cc : Loc) (addrs : List GoString) (a : google_golang_org.grpc.resolver.Address),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ccrOk ccr cc addrs ∗
      ccrDialOk cc addrs ∗ ⌜grpcAddrIn addrs a⌝ }}
    (App (Val (ccr @!! go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty @!!
      go!"eagerDial")) (Val #a))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
