/-
`ccr.update(addrs, err)` (the grpc model's `model_clientconn.go:76`): records an update's addresses (or the
resolver's error) and wakes the waiting attempts; since #81's F1 (2026-12-04) it also starts the eager
connection to each address it adds (`go ccr.eagerDial(a)`), so its addresses must admit the client
preface (`ccrDialOk`). Lean-first (no Rocq counterpart).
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

/-- **`ccr.update(sl, err)`** of a wrapper of addresses among `addrs` (`ccrOk`), with addresses among
them (`grpcAddrIn`), of a connection whose addresses admit the client preface (`ccrDialOk`, #81's F1):
returns. (On a closed wrapper it does nothing; else it adds the addresses it has not recorded,
deduplicated with `Address.Equal`, and starts the eager connection to each.) -/
abbrev grpc.ccResolverWrapper.update.spec : Prop :=
  ∀ (ccr cc : Loc) (addrs : List GoString) (sl : GoSlice) (dq : DFrac)
    (ads : List google_golang_org.grpc.resolver.Address) (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ccrOk ccr cc addrs ∗
      ccrDialOk cc addrs ∗ sl ↦*{dq} ads ∗
      ⌜∀ a ∈ ads, grpcAddrIn addrs a⌝ }}
    (App (App (Val (ccr @!! go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty @!!
      go!"update")) (Val #sl)) (Val #err))
  {{ RET #(); sl ↦*{dq} ads }}

end spec

end EtcdGrove
end Perennial
