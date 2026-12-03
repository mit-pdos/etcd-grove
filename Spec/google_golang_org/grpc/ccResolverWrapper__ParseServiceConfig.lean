/-
`ccr.ParseServiceConfig(js)` (the grpc model's `model_clientconn.go:138`, grpc's
`resolver.ClientConn.ParseServiceConfig`): parses through the connection's options. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`ccr.ParseServiceConfig(js)`** of a wrapper of the connection `conn` (read-only `cc`) whose options
are read-only, of a config the model accepts (`grpcScJsonOk`): a non-nil parse `grpcScOk`. -/
abbrev grpc.ccResolverWrapper.ParseServiceConfig.spec : Prop :=
  ∀ (ccr conn : Loc) (d : google_golang_org.grpc.dialOptions) (js : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ccResolverWrapper go!"cc" ccr ↦□ conn ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" conn ↦□ d ∗ ⌜grpcScJsonOk js⌝ }}
    (App (Val (ccr @!! go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty @!!
      go!"ParseServiceConfig")) (Val #js))
  {{ (p : Loc), RET #p; ⌜p ≠ null⌝ ∗ grpcScOk p }}

end spec

end EtcdGrove
end Perennial
