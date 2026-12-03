/-
`chainUnaryClientInterceptors(cc)` (the grpc model's `clientconn.go:326-344`): chains the connection's unary
interceptors into `dopts.unaryInt`. Lean-first (no Rocq counterpart).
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

/-- **`chainUnaryClientInterceptors(cc)`** with no chained interceptors (`dopts.chainUnaryInts` nil, as no
dial option descriptor sets them): `dopts.unaryInt` is unchanged (none, or the one). -/
abbrev grpc.chainUnaryClientInterceptors.spec : Prop :=
  ∀ (cc : Loc) (d : google_golang_org.grpc.dialOptions),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      ⌜d.chainUnaryInts' = slice.nil⌝ }}
    (App (Val (@! google_golang_org.grpc.chainUnaryClientInterceptors)) (Val #cc))
  {{ RET #(); structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d }}

end spec

end EtcdGrove
end Perennial
