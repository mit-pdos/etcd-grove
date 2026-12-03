/-
`resolver.Address.Equal(o)` (grpc's `resolver/resolver.go:130`, translated with its body since #81 group D
stage 2, 2026-12-03): of two addresses with no attributes and no metadata, what grpc's resolver wrapper
dedups the reported addresses with (`ccResolverWrapper.update`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.resolver.Init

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

/-- **`a.Equal(o)` of two addresses with no attributes and no metadata** (the addresses grpc's dial
admits, `grpcAddrIn`): whether their `Addr` and `ServerName` agree. Only this case is specified: with
attributes it calls `(*Attributes).Equal` over their chains, and it compares the `Metadata`s with `==`,
which panics on an uncomparable dynamic type. -/
abbrev resolver.Address.Equal.spec : Prop :=
  ∀ (a o : google_golang_org.grpc.resolver.Address),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver ∗
      ⌜a.Attributes' = null ∧ o.Attributes' = null ∧ a.BalancerAttributes' = null ∧
        o.BalancerAttributes' = null ∧ a.Metadata' = GoInterface.nil ∧ o.Metadata' = GoInterface.nil⌝ }}
    (App (Val (a @!! google_golang_org.grpc.resolver.Address.ty @!! go!"Equal")) (Val #o))
  {{ RET #(decide (a.Addr' = o.Addr' ∧ a.ServerName' = o.ServerName')); True }}

end spec

end EtcdGrove
end Perennial
