/-
`(*ClientConn).initAuthority()` (the grpc model's `clientconn.go:817-851`, grpc-go v1.84.0's): the
connection's authority, which `NewClient` stores. Lean-first (no Rocq counterpart).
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

/-- **`cc.initAuthority()`** (#81 nc2, 2026-12-03), for a dial with no authority option
(`dopts.authority` empty: no descriptor sets it), grpc's insecure transport credentials (whose
`Info().ServerName` is empty) and a resolver builder that is not an `AuthorityOverrider`: the
authority is the parsed target's endpoint, escaped (`encodeAuthority`, prefixed with `localhost` when
the endpoint starts with `:`); it stores it in `cc.authority` and returns `nil`. -/
abbrev grpc.ClientConn.initAuthority.spec : Prop :=
  ∀ (cc : Loc) (d : google_golang_org.grpc.dialOptions) (dq : DFrac)
    (pt : google_golang_org.grpc.resolver.Target) (pq : DFrac) (rb : GoInterface) (rq : DFrac)
    (ii : GoInterfaceOk) (au0 : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦{dq} d ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦{pq} pt ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦{rq} rb ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"authority" cc ↦ au0 ∗
      ⌜d.authority' = [] ∧ insecureCredsIs d.copts'.TransportCredentials' ∧ rb = GoInterface.ok ii ∧
        go.typeSetContains ii.ty google_golang_org.grpc.resolver.AuthorityOverrider.ty = false⌝ }}
    (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"initAuthority")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦{dq} d ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦{pq} pt ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦{rq} rb ∗
      ∃ au : GoString, structFieldRef google_golang_org.grpc.ClientConn go!"authority" cc ↦ au }}

end spec

end EtcdGrove
end Perennial
