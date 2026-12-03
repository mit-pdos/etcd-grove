/-
`(*ClientConn).validateTransportCredentials()` (the grpc model's `clientconn.go:302-324`): checks the
connection's transport and per-RPC credentials. Lean-first (no Rocq counterpart).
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

/-- **`cc.validateTransportCredentials()`** with no credentials bundle, the transport credentials `nil` or
grpc's insecure ones (`insecureCredsIs`), and per-RPC credentials `pcs` whose `RequireTransportSecurity`
returns (`pcRtsOk`): an error unless the transport credentials are set, and no error
when they are and there are no per-RPC credentials. -/
abbrev grpc.ClientConn.validateTransportCredentials.spec : Prop :=
  ∀ (cc : Loc) (d : google_golang_org.grpc.dialOptions) (pcs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      ⌜d.copts'.CredsBundle' = GoInterface.nil ∧
        (d.copts'.TransportCredentials' = GoInterface.nil ∨ insecureCredsIs d.copts'.TransportCredentials')⌝ ∗
      d.copts'.PerRPCCredentials' ↦*□ pcs ∗
      [∗list] pc ∈ pcs, pcRtsOk pc }}
    (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"validateTransportCredentials")) (Val #()))
  {{ (err : GoInterface), RET #err;
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      ⌜(err = GoInterface.nil → d.copts'.TransportCredentials' ≠ GoInterface.nil) ∧
        (d.copts'.TransportCredentials' ≠ GoInterface.nil → pcs = [] → err = GoInterface.nil)⌝ }}

end spec

end EtcdGrove
end Perennial
