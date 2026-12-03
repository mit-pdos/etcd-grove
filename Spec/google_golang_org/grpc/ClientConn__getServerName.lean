/-
`cc.getServerName(addr)` (grpc's `clientconn.go`): the server name a connection attempt to `addr`
handshakes with: the dial options' `authority` if set, else the address's `ServerName` if set, else
the connection's `authority` (`grpcConnCore`'s read-only fields, `InvDial.lean`).
-/
module

public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.ClientConn.getServerName.spec : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) (addr : google_golang_org.grpc.resolver.Address),
  {{ grpcConnCore conn γ addrs ics dopts Ok }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"getServerName")) (Val #addr))
  {{ (r : GoString), RET #r; ∃ (au : GoString) (d : google_golang_org.grpc.dialOptions),
      structFieldRef google_golang_org.grpc.ClientConn go!"authority" conn ↦□ au ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" conn ↦□ d ∗
      ⌜r = if d.authority' ≠ go!"" then d.authority'
        else if addr.ServerName' ≠ go!"" then addr.ServerName' else au⌝ }}

end spec

end EtcdGrove
end Perennial
