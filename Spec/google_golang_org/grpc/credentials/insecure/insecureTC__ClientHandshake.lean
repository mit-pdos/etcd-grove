/-
`insecureTC.ClientHandshake(ctx, authority, conn)` (grpc's `credentials/insecure/insecure.go:43`,
translated with its body since #81 group C, C-F4, 2026-12-03): no handshake; the connection itself,
the insecure auth info, no error. The model's `ClientConn.dialAddr` calls it on the dialed connection.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.credentials.insecure.Init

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

/-- **The auth info of a connection dialed with the insecure credentials**:
`info{CommonAuthInfo{SecurityLevel: NoSecurity}}` (`NoSecurity` is `1`), what `grpcWrotePeer` admits
as a peer's `AuthInfo`. -/
abbrev insecure.insecureAuthInfo : GoInterface :=
  interface.mkOk google_golang_org.grpc.credentials.insecure.info.ty
    #(google_golang_org.grpc.credentials.insecure.info.mk
      (google_golang_org.grpc.credentials.CommonAuthInfo.mk (W64 1)))

/-- **`c.ClientHandshake(ctx, authority, conn)`** of the insecure credentials returns `conn` itself,
the insecure auth info (`insecure.insecureAuthInfo`) and `nil`, for any context and authority. -/
abbrev insecure.insecureTC.ClientHandshake.spec : Prop :=
  ∀ (c : google_golang_org.grpc.credentials.insecure.insecureTC) (ctx : GoInterface)
    (authority : GoString) (conn : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.credentials.insecure }}
    (App (App (App (Val (c @!! google_golang_org.grpc.credentials.insecure.insecureTC.ty @!!
      go!"ClientHandshake")) (Val #ctx)) (Val #authority)) (Val #conn))
  {{ RET (PairV (PairV #conn #insecure.insecureAuthInfo) #(interface.nil : GoInterface)); True }}

end spec

end EtcdGrove
end Perennial
