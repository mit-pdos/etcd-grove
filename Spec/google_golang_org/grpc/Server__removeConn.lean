/-
`s.removeConn(addr, st)` (the grpc model's `server.go`, `Server.removeConn`; #81 stage B7): under
`s.mu` (the serving server's overlay, `srvMuOverlay`, `InvGrpcSrvMu.lean`), the connection `st` is
removed from those accepted at `addr` (the address's entry too, once it has none left) and `s.cv`
broadcast; nothing once the server is stopped or `addr` has no entry. The overlay's other fields `L`
are kept.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvMu

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.Server.removeConn.spec : Prop :=
  ∀ (gs : Loc) (L : IProp GF) (addr : GoString) (st : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvMuOverlay gs L }}
    (App (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!!
      go!"removeConn")) (Val #addr)) (Val #st))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
