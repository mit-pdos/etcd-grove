/-
`s.addConn(addr, st)` (the grpc model's `server.go`, `Server.addConn`; #81 stage B7): under `s.mu`
(the serving server's overlay, `srvMuOverlay`, `InvGrpcSrvMu.lean`), the served connection `st`
(`srvConnOk`) is added to the connections accepted at the listener's address `addr` (`s.conns[addr]`,
made when it is the first), and drained first if the server drains; or, once the server is stopped
(`s.conns` is `nil`), `st` is closed and `false` returned. The overlay's other fields `L` are kept.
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
abbrev grpc.Server.addConn.spec : Prop :=
  ∀ (gs : Loc) (L : IProp GF) (addr : GoString) (st : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvMuOverlay gs L ∗
      srvConnOk st }}
    (App (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"addConn"))
      (Val #addr)) (Val #st))
  {{ (ok : Bool), RET #ok; True }}

end spec

end EtcdGrove
end Perennial
