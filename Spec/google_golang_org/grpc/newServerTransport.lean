/-
`newServerTransport(conn, maxRecv, sh)` (the grpc model's `model_transport.go`): the served
connection over `conn`, the acceptor's end (`true`) of the connection `cn` (`net.connAt`, `connIs`),
whose writer has written `W`: the preface, with the frames' protocol `Ps` the call library's
`grpcSrvP Svc`, or anything once the end is closed (`srvWireLk`'s two arms). It returns `t` with
`srvTransIs t Svc Ps sc γ` (`InvGrpcSrvConn.lean`) for `sc` its arguments and the peer `p` it
allocated, owned by the caller (`handleRawConn` sets its `AuthInfo`), holding the connection's
remote and local addresses, and the other halves of the response counter (at `0`) and of the
dispatched stream (`nil`). Its stats handler `sh` is `nil` or has `grpcStatsHandlerOk` (2026-12-04, ledger:
`srvTransIs` carries it; the server's handler has it, `srvStatsIs_ok`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn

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
abbrev grpc.newServerTransport.spec : Prop :=
  ∀ (Svc : GrpcSvc GF) (Ps : Proto GF) (c : Loc) (cn : Nat) (a : GoString) (la ra : GoInterface)
    (mx : w64) (sh : GoInterface) (W : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      net.connAt (GF := GF) c cn true a la ra ∗ connIs (Gg := hG.goose_globalGS) cn ∗
      sendTok (Gg := hG.goose_globalGS) cn true Ps W ∗
      (⌜Ps = grpcSrvP Svc ∧ W = settingsBytes⌝ ∨ endClosedLb (Gg := hG.goose_globalGS) cn true) ∗
      (⌜sh = interface.nil⌝ ∨ grpcStatsHandlerOk sh) }}
    (App (App (App (Val (@! google_golang_org.grpc.newServerTransport))
      (Val #(interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #c))) (Val #mx)) (Val #sh))
  {{ (t : Loc), RET #t; ∃ (p : Loc) (γ : SrvConnNames),
      srvTransIs t Svc Ps ⟨cn, a, c, la, ra, p, mx, sh⟩ γ ∗
      p ↦ google_golang_org.grpc.peer.Peer.mk ra la interface.nil ∗
      dghostVar γ.dn (DFrac.own (1 : Qp).half) (0 : Nat) ∗
      dghostVar γ.sp (DFrac.own (1 : Qp).half) Loc.null }}

end spec

end EtcdGrove
end Perennial
