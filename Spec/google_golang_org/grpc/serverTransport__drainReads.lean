/-
`t.drainReads()` (the grpc model's `model_transport.go`): reads and drops what the client sends on
the served connection `t` (`srvTransIs`, `InvGrpcSrvConn.lean`), until a `Read` fails. The reader
holds the acceptor's reading token (`recvTokL`, at the bytes `R` read so far, under the dialer's
protocol `Pc`), which it gets back after what it read.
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
abbrev grpc.serverTransport.drainReads.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps Pc : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (R : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ ∗
      recvTokL (Gg := hG.goose_globalGS) sc.cn true Pc R }}
    (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!!
      go!"drainReads")) (Val #()))
  {{ RET #(); ∃ R', recvTokL (Gg := hG.goose_globalGS) sc.cn true Pc (R ++ R') }}

end spec

end EtcdGrove
end Perennial
