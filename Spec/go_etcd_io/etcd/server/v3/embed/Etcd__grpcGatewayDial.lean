/-
`(*embed.Etcd).grpcGatewayDial(splitHTTP)` (`server/embed/etcd.go:807`). (real start-up P11, 2026-12-25) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Goroutines

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic
open go_etcd_io.etcd.server.v3.embed (Config Etcd)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`e.grpcGatewayDial(splitHTTP)`** with the gRPC gateway off (`--enable-grpc-gateway=false`): `nil`, and `serve` then starts no gateway. -/
abbrev embed.Etcd.grpcGatewayDial.spec : Prop :=
  ∀ (e : Loc) (c : Config) (γ : embed.EtcdNames) (split : Bool),
  c.EnableGRPCGateway' = false →
  {{ (embed.etcdShared e c γ : IProp GF) }}
    (App (Val (e @!! go.GoType.PointerType Etcd.ty @!! go!"grpcGatewayDial")) (Val #split))
  {{ RET #func.nil; True }}

end spec

end EtcdGrove
end Perennial
