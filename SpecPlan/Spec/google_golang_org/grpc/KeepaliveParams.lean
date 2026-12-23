/-
`grpc.KeepaliveParams` (grpc-go, assumed).

Users: embed (`etcd.go:784`), `examples/lib/etcdstart`.

Why true: server-side pings and connection ages close transports; runs see their contexts done. The age's jitter
is `rand.Int64N(2*(age/10))`, which panics for an age that is negative or 1 to 9ns (grpc-go v1.84.0
`internal/transport/http2_server.go:234,1497-1505`); 0 means no limit. embed sets only `Time` and `Timeout`.

Changes: restored (round 1; `specs-ref/Spec/google_golang_org/grpc/KeepaliveParams.lean`): a neutral option.

Margin: none.
-/
module

public import SpecPlan.Spec.google_golang_org.grpc.Api
public import GeneratedProof.google_golang_org.grpc.keepalive

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Grpc

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `grpc.KeepaliveParams(kp)`: an option changing nothing the specs model; `MaxConnectionAge` is 0 (no limit)
or at least 10ns. -/
def KeepaliveParams.spec : Prop :=
  ∀ (kp : google_golang_org.grpc.keepalive.ServerParameters),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      ⌜sint.Z kp.MaxConnectionAge' = 0 ∨ 10 ≤ sint.Z kp.MaxConnectionAge'⌝ }}
    (App (Val (@! google_golang_org.grpc.KeepaliveParams)) (Val #kp))
  {{ (v : GoInterface), RET #v; srvOptAt v id }}

end spec

end Grpc
end EtcdGrove
end Perennial
