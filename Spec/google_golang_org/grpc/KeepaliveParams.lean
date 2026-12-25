/-
`grpc.KeepaliveParams(kp)` (grpc v1.84.0's `server.go:337`). (real start-up P11, 2026-12-25) Lean-first.
-/
module

public import Proof.google_golang_org.grpc.KeepaliveDefs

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

/-- **`grpc.KeepaliveParams(kp)`**, any parameters: an option that sets the server's keepalive parameters to `kp`, its ping time raised to the minimum
`v` (with a warning) if it is above zero and below. -/
abbrev grpc.KeepaliveParams.spec : Prop :=
  ∀ (kp : google_golang_org.grpc.keepalive.ServerParameters) (v : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpc.keepaliveMinIs v }}
    (App (Val (@! google_golang_org.grpc.KeepaliveParams)) (Val #kp))
  {{ (o : GoInterface), RET #o; grpc.keepaliveOpt o (grpc.keepaliveSet v kp) }}

end spec

end EtcdGrove
end Perennial
