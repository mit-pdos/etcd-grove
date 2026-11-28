/-
**Trust boundary**: grpc's `balancer.Get` of the default balancer (an axiom; see
`Spec/google_golang_org/grpc/balancer/Get.lean`). Lean-first.
-/
module

public import Spec.google_golang_org.grpc.balancer.Get

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary** (pr-nocrash/etcd-22328): `Get(name)` (grpc v1.84.0 `balancer/balancer.go:84-96`,
the model's verbatim) lower-cases `name` unless the registry is case sensitive (`"round_robin"` is
lower case: the same name either way, with no warning) and returns `m[name]`, or `nil` if absent. Once
grpc's `roundrobin` is initialized, its `init` (`balancer.Register(builder{})`, grpc's
`balancer/roundrobin/roundrobin.go`, kept by the model's `models/grpc/balancer/roundrobin`) has stored
its builder under `roundrobin.Name = "round_robin"`, a non-nil interface (`builder{}`); a later
`Register` of another builder under that name stores another non-nil interface (`Register` calls
`b.Name()`, so a nil `b` panics before the store), and nothing deletes it but grpc's
`unregisterForTesting` (reached only through `internal.BalancerUnregister`, which only grpc's tests
call). The read is unsynchronized; registrations happen only at initialization (`Register`'s
documented contract, `balancer.Register.wp_proof`), before any call of this. Not translated: the
registry `m` is a goose `[[skip]]`. -/
axiom balancer.Get.wp_proof : balancer.Get.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
