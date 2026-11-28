/-
**Trust boundary**: grpc's `balancer.Register` (an axiom; see
`Spec/google_golang_org/grpc/balancer/Register.lean`). Lean-first.
-/
module

public import Spec.google_golang_org.grpc.balancer.Register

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

/-- **Trust boundary** (pr-nocrash/etcd-22328): `Register(b)` (grpc v1.84.0 `balancer/balancer.go:58-69`,
the model's verbatim) calls `b.Name()`, which returns by the premise; lower-cases the name unless
`envconfig.CaseSensitiveBalancerRegistries`, logging a warning through `logger` (`grpclog.Component`'s,
which returns) when that changes it; and stores `b` in the registry `m` (a map `make`d by the package's
initializer, so the store does not panic). The store is unsynchronized: Go's documentation of `Register`
("must only be called during initialization time (i.e. in an init() function), and is not
thread-safe"), which its callers here meet (the `init`s of the model's `roundrobin` and of
`client/v3/internal/balancer/leader`, run by package initialization, before any goroutine), is what
makes it race-free; the axiom assumes it. Not translated: `m` is a goose `[[skip]]`
(Code/google_golang_org/grpc/balancer.toml), which no verified code reads but through this axiom and
`balancer.Get`'s. -/
axiom balancer.Register.wp_proof : balancer.Register.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
