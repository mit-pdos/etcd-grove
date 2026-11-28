/-
`balancer.Register(b)` (grpc's `balancer`, the model's `models/grpc/balancer/balancer.go`; names only:
its registry `m` is a goose `[[skip]]`). pr-nocrash/etcd-22328: the `init`s of the model's
`roundrobin` and of the client's leader-aware balancer (`client/v3/internal/balancer/leader`) call it.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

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

/-- `balancer.Register(b)` of a builder `b` (a non-nil interface value of dynamic type `t` and value
`x`) whose `Name()` returns: it returns. (Go: `name := b.Name()`, lower-cased unless the registry is
case sensitive, with a `logger.Warningf` when that changes it; then `m[name] = b`.) -/
abbrev balancer.Register.spec : Prop :=
  ∀ (t : go.GoType) (x : val),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.balancer ∗
      □ (∀ Φ : val → IProp GF, ▷ (∀ s : GoString, Φ #s) -∗
          WP (App (Val #(methods t go!"Name" x)) (Val #())) {{ Φ }}) }}
    (App (Val (@! google_golang_org.grpc.balancer.Register)) (Val #(interface.mkOk t x)))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
