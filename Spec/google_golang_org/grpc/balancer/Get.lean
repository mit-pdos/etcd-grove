/-
`balancer.Get(roundrobin.Name)` (grpc's `balancer`, the model's `models/grpc/balancer/balancer.go`;
names only: its registry `m` is a goose `[[skip]]`). pr-nocrash/etcd-22328: `clientv3.newClient` checks
that its balancer is registered. Lean-first.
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

/-- `balancer.Get("round_robin")` (`roundrobin.Name`), once grpc's `roundrobin` is initialized (its
`init` registers its builder under that name): a non-nil builder. -/
abbrev balancer.Get.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.balancer ∗
      isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.balancer.roundrobin }}
    (App (Val (@! google_golang_org.grpc.balancer.Get)) (Val #(go!"round_robin")))
  {{ (b : GoInterface), RET #b; ⌜b ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
