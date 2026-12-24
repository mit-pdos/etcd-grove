/- A cache lookup key is the full wire encoding, including unknown fields. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI EtcdPb
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

abbrev cache.keyFunc.spec : Prop :=
  ∀ (q : Loc) (r : RangeReqC), rangeReqSize r < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache ∗
     rangeReqRoC q r }}
    (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.keyFunc)) (Val #q))
  {{ RET #(rangeReqEnc r : GoString); True }}

end Perennial.EtcdGrove.grpcproxy
