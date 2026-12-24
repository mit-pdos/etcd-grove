/- Cache insertion only stores the response pointer. Linearizable reads
never inspect a previously stored reply. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.NewCache
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.keyFunc
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Index

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI EtcdPb
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

abbrev cache.Add.spec : Prop :=
  ∀ (c : Loc) (max : w64) (req resp : Loc) (r : RangeReqC),
    0 < max.toNat → max.toNat + 1 < 2^63 → rangeReqSize r < 2^48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache ∗
      isProxyCache c max reverseIndex ∗ rangeReqRoC req r }}
    (App (App (Val (c @!! go.GoType.PointerType cache.ty @!! go!"Add")) (Val #req)) (Val #resp))
  {{ RET #(); True }}

end Perennial.EtcdGrove.grpcproxy
