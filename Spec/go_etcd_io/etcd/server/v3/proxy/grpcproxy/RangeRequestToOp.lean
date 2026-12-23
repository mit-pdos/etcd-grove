/- The gRPC proxy rebuilds the client's range options from a decoded request. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI

/-- The proxy always calls WithSort. The client normalizes ascending key order
to the default, even when the incoming request specified ascending explicitly. -/
def proxyRange (o : OpFull) : OpFull := withSortM o.sortTarget o.sortOrder o

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- Rebuild the range, preserving all filters and the consistency mode. -/
abbrev RangeRequestToOp.spec : Prop :=
  ∀ (r : Loc) (o : OpFull),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     txn.rangeRequestIs r o }}
    (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeRequestToOp)) (Val #r))
  {{ (op : go_etcd_io.etcd.client.v3.Op), RET #op; opFullAt op (proxyRange o) }}

end Perennial.EtcdGrove.grpcproxy
end
