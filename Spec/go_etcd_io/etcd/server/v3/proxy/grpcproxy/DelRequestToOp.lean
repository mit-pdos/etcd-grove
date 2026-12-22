/- A decoded DeleteRange request denotes the same operation after proxy conversion. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- Preserve the key, range end and request for previous values, including a single zero byte
as the end of an unbounded range. -/
abbrev DelRequestToOp.spec : Prop :=
  ∀ (r : Loc) (o : OpFull),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     txn.deleteRangeRequestIs r o }}
    (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.DelRequestToOp)) (Val #r))
  {{ (op : go_etcd_io.etcd.client.v3.Op), RET #op; opFullAt op o }}

end Perennial.EtcdGrove.grpcproxy
end
