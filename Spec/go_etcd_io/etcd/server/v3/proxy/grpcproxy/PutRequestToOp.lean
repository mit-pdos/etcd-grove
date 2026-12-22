/- The proxy preserves the fields of a protobuf PutRequest when it constructs the client Op. -/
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

/-- The converter also preserves the lease and value when their ignore flags are set.
The server checks whether those combinations are legal when it validates the request. -/
abbrev PutRequestToOp.spec : Prop :=
  ∀ (p : Loc) (o : OpFull),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      txn.putRequestIs p o }}
    (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.PutRequestToOp)) (Val #p))
  {{ (op : go_etcd_io.etcd.client.v3.Op), RET #op; opFullAt op o }}

end Perennial.EtcdGrove.grpcproxy
end
