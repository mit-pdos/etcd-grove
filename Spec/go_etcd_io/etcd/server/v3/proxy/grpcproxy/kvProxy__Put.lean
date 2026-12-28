/- The Put handler returns the client's Put projection even on error. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.WriteCalls

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

abbrev kvProxy.Put.spec : Prop :=
  ∀ (p : Loc) (ctx : GoInterface) (r : Loc) (o : OpFull)
    (Q : go_etcd_io.etcd.client.v3.OpResponse → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     putReqAt r o ∗ writeCalls p ctx o Q }}
    (App (App (Val (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Put")) (Val #ctx)) (Val #r))
  {{ (resp : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface),
     RET (PairV #resp.put' #err); Q resp err }}

end Perennial.EtcdGrove.grpcproxy
