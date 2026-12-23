/- Convert a whole transaction, preserving both branches. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnModel

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

abbrev TxnRequestToOp.spec (n : Nat) : Prop :=
  ∀ (r : Loc) (cs : List CmpModel) (ts es : List txn.TxnOpW),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     txnAt n r cs ts es }}
    (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRequestToOp)) (Val #r))
  {{ (v : go_etcd_io.etcd.client.v3.Op), RET #v;
     opTAtC false v (.txn OpFull.txnInit cs (proxyOps ts) (proxyOps es)) }}

end Perennial.EtcdGrove.grpcproxy
end
