/- Dispatch one wire operation at the remaining transaction depth. -/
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

abbrev requestOpToOp.spec (n : Nat) : Prop :=
  ∀ (p : Loc) (op : txn.TxnOpW),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     requestAt n p op }}
    (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.requestOpToOp)) (Val #p))
  {{ (v : go_etcd_io.etcd.client.v3.Op), RET #v; opTAtC false v (proxyOp op) }}

end Perennial.EtcdGrove.grpcproxy
end
