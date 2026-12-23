/- What the downgrade workload consumes from `Maintenance.Downgrade` (#102 item 10), through a client of a
member that serves it at the clients' contract (`downgradeService`, at `etcdDowngradeSpecV`). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.DowngradeEndpoint
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintStatus

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Net client etcd_dist EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Downgrade(ctx, action, ver)`** through the Maintenance object `mp` of a client of `ep`. The caller does
not ask to enable a downgrade that is allowed (`srvDgReqOk`); a `nil` error means a Validate of an allowed
version, or a Cancel (`srvDgOk`). An error says nothing, and neither does the reply. -/
abbrev maintDowngradeCall (R : Loc → GoString → IProp GF) : Prop :=
  ∀ (mp : Loc) (ep : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (action : w32) (ver : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (R mp ep ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ ⌜srvDgReqOk ⟨action, ver, []⟩ ∧ strsSizeOk [ver]⌝) }}
    (App (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"Downgrade")) (Val #(GoInterface.ok ci))) (Val #action)) (Val #ver))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
     levelTok 0 ∗ ⌜err = GoInterface.nil → srvDgOk ⟨action, ver, []⟩⌝ }}

end Perennial.EtcdGrove.etcd_dist_client
