/- The RPC transfers an endpoint-specific fact about the decoded
response to the caller. Failures carry no information about the endpoint. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Net client etcd_dist EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

def etcdStatusSpecV (P : StatusRespC → IProp GF) (q : StatusReqC) (Φ : StatusRespC → IProp GF) : IProp GF :=
  iprop(⌜q.uf = []⌝ ∗ ∀ a, P a -∗ Φ a)

abbrev maintStatusCall (R : Loc → GoString → IProp GF) (P : GoString → StatusRespC → IProp GF) : Prop :=
  ∀ (mp : Loc) (ep : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      R mp ep ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
    (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"Status")) (Val #(GoInterface.ok ci))) (Val #ep))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
     ((⌜err = GoInterface.nil⌝ ∗ ∃ m : StatusRespC, maintStatusRecv resp m ∗ P ep m) ∨
      ⌜err ≠ GoInterface.nil⌝) }}

end Perennial.EtcdGrove.etcd_dist_client
