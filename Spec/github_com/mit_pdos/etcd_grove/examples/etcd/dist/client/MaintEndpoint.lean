/- Connect the singleton client to its three Maintenance RPCs. The two
freshly dialled methods and the method on the main connection all address
the same member. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintCalls
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.go_etcd_io.etcd.client.v3.MaintenanceDial

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client etcd_dist

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def maintService (γ : KVNames) (H : w64 → w64 → w32 → IProp GF) (ep : GoString) : IProp GF :=
  iprop(isGrpcRpcsMd (Req := pbDefragmentRequest) (Rep := pbDefragmentResponse)
      [ep] go!"/etcdserverpb.Maintenance/Defragment" (maintSpecMd etcdDefragSpecV) ∗
    isGrpcRpcsMd (Req := pbHashKVRequest) (Rep := pbHashKVResponse)
      [ep] go!"/etcdserverpb.Maintenance/HashKV" (maintSpecMd (etcdHashKVSpecV H)) ∗
    isGrpcRpcsMd (Req := pbAlarmRequest) (Rep := pbAlarmResponse)
      [ep] go!"/etcdserverpb.Maintenance/Alarm" (maintSpecMd (etcdAlarmSpecT γ)))

instance maintService_persistent (γ : KVNames) (H : w64 → w64 → w32 → IProp GF) (ep : GoString) :
    Persistent (maintService γ H ep) := by
  unfold maintService; infer_instance

def maintenanceReceiver (Member : GoString → IProp GF) (mp : Loc) (ep : GoString) : IProp GF :=
  iprop(∃ cl conn : Loc, maintenanceObjS cl mp conn ∗ maintenanceEndpoint cl ep ∗
    clientReady cl conn [ep] ∗ isEtcdConnG cl conn [ep] ∗ Member ep)

instance maintenanceReceiver_persistent (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)] (mp : Loc) (ep : GoString) :
    Persistent (maintenanceReceiver Member mp ep) := by
  unfold maintenanceReceiver maintenanceEndpoint; infer_instance

theorem maintClient_ready (Member : GoString → IProp GF) (cl : Loc) (ep : GoString) :
    isMaintenanceClient cl ep ∗ Member ep ⊢ maintClient (maintenanceReceiver Member) cl ep := by
  iintro ⟨Hcl, Hm⟩
  iunfold isMaintenanceClient at Hcl
  icases Hcl with ⟨%mp, %conn, Hf, Ho, -, Hep, Hready, Hconn⟩
  iunfold maintClient
  iexists mp
  iframe Hf
  iunfold maintenanceReceiver
  iexists cl, conn
  iframe Ho Hep Hready Hconn Hm

theorem maint_outMD (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    ctxOk ci cd ⊢ ∃ om, metadata.outMD ci om := by
  iintro #H
  iunfold ctxOk at H
  icases H with ⟨-, #Ho⟩
  iunfold metadata.outgoingCtxOkC at Ho
  icases Ho with ⟨%om, #Ho⟩
  iexists om
  iexact Ho

end Perennial.EtcdGrove.etcd_dist_client
