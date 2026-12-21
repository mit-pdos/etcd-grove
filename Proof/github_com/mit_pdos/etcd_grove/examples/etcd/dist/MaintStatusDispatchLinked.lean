/- The registered Status method and its unary interceptor chain. The
handler contract is independent of which facts the caller asks the
server to establish about the response. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashDispatch
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Status_Handler

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb etcd_dist mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The method borrows the caller's resources and those of all the
interceptors, and returns both on success and failure. -/
theorem statusMethod_of_handler (p : Loc) (ics : List GoFunc) (S : IProp GF)
    (Rs : List (IProp GF)) (spec : GrpcSpecMd (pbStatusRequest (GF := GF)) pbStatusResponse) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"Status")
        iprop(S ∗ [∗list] R ∈ Rs, R) spec ∗
      srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Maintenance_Status_Handler) (hashReceiver p) ics
        iprop(S ∗ [∗list] R ∈ Rs, R) spec := by
  iintro ⟨#Ppb, #Hh, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨Hs, Hrs⟩, #Hctx, #Hrc, #Hdec, #Hch, Hspec⟩ HΨ
  ihave #Hblank : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.StatusRequest) -∗
      (pbStatusRequest (GF := GF)).blank l) $$ []
  · iintro !> %l H; simp only [pbStatusRequest]; iexact H
  ihave #HQ : iprop(□ ∀ l : Loc, (pbStatusRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.StatusRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.StatusRequest.ty, etcdserverpb.RangeRequest.ty]))
  iapply (etcdserverpb._Maintenance_Status_Handler.wp_proof pbStatusRequest pbStatusResponse spec
    ⟨go.GoType.PointerType v3rpc.authMaintenanceServer.ty, #p⟩ S ics Rs
    v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.ServerMethodSets.maint_impl) $$
    [$Ppb $Hblank $Hh $Hics $HQ $Hctx $Hrc $Hdec $Hch $Hspec $Hs $Hrs]
  inext
  iintro %resp %err ⟨HS, HRs, Hres⟩
  iapply HΨ
  iframe

/-- Use the exact registered tuple, including the receiver, to discharge
every dispatch of this name. Status allows refusal. -/
theorem statusServed_of_run (spec : GrpcSpecMd (pbStatusRequest (GF := GF)) pbStatusResponse)
    (p : Loc) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (q pw ql pc pa : Loc) (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs)
    (hReq : grpcReqModelOf GF etcdserverpb.StatusRequest.ty = some pbStatusRequestT)
    (hRep : grpcRepModelOf GF etcdserverpb.StatusResponse.ty = some pbStatusResponseT) :
    grpcRunOkMd (@! etcdserverpb._Maintenance_Status_Handler) (hashReceiver p) ics spec ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Maintenance/Status"
        (.unary ⟨statusReqWire, statusRespWire, spec, false⟩) := by
  have hmem : (go!"/etcdserverpb.Maintenance/Status",
      functions etcdserverpb._Maintenance_Status_Handler [], hashReceiver p) ∈ regs := by
    obtain ⟨_, _, h, -⟩ := hregs
    rw [h]
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨_, _, _, _, _, hnd⟩ := hregs
  iintro #Hrun
  simp only [grpcServesEnt]
  isplitr
  · ipureintro
    intro hs
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map.2 ⟨_, hmem, rfl⟩) _ hs rfl
  iintro %mh %srv %hin
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs _ _ mh _ srv hnd hmem hin
  iexists pbStatusRequestT, pbStatusResponseT, spec, false
  isplitr
  · ipureintro; exact ⟨hReq, hRep, rfl⟩
  rw [ite_eq_right (by decide : ¬ false = true)]
  simp only [pbStatusRequestT, pbStatusResponseT]
  iexact Hrun

end Perennial.EtcdGrove.CorruptionCheck
