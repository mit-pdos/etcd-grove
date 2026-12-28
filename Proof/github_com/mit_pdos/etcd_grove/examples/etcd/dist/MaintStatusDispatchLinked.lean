/- The registered Status method and its unary interceptor chain. The
handler contract is independent of which facts the caller asks the
server to establish about the response. -/
module

public import Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashDispatch
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Status_Handler
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStatusRPC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDefragPool
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link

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
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨Hs, Hrs⟩, #Hctx, #Hrc, Hdec, #Hch, Hspec⟩ HΨ
  ihave #Hblank : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.StatusRequest) -∗
      (pbStatusRequest (GF := GF)).blank l) $$ []
  · iintro !> %l H; simp only [pbStatusRequest]; iexact H
  ihave #HQ : iprop(□ ∀ l : Loc, (pbStatusRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.StatusRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.StatusRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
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
    (hReq : grpcReqOk (pbStatusRequestT (GF := GF)))
    (hRep : grpcRepOk (pbStatusResponseT (GF := GF))) :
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
  · ipureintro; exact ⟨hReq, hRep, rfl, nofun⟩
  rw [ite_eq_right (by decide : ¬ false = true)]
  simp only [pbStatusRequestT, pbStatusResponseT]
  iexact Hrun

abbrev statusRun (p : Loc) (ics : List GoFunc) : IProp GF :=
  grpcRunOkMd (@! etcdserverpb._Maintenance_Status_Handler) (hashReceiver p) ics statusWireSpec

/-- **The registered Status method runs** (d4-status-srv): the handler on the `*authMaintenanceServer`
(`statusHandler`), through the interceptor chain (`statusMethod_of_handler`), with the per-call loans of
Defragment's pools (`defragRunOk_of_pools`: level 0, the live backend reader, the KV readers). -/
theorem statusRun_of_handler (γr : ReadNames) (A : v3rpc.KVAns GF)
    (E : apply.AEnv GF) (hrev : A.revR = revRd E.γ true)
    (s p : Loc) (il im iu : GoFunc) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      statusHandler s A E p ∗ srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ∗ srvVerPool s E ⊢ statusRun p [il, im, iu] := by
  iintro ⟨#Ppb, #Hh, #Hil, #Him, #Hiu, #Hb, #Hr, #Hv⟩
  let S : IProp GF := iprop(mvccRevSlots E.γ 1 ∗ defragCall s E ∗ E.RD)
  let Rs : List (IProp GF) := [srvLgReader s, iprop(True), levelTok 0]
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] Rs $$ []
  · unfold Rs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  have hrs : ([∗list] R ∈ Rs, R) ⊣⊢ iprop(srvLgReader s ∗ True ∗ levelTok 0 ∗ emp) := .rfl
  have equiv : iprop(S ∗ [∗list] R ∈ Rs, R) ⊣⊢ iprop(statusSlot s A E ∗ srvLgReader s) := by
    unfold S statusSlot statusPin
    rw [hrev]
    constructor
    · iintro ⟨⟨Hs, Hc, Hd⟩, Hrs⟩
      icases (maintRs_iff s E.γ).1 $$ [$Hs $Hrs] with ⟨Hr, Hl⟩
      iframe
    · iintro ⟨⟨⟨Hr, Hc⟩, Hd⟩, Hl⟩
      icases (maintRs_iff s E.γ).2 $$ [$Hr $Hl] with ⟨Hs, Hrs⟩
      iframe
  ihave #Hh' := grpcHandlerOkMd_slot _ _ _ _ _ equiv.1 equiv.2 $$ Hh
  ihave #Hm := statusMethod_of_handler p [il, im, iu] iprop(mvccRevSlots E.γ 1 ∗ defragCall s E ∗ E.RD) Rs
    statusWireSpec $$ [$Ppb $Hh' $Hics]
  have hb1 : defragBundle (GF := GF) s E γr ⊢ iprop((mvccRevSlots E.γ 1 ∗ defragCall s E ∗ E.RD) ∗ [∗list] R ∈ Rs, R) ∗
      iprop(srvLeadTimeReader s ∗ mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s) := by
    unfold defragBundle srvReqReader
    iintro ⟨Ht, Hl, ⟨Hlead, Hd⟩, ⟨⟨Hg, Ha⟩, Hread, Hbe⟩, Hlive⟩
    iframe Hlead Hread Hbe Ha Hg Hlive Hd
    iapply hrs.2; iframe
  have hb2 : iprop(((mvccRevSlots E.γ 1 ∗ defragCall s E ∗ E.RD) ∗ [∗list] R ∈ Rs, R) ∗
      (srvLeadTimeReader s ∗ mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s)) ⊢ defragBundle (GF := GF) s E γr := by
    unfold defragBundle srvReqReader
    iintro ⟨⟨⟨Ha, Hlive, Hd⟩, Hrs⟩, Hlead, Hg, Hread, Hbe⟩
    icases hrs.1 $$ Hrs with ⟨Hl, -, Ht, -⟩
    iframe
  ihave #Hm' := grpcMethodOkMd_slot _ _ _ _ _ _ _ hb1 hb2 $$ Hm
  unfold statusRun
  iapply defragRunOk_of_pools s E γr _ _ _ _ HL $$ [$Hm' $Hb $Hr $Hv]

/-- **Each member serves `Status`** (d4-status-srv; #101 items 4 and 10): at the exact registered tuple,
under the server's calls (`statusCalleeAt`, at any fact `L` of the learner flag). -/
theorem status_served_at [HasExt reflectExt] [ErrorStringLeaf]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (ρ : ReqNames) (s pm : Loc) (C : v3rpc.GrpcCfg GF)
    (E : apply.AEnv GF) (wl : Option KVWl) (L : Bool → Prop)
    (hA : C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd wl (W64 0) [] .none 0 none)
    (hE : C.E = E) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (q pw ql pc pa : Loc)
    (hregs : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ statusCalleeAt s E L ∗
      maintenanceAt s C pm ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ∗ srvVerPool s E ⊢
    grpcServesEnt [il, im, iu] sics regs sregs go!"/etcdserverpb.Maintenance/Status"
      (.unary ⟨statusReqWire, statusRespWire, statusWireSpec, false⟩) := by
  subst E
  have hrev : C.A.revR = revRd C.E.γ true := by rw [hA]; exact v3rpc.srvKVAnsM_revR ..
  iintro ⟨#Hp, #Hreq, #Hread, #Hcall, #Hm, #Hil, #Him, #Hiu, #Hb, #Hr, #Hv⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hh := statusHandler_of_registered v3rpc.maintenanceServer.wp_Status
    v3rpc.authMaintenanceServer.wp_Status s pm C ρ L hrev $$ [$Hp $Hreq $Hread $Hcall $Hm]
  ispecialize Him $$ %v3rpc.learnerReqOk
  iapply statusServed_of_run statusWireSpec pm _ sics regs sregs q pw ql pc pa hregs
    pbStatusRequestT_ok pbStatusResponseT_ok
  iapply statusRun_of_handler ρ.rd C.A C.E hrev s pm il im iu HL
  iframe #

end Perennial.EtcdGrove.CorruptionCheck
