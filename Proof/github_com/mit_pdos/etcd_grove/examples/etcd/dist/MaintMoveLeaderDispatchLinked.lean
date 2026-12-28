/- The complete MoveLeader RPC on the registered receiver (#101 item 10). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMoveLeaderRPC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegisteredLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_MoveLeader_Handler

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

abbrev moveLeaderRun (p : Loc) (ics : List GoFunc) : IProp GF :=
  grpcRunOkMd (@! etcdserverpb._Maintenance_MoveLeader_Handler) (hashReceiver p) ics
    moveLeaderWireSpec

/-- The interceptors lend the logger reader slot (to the method, for `s.Logger()`) and the level-0
token (kept in the frame); the run bundle's other parts are the handler's or stay in the frame. -/
theorem moveLeaderRun_of_handler
    (hun : etcdserverpb._Maintenance_MoveLeader_Handler.spec (GF := GF))
    (γr : ReadNames) (A : v3rpc.KVAns GF)
    (E : apply.AEnv GF) (hrev : A.revR = revRd E.γ true)
    (s p : Loc) (il im iu : GoFunc) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      moveLeaderHandler s A E p ∗ srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢ moveLeaderRun p [il, im, iu] := by
  iintro ⟨#Ppb, #Hh, #Hil, #Him, #Hiu, #Hb, #Hr⟩
  let S : IProp GF := iprop(mvccRevSlots E.γ 1 ∗ E.RD)
  let Rs : List (IProp GF) := [srvLgReader s, iprop(True), levelTok 0]
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] Rs $$ []
  · unfold Rs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  have hrs : ([∗list] R ∈ [srvLgReader (GF := GF) s, iprop(True), levelTok 0], R) ⊣⊢
      iprop(srvLgReader s ∗ True ∗ levelTok 0 ∗ emp) := .rfl
  have equiv : iprop(S ∗ [∗list] R ∈ Rs, R) ⊣⊢ iprop(mlSlot s A E ∗ emp) := by
    unfold S mlSlot mlPin
    rw [hrev]
    constructor
    · iintro ⟨⟨Hs, Hd⟩, Hrs⟩
      icases (maintRs_iff s E.γ).1 $$ [$Hs $Hrs] with ⟨Hr, Hl⟩
      iframe
    · iintro ⟨⟨⟨Hr, Hl⟩, Hd⟩, -⟩
      icases (maintRs_iff s E.γ).2 $$ [$Hr $Hl] with ⟨Hs, Hrs⟩
      iframe
  ihave #Hh' := grpcHandlerOkMd_slot _ _ _ _ _ equiv.1 equiv.2 $$ Hh
  iapply srvRunOk_of_pools s E γr _ _ _ _ HL $$ [$Hb $Hr]
  imodintro
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Hbundle, #Hctx, #Hrc, Hdec, #Hch, Hspec⟩ HΨ
  iunfold srvRunBundle at Hbundle
  icases Hbundle with ⟨Ht, Hl, ⟨Hlead, Hd⟩, Hq, Hread, Hbe⟩
  iunfold srvReqReader at Hq
  icases Hq with ⟨Hg, Ha⟩
  ihave #Hblank : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.MoveLeaderRequest) -∗
      (pbMoveLeaderRequest (GF := GF)).blank l) $$ []
  · iintro !> %l H; simp only [pbMoveLeaderRequest]; iexact H
  ihave #HQ : iprop(□ ∀ l : Loc, (pbMoveLeaderRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.MoveLeaderRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.MoveLeaderRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (hun pbMoveLeaderRequest pbMoveLeaderResponse moveLeaderWireSpec
    ⟨go.GoType.PointerType v3rpc.authMaintenanceServer.ty, #p⟩ S [il, im, iu] Rs
    v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.ServerMethodSets.maint_impl) $$
    [$Ppb $Hblank $Hh' $Hics $HQ $Hctx $Hrc $Hdec $Hch $Hspec Ha Hd Hl Ht]
  · unfold S; iframe Ha Hd
    unfold Rs
    iapply hrs.2; iframe
  inext
  iintro %resp %err ⟨⟨Ha, Hd⟩, HRs, Hres, Hed⟩
  unfold Rs
  icases hrs.1 $$ HRs with ⟨Hl, -, Ht, -⟩
  iapply HΨ
  iframe Hres Hed
  unfold srvRunBundle srvReqReader
  iframe

/-- Use the exact registered tuple, including the receiver, to discharge
every dispatch of this name. MoveLeader allows refusal. -/
theorem moveLeaderServed_of_run
    (p : Loc) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (q pw ql pc pa : Loc) (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs)
    (hReq : grpcReqModelOf GF etcdserverpb.MoveLeaderRequest.ty = some pbMoveLeaderRequestT)
    (hRep : grpcRepModelOf GF etcdserverpb.MoveLeaderResponse.ty = some pbMoveLeaderResponseT) :
    moveLeaderRun (GF := GF) p ics ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Maintenance/MoveLeader"
        (.unary ⟨moveLeaderReqWire, moveLeaderRespWire, moveLeaderWireSpec, false⟩) := by
  have hmem : (go!"/etcdserverpb.Maintenance/MoveLeader",
      functions etcdserverpb._Maintenance_MoveLeader_Handler [], hashReceiver p) ∈ regs := by
    obtain ⟨_, _, h, -⟩ := hregs
    rw [h]
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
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
  iexists pbMoveLeaderRequestT, pbMoveLeaderResponseT, moveLeaderWireSpec, false
  isplitr
  · ipureintro; exact ⟨hReq, hRep, rfl⟩
  rw [ite_eq_right (by decide : ¬ false = true)]
  simp only [pbMoveLeaderRequestT, pbMoveLeaderResponseT]
  iunfold moveLeaderRun at Hrun
  iexact Hrun

/-- **The member serves `/etcdserverpb.Maintenance/MoveLeader`** at `maintSpecMd
etcdMoveLeaderSpecV`, through the registered `*authMaintenanceServer` (auth off in the deployments
that use it: the guard passes for every caller), the inner `maintenanceServer.MoveLeader` and the
server's `MoveLeader`, with the same interceptor chain and pools as the other Maintenance methods. -/
theorem moveLeader_served_at [HasExt reflectExt] [ErrorStringLeaf] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (ρ : ReqNames) (s pm : Loc) (C : v3rpc.GrpcCfg GF)
    (E : apply.AEnv GF) (wl : Option KVWl)
    (hA : C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd wl (W64 0) [] .none 0 none)
    (hE : C.E = E) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (q pw ql pc pa : Loc)
    (hregs : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ maintenanceAt s C pm ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    grpcServesEnt [il, im, iu] sics regs sregs go!"/etcdserverpb.Maintenance/MoveLeader"
      (.unary ⟨moveLeaderReqWire, moveLeaderRespWire, moveLeaderWireSpec, false⟩) := by
  subst E
  have hrev : C.A.revR = revRd C.E.γ true := by rw [hA]; exact v3rpc.srvKVAnsM_revR ..
  iintro ⟨#Hp, #Hreq, #Hread, #Hm, #Hil, #Him, #Hiu, #Hb, #Hr⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hh := moveLeaderHandler_of_registered v3rpc.maintenanceServer.wp_MoveLeader
    v3rpc.authMaintenanceServer.wp_MoveLeader EtcdServer.wp_MoveLeader s pm C ρ $$
    [$Hp $Hreq $Hread $Hm]
  ispecialize Him $$ %v3rpc.learnerReqOk
  iapply moveLeaderServed_of_run pm _ sics regs sregs q pw ql pc pa hregs
    pbMoveLeaderRequestT_reg pbMoveLeaderResponseT_reg
  iapply moveLeaderRun_of_handler etcdserverpb._Maintenance_MoveLeader_Handler.wp_proof
    ρ.rd C.A C.E hrev s pm il im iu HL
  iframe #

end Perennial.EtcdGrove.CorruptionCheck

end
