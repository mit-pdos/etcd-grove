/- The complete AlarmList RPC on the registered receiver. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintAlarmRPCLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegisteredLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Alarm_Handler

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

abbrev alarmRun (p : Loc)
    (ics : List GoFunc) : IProp GF :=
  grpcRunOkMd (@! etcdserverpb._Maintenance_Alarm_Handler) (hashReceiver p) ics (alarmWireSpec)

theorem alarmRun_of_handler
    (hun : etcdserverpb._Maintenance_Alarm_Handler.spec (GF := GF))
    (γr : ReadNames) (A : v3rpc.KVAns GF)
    (E : apply.AEnv GF) (hrev : A.revR = mvccReaders E.γ 1)
    (s p : Loc) (il im iu : GoFunc) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      alarmHandler s A E p ∗ srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢ alarmRun p [il, im, iu] := by
  iintro ⟨#Ppb, #Hh, #Hil, #Him, #Hiu, #Hb, #Hr⟩
  let S : IProp GF := alarmSlot s A E
  let Rs : List (IProp GF) := [srvLgReader s, iprop(True), levelTok 0]
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] Rs $$ []
  · unfold Rs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  ihave #Hh' := grpcHandlerOkMd_slot _ S iprop(S ∗ [∗list] R ∈ Rs, R)
    iprop([∗list] R ∈ Rs, R) _ .rfl .rfl $$ Hh
  iapply srvRunOk_of_pools s E γr _ _ _ _ HL $$ [$Hb $Hr]
  imodintro
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Hbundle, #Hctx, #Hrc, Hdec, #Hch, Hspec⟩ HΨ
  iunfold srvRunBundle at Hbundle
  icases Hbundle with ⟨Ht, Hl, ⟨Hlead, Hd⟩, Ha, Hread, Hbe⟩
  ihave #Hblank : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AlarmRequest) -∗
      (pbAlarmRequest (GF := GF)).blank l) $$ []
  · iintro !> %l H; simp only [pbAlarmRequest]; iexact H
  ihave #HQ : iprop(□ ∀ l : Loc, (pbAlarmRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [kvReqTy, etcdserverpb.AlarmRequest.ty, etcdserverpb.RangeRequest.ty,
        etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty]))
  iapply (hun pbAlarmRequest pbAlarmResponse (alarmWireSpec)
    ⟨go.GoType.PointerType v3rpc.authMaintenanceServer.ty, #p⟩ S [il, im, iu] Rs
    v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.ServerMethodSets.maint_impl) $$
    [$Ppb $Hblank $Hh' $Hics $HQ $Hctx $Hrc $Hdec $Hch $Hspec Ha Hd Hl Ht Hlead]
  · unfold S alarmSlot alarmPin Rs
    rw [hrev]
    iframe
  inext
  iintro %resp %err ⟨⟨⟨Hlead, Ha⟩, Hd⟩, HRs, Hres, Hed⟩
  have h : ([∗list] R ∈ Rs, R) ⊣⊢ iprop(srvLgReader s ∗ True ∗ levelTok 0 ∗ emp) := .rfl
  icases h.1 $$ HRs with ⟨Hl, -, Ht, -⟩
  iapply HΨ
  iframe Hres Hed
  unfold srvRunBundle
  isimp only [hrev] at Ha
  iframe

/-- Use the exact registered tuple, including the receiver, to discharge
every dispatch of this name. Alarm allows refusal. -/
theorem alarmServed_of_run
    (p : Loc) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (q pw ql pc pa : Loc) (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs)
    (hReq : grpcReqModelOf GF etcdserverpb.AlarmRequest.ty = some pbAlarmRequestT)
    (hRep : grpcRepModelOf GF etcdserverpb.AlarmResponse.ty = some pbAlarmResponseT) :
    alarmRun (GF := GF) p ics ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Maintenance/Alarm"
        (.unary ⟨alarmReqWire, alarmRespWire, alarmWireSpec, false⟩) := by
  have hmem : (go!"/etcdserverpb.Maintenance/Alarm",
      functions etcdserverpb._Maintenance_Alarm_Handler [], hashReceiver p) ∈ regs := by
    obtain ⟨_, _, h, -⟩ := hregs
    rw [h]
    apply List.mem_append_right
    exact List.mem_cons_self ..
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
  iexists pbAlarmRequestT, pbAlarmResponseT, alarmWireSpec, false
  isplitr
  · ipureintro; exact ⟨hReq, hRep, rfl⟩
  rw [ite_eq_right (by decide : ¬ false = true)]
  simp only [pbAlarmRequestT, pbAlarmResponseT]
  iunfold alarmRun at Hrun
  iexact Hrun

/-- The server uses the same interceptor chain and live receiver as HashKV.
Only the two protocol-specific GET obligations remain. -/
theorem alarm_served_at [HasExt reflectExt] [ErrorStringLeaf] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (ρ : ReqNames) (s pm : Loc) (C : v3rpc.GrpcCfg GF)
    (E : apply.AEnv GF) (wl : Option KVWl)
    (hprop : alarmListProposable s E ρ) (happly : alarmListApplied E ρ)
    (hA : C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd wl (W64 0) [] .none 0 none)
    (hE : C.E = E) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (q pw ql pc pa : Loc)
    (hregs : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗ maintenanceAt s C pm ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    grpcServesEnt [il, im, iu] sics regs sregs go!"/etcdserverpb.Maintenance/Alarm"
      (.unary ⟨alarmReqWire, alarmRespWire, alarmWireSpec, false⟩) := by
  subst E
  have hrev : C.A.revR = mvccReaders C.E.γ 1 := by rw [hA]; rfl
  iintro ⟨#Hp, #Hreq, #Hread, #Hid, #Hm, #Hil, #Him, #Hiu, #Hb, #Hr⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hh := alarmHandler_of_registered v3rpc.maintenanceServer.wp_Alarm
    v3rpc.authMaintenanceServer.wp_Alarm EtcdServer.wp_raftRequest s pm C ρ hprop happly $$
    [$Hp $Hreq $Hread $Hid $Hm]
  ispecialize Him $$ %v3rpc.learnerReqOk
  iapply alarmServed_of_run pm _ sics regs sregs q pw ql pc pa hregs
    pbAlarmRequestT_reg pbAlarmResponseT_reg
  iapply alarmRun_of_handler etcdserverpb._Maintenance_Alarm_Handler.wp_proof
    ρ.rd C.A C.E hrev s pm il im iu HL
  iframe #

end Perennial.EtcdGrove.CorruptionCheck

end
