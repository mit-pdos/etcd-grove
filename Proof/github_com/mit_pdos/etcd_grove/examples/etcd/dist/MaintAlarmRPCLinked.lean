/- The auth wrapper calls the same maintenanceServer used for HashKV and
Defragment. GET only needs the user check. Both refusals and failures
of the Raft call use the wire's error continuation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintAlarmRaftLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authMaintenanceServer__Alarm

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

abbrev alarmPin (s : Loc) (A : v3rpc.KVAns GF) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ A.revR)

abbrev alarmResult (s : Loc) (A : v3rpc.KVAns GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(alarmPin s A ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ c : AlarmRespC, alarmRespRoC resp c ∗ ⌜c.alarms = []⌝) ∨
     (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

abbrev alarmSlot (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(alarmPin s A ∗ E.RD)

abbrev alarmWireSpec : GrpcSpecMd (pbAlarmRequest (GF := GF)) pbAlarmResponse :=
  maintSpecMd etcdAlarmSpecV

abbrev alarmHandler (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (p : Loc) : IProp GF :=
  grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"Alarm")
    (alarmSlot s A E) alarmWireSpec

theorem alarmGuarded (hin : v3rpc.maintenanceServer.Alarm.spec (GF := GF))
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ms s : Loc) (cid mid : w64)
    (ci : GoInterfaceOk) (r : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      structFieldRef v3rpc.maintenanceServer go!"a" ms ↦□
        (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      alarmReqRoC r v3rpc.alarmListReq ∗
      authRaftOk s ci alarmListRQ etcdserverpb.AlarmResponse.ty
        iprop(alarmReaders s E ∗ A.revR) (v3rpc.alarmGetResult iprop(alarmReaders s E ∗ A.revR)) ⊢
    v3rpc.guardedOk2 (v3rpc.alarmTok E.authMode (W32 0)) (alarmPin s A) E.RD
      (go.GoType.PointerType v3rpc.maintenanceServer.ty) go!"Alarm" ms (GoInterface.ok ci) r
      (alarmResult s A) := by
  iintro ⟨#Hp, #Ha, #Hhdr, #Hq, #Hcall⟩
  unfold v3rpc.guardedOk2
  iintro %ai !> %R ⟨⟨Hl, Hr⟩, HD, -⟩ HR
  iapply (hin ms s A cid mid ci r (alarmReaders s E)) $$ [$Hp $Ha $Hhdr $Hq $Hr $Hcall Hl HD]
  · unfold alarmReaders; iframe
  inext
  iintro %resp %err ⟨⟨Hl, HD⟩, Hr, Hout⟩
  iapply HR
  unfold alarmResult alarmPin
  iframe

theorem alarmHandler_of_registered [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.Alarm.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.Alarm.spec (GF := GF))
    (hRR : EtcdServer.raftRequest.spec (GF := GF))
    (s p : Loc) (C : v3rpc.GrpcCfg GF) (ρ : ReqNames)
    (hprop : alarmListProposable s C.E ρ) (happly : alarmListApplied C.E ρ) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s C.E ρ ∗ isServerReadM ρ.kv.au s C.E ρ.rd ∗
      □ (|==> idCred ρ.ids 1) ∗ maintenanceAt s C p ⊢ alarmHandler s C.A C.E p := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hid, #Hm⟩
  ihave #Ha := srvAuthAt_of_viewsM _ s C.E ρ ρ.rd $$ [$Hreq $Hread]
  iunfold maintenanceAt at Hm
  icases Hm with ⟨%ms, %aa, %hs, %hn, %cid, %mid, #Hams, %haa, #Hag, -, -, #Hhdr, #Hfields, -⟩
  ihave #Haa : v3rpc.authAdminIs aa s C.E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact haa
  iunfold v3rpc.maintFields at Hfields
  icases Hfields with ⟨%lg, -, -, -, #Halarmer, -⟩
  unfold alarmHandler grpcHandlerOkMd
  iintro %q %Φ %Ψ %ci %cd %r !> %R ⟨⟨Hpin, HD⟩, #Hctx, #Hrc, #Hq, Hpre⟩ HR
  ihave HR := srvOut_other4 _ (pbAlarmResponse_notKv (GF := GF)) $$ HR
  iunfold grpcSpecAt at Hpre
  icases Hpre with ⟨%md, #Hmd, Hspec⟩
  iunfold alarmWireSpec, maintSpecMd, etcdAlarmSpecV at Hspec
  icases Hspec with ⟨⟨%hq, Hpost⟩, #Hdeny⟩
  subst q
  isimp only [pbAlarmRequest] at Hq
  icases Hq with ⟨#Hq, -⟩
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  imod (authPubLbM_zero (GF := GF) C.E.authMode) with #Hlb
  ihave #Hraft := alarmListRaft hRR s C.E ρ C.A hprop happly ci cd (auth.mdTokenOf md) $$
    [$Hp $Hreq $Hid $Hctx $Hrc $Htok]
  ihave #Hguard := alarmGuarded hin C.A C.E ms s cid mid ci r $$ [$Hp $Halarmer $Hhdr $Hraft]
  · unfold v3rpc.alarmListReq; iexact Hq
  ihave #Hact := v3rpc.alarmActionOk_of_decoded r _ $$ Hq
  iapply (hauth p ms aa s C.E ci cd (auth.mdTokenOf md) true r (W32 0)
    (alarmPin s C.A) (alarmResult s C.A) 0) $$
    [$Hp $Hams $Haa $Hlb $Hlib $HD $Hguard $Hpin $Hact]
  · isplitr
    · iunfold mvcc.txnCtx; iright; iexact Hctx
    isplitr
    · iintro !> -; iexact Htok
    iintro !> %h; cases h
  inext
  iintro %resp %err ⟨HD, Hout⟩
  iunfold v3rpc.guardOutC at Hout
  icases Hout with (Hout | ⟨%he, Hpin, %e0, -, ⟨-, #Hsafe⟩, -⟩)
  · iunfold alarmResult at Hout
    icases Hout with ⟨Hpin, Hout⟩
    icases Hout with (⟨%he, %c, #Hc, %hc⟩ | ⟨%he, #Hsafe⟩)
    · subst err
      ihave #Hsafe := go_etcd_io.etcd.cache.v3.srvErrOk_nil (GF := GF)
      ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      iapply HR
      unfold alarmSlot
      iframe Hpin HD Herr Hsafe
      iintro -; simp only [pbAlarmResponse]
      iexists c
      iframe Hc
      iapply Hpost
      ipureintro; simp [hc]
    · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      iapply HR
      unfold alarmSlot
      iframe Hpin HD Herr Hsafe
      iintro %h; exact (he.2 h).elim
  · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    iapply HR
    unfold alarmSlot
    iframe Hpin HD Herr Hsafe
    iintro %h; exact (he.2 h).elim

end Perennial.EtcdGrove.CorruptionCheck

end
