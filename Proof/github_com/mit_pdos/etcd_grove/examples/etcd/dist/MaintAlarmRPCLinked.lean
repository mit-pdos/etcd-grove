/- The auth wrapper calls the same maintenanceServer used for HashKV and
Defragment. With auth on a GET only needs the user check, the others an admin. Both refusals and failures
of the Raft call use the wire's error continuation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintAlarmRaftLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactEnv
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

abbrev alarmResult (s : Loc) (A : v3rpc.KVAns GF) (am : apply.AlarmModel) (W : AlarmSet → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(alarmPin s A ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ (c : AlarmRespC) (S : AlarmSet), alarmRespRoC resp c ∗ ⌜alarmMemsOk am S c.alarms⌝ ∗ W S) ∨
     (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

abbrev alarmSlot (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) : IProp GF :=
  iprop(alarmPin s A ∗ E.RD)

abbrev alarmWireSpec (γ : KVNames) : GrpcSpecMd (pbAlarmRequest (GF := GF)) pbAlarmResponse :=
  maintSpecMd (etcdAlarmSpecT γ)

abbrev alarmHandler (γ : KVNames) (s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (p : Loc) : IProp GF :=
  grpcHandlerOkMd (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"Alarm")
    (alarmSlot s A E) (alarmWireSpec γ)

theorem alarmGuarded (hin : v3rpc.maintenanceServer.Alarm.spec (GF := GF))
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ms s : Loc) (cid mid : w64)
    (ci : GoInterfaceOk) (r : Loc) (q : AlarmReqC) (hsz : alarmReqSize q < reqSizeMax) (W : AlarmSet → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      structFieldRef v3rpc.maintenanceServer go!"a" ms ↦□
        (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
      v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
      alarmReqRoC r q ∗
      authRaftOk s ci (irrAlarm (alarmModelOf q)) etcdserverpb.AlarmResponse.ty
        iprop(alarmReaders s E ∗ A.revR)
        (v3rpc.alarmResult (alarmModelOf q) W iprop(alarmReaders s E ∗ A.revR)) ⊢
    v3rpc.guardedOk2 (v3rpc.alarmTok E.authMode q.action) (alarmPin s A) E.RD
      (go.GoType.PointerType v3rpc.maintenanceServer.ty) go!"Alarm" ms (GoInterface.ok ci) r
      (alarmResult s A (alarmModelOf q) W) := by
  iintro ⟨#Hp, #Ha, #Hhdr, #Hq, #Hcall⟩
  unfold v3rpc.guardedOk2
  iintro %ai !> %R ⟨⟨Hl, Hr⟩, HD, -⟩ HR
  iapply (hin ms s A cid mid ci r q W (alarmReaders s E)) $$ [$Hp $Ha $Hhdr $Hq $Hr $Hcall Hl HD]
  · unfold alarmReaders; iframe; ipureintro; exact hsz
  inext
  iintro %resp %err ⟨⟨Hl, HD⟩, Hr, Hout⟩
  iapply HR
  unfold alarmResult alarmPin
  iframe

/-- The alarm set a request met, at a prefix of the cluster's requested log (`srvReqLogLb_of_rlogLb`, `kvAlarms_eqv`). -/
theorem alarmAt_requested (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (S : AlarmSet) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ alarmAt ρ S ⊢ |={⊤}=>
      ∃ L₀ : List EntryModel, monoListLbOwn ρ.kv.rlog L₀ ∗ ⌜S = kvAlarms ρ.kv.c0 L₀⌝ := by
  iintro ⟨#Hrd, #HS⟩
  ihave #HU := isServerReadM_kvInvs ρ.kv.au s E ρ.rd $$ Hrd
  ihave #H' := srvKVInvsM_true s E ρ.rd $$ HU
  iunfold srvKVInvs at H'
  icases H' with ⟨#Hkv, -, #Hrl, -⟩
  iunfold alarmAt at HS
  icases HS with ⟨%A, %hS, #HA⟩
  imod (srvReqLogLb_of_rlogLb ρ.raft ⊤ (fun _ _ => CoPset.mem_full) A) $$ Hrl HA with ⟨%L₀, #HL0, %Heqv⟩
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L', HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L'; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iexists L₀
  isplitr
  · rw [Hok.2.2.2.2.2.2.1]; iunfold srvReqLogLb at HL0; iexact HL0
  ipureintro
  rw [hS]
  exact kvAlarms_eqv ρ.raft ρ.kv.c0 A L₀ Heqv Hok.2.2.2.1

theorem alarmHandler_of_registered [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.Alarm.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.Alarm.spec (GF := GF))
    (hRR : EtcdServer.raftRequest.spec (GF := GF))
    (s p : Loc) (C : v3rpc.GrpcCfg GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s C.E ρ ∗ isServerReadM ρ.kv.au s C.E ρ.rd ∗
      □ (|==> idCred ρ.ids 1) ∗ maintenanceAt s C p ⊢ alarmHandler ρ.kv s C.A C.E p := by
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
  iunfold grpcSpecAt at Hpre
  icases Hpre with ⟨%md, #Hmd, Hspec⟩
  iunfold alarmWireSpec, maintSpecMd, etcdAlarmSpecT at Hspec
  icases Hspec with ⟨⟨%hq, #Hds, Hpost⟩, #Hdeny⟩
  isimp only [pbAlarmRequest] at Hq
  icases Hq with ⟨#Hq, -⟩
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  imod (authPubLbM_zero (GF := GF) C.E.authMode) with #Hlb
  ihave #Hdz : disarmPropOk ρ.kv (irrAlarm (alarmModelOf q)) $$ []
  · icases Hds with (%hna | #Hds)
    · iapply disarmPropOk_alarm ρ.kv (alarmModelOf q) hna
    · unfold disarmPropOk; iright; iexact Hds
  ihave #Hraft := alarmRaft hRR s C.E ρ C.A (alarmModelOf q) hq.2 ci cd (auth.mdTokenOf md) $$
    [$Hp $Hreq $Hid $Hctx $Hrc $Htok $Hdz]
  ihave #Hguard := alarmGuarded hin C.A C.E ms s cid mid ci r q (alarmReqSize_lt q hq.1) (alarmAt ρ) $$ [$Hp $Halarmer $Hhdr $Hq $Hraft]
  ihave #Hact := v3rpc.alarmActionOk_of_decoded r q $$ Hq
  iapply wp_fupd
  iapply (hauth p ms aa s C.E ci cd (auth.mdTokenOf md) true r q.action
    (alarmPin s C.A) (alarmResult s C.A (alarmModelOf q) (alarmAt ρ)) 0) $$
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
    icases Hout with (⟨%he, %c, %S, #Hc, %hc, #HS⟩ | ⟨%he, #Hsafe⟩)
    · subst err
      imod alarmAt_requested s C.E ρ S $$ [$Hread $HS] with ⟨%L₀, #HL₀, %hL₀⟩
      subst S
      imodintro
      ihave #Hsafe := go_etcd_io.etcd.cache.v3.srvErrOk_nil (GF := GF)
      ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      ihave #HSo := srvOutOk_other (pbAlarmResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold alarmSlot
      iframe Hpin HD Herr HSo
      iintro -; simp only [pbAlarmResponse]
      iexists c
      iframe Hc
      iapply Hpost $$ %c %L₀ HL₀
      ipureintro; exact hc
    · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
      imodintro
      ihave #HSo := srvOutOk_other (pbAlarmResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) resp _ $$ Hsafe
      iapply HR
      unfold alarmSlot
      iframe Hpin HD Herr HSo
      iintro %h; exact (he.2 h).elim
  · ihave Herr := handlerErrOut_allSrv (GF := GF) Ψ _ $$ Hdeny Hsafe
    imodintro
    ihave #HSo := srvOutOk_other (pbAlarmResponse (GF := GF)).ty
      (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) resp _ $$ Hsafe
    iapply HR
    unfold alarmSlot
    iframe Hpin HD Herr HSo
    iintro %h; exact (he.2 h).elim

end Perennial.EtcdGrove.CorruptionCheck

end
