/- The Watch service entry of a restarted server, using the linked handler
and its actual stream interceptors. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthWatchBridge
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The Watch entry, given the member's stream conversion** (#98 srvd-on2, 2026-12-19): `watchEnt_live`'s proof with
its bridge abstracted to a persistent `P` converting the stream run (`hW`); the no-crash member
(`ServeOnNCLinked.lean`) has it from `memberWV` alone (`watchRun_NC`). -/
theorem watchEnt_of_conv [HasExt reflectExt] (Γ : DistView) (mid : w64) (γa : auth.AuthNames) (pw : Loc)
    (R : v3rpc.WSrv GF) (r : ReadNames) (ics : List GoFunc) (ims is : GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (hM : R.E.authMode = .on γa) (hmid : R.mid = mid) (hau : r.kv.au = true)
    (hkv : R.E.kv = v3rpc.wsIface R.wsl) (hk : kvCongr r.kv Γ.kv)
    (Hsreg : v3rpc.watchSReg pw ∈ sregs) (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HL : srvLevels (GF := GF))
    (Hms : v3rpc.ServerMethodSets) (hrb : receiptBound GF ≤ 2 ^ 62)
    (P : IProp GF) [Persistent P]
    (hW : ∀ (mh : val) (srv : GoInterface) (sics : List GoFunc),
      P ∗ watchSrvAtVOn (memberView Γ γa) mid R (etcdstart.srvWOf R.E r true) ∗
        grpcStreamRunOk (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) mh srv sics
          (v3rpc.watchUp R) (fun md => v3rpc.watchSpec R (etcdstart.srvWOf R.E r true) (auth.mdTokenOf md)) ⊢
      grpcStreamRunOk (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) mh srv sics
        (watchUpVOn Γ mid) (watchSendSpec Γ mid)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isServerReadM r.kv.au R.s R.E r ∗ v3rpc.isWatchServer pw R ∗ srvStreamInterceptorOk ims iprop(True) ∗
        srvStreamInterceptorWOk is (levelTok 0) ∗ srvRevokeBuilt R.s R.E ∗ srvRunPool R.s R.E r ∗ P ⊢
      grpcServesEnt ics [ims, is] regs sregs go!"/etcdserverpb.Watch/Watch"
        (.stream ⟨watchReqWire, watchRespWire, watchUpVOn Γ mid, etcdWatchDnVOn Γ mid,
          etcdWatchSpecVOn Γ mid⟩) := by
  rw [hau]
  iintro ⟨#Pv3, #Hrd, #Hws, #Hims, #His, #Hrev, #Hrp, #HP⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  have Hp := mvcc.api.mvccApi_persistent_law_holds (GF := GF)
  have Hr := mvcc.api.mvccApi_mvccState_reachable_law_holds (GF := GF)
  let W := etcdstart.srvWOf R.E r true
  haveI := v3rpc.srvWOk_persistent Hp W R.wsl v3rpc.wsN
  ihave #HWok := etcdstart.srvWOk_of_readOn Hp Hr R.s R.E r R.wsl hkv hrb $$ Hrd
  ihave #Hsat := watchSrvAtVOn_of_member (memberView Γ γa) mid R.s pw R.E r R hmid rfl hM hk hrb $$ [Hrd Hws]
  · iframe Hrd Hws
  ihave #Hwr := v3rpc.etcd_watch_served_chain pw R W ims is r rfl Htb HL Hms.watch_impl $$ []
  · iframe #
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hwr
  icases Hst with ⟨#Hrun, -⟩
  unfold grpcServesEnt grpcServesEntOf
  isplitr
  · ipureintro
    intro h
    have hw : (v3rpc.watchSReg pw).1 ∈ sregs.map Prod.fst := List.mem_map_of_mem Hsreg
    rw [List.map_append] at Hnd
    exact (List.nodup_append.mp Hnd).2.2 _ h _ hw rfl
  iintro %mh %srv %Hmem
  have Hs' : (go!"/etcdserverpb.Watch/Watch", functions go_etcd_io.etcd.api.v3.etcdserverpb._Watch_Watch_Handler [],
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #pw) ∈ sregs := Hsreg
  obtain ⟨hmh, hsrv⟩ := grpc_sregs_unique regs sregs _ _ _ _ _ Hnd Hmem Hs'
  subst hmh hsrv
  iexists v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT, watchUpVOn (GF := GF) Γ mid, etcdWatchDnVOn (GF := GF) Γ mid,
    etcdWatchSpecVOn (GF := GF) Γ mid, watchUpVOn (GF := GF) Γ mid, watchSendSpec (GF := GF) Γ mid,
    etcdWatchDnVOn (GF := GF) Γ mid
  isplitr
  · ipureintro
    exact ⟨v3rpc.pbWatchRequestT_ok, v3rpc.pbWatchResponseT_ok, rfl⟩
  isplitr
  · iintro !> %i %m Hu; iexact Hu
  isplitr
  · iapply watchSendSpec_self
  isplitr
  · iintro !> %md %γ %j %m Hd; iexact Hd
  ihave Hlive := hW #(v3rpc.watchSReg pw).2.1 (v3rpc.watchSReg pw).2.2 [ims, is] $$ []
  · iframe HP Hsat; iExactEq Hrun; rfl
  iExactEq Hlive; rfl

theorem watchEnt_live [HasExt reflectExt] (Γ : DistView) (mid : w64) (γa : auth.AuthNames) (pw : Loc)
    (R : v3rpc.WSrv GF) (r : ReadNames) (ics : List GoFunc) (ims is : GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (hM : R.E.authMode = .on γa) (hmid : R.mid = mid) (hau : r.kv.au = true)
    (hkv : R.E.kv = v3rpc.wsIface R.wsl) (hk : kvCongr r.kv Γ.kv)
    (Hsreg : v3rpc.watchSReg pw ∈ sregs) (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HL : srvLevels (GF := GF))
    (Hms : v3rpc.ServerMethodSets) (hrb : receiptBound GF ≤ 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isServerReadM r.kv.au R.s R.E r ∗ v3rpc.isWatchServer pw R ∗ srvStreamInterceptorOk ims iprop(True) ∗
        srvStreamInterceptorWOk is (levelTok 0) ∗ srvRevokeBuilt R.s R.E ∗ srvRunPool R.s R.E r ∗
        readBridge γa (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa ∗ R1Upd γa Γ.cl ∗
        □ (srvTLSId R.s -∗ False) ⊢
      grpcServesEnt ics [ims, is] regs sregs go!"/etcdserverpb.Watch/Watch"
        (.stream ⟨watchReqWire, watchRespWire, watchUpVOn Γ mid, etcdWatchDnVOn Γ mid,
          etcdWatchSpecVOn Γ mid⟩) := by
  iintro ⟨#Pv3, #Hrd, #Hws, #Hims, #His, #Hrev, #Hrp, #Hb, #Hl, #Ht, #Hm⟩
  iapply (watchEnt_of_conv Γ mid γa pw R r ics ims is regs sregs hM hmid hau hkv hk Hsreg Hnd Htb HL Hms hrb
    iprop(readBridge γa (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa ∗ R1Upd γa Γ.cl ∗
      □ (srvTLSId R.s -∗ False))
    (fun mh srv sics => by
      iintro ⟨⟨#Hb, #Hl, #Ht, #Hm⟩, #Hsat, Hrun⟩
      iapply (watchRun_live Γ mid γa R _ hM mh srv sics)
      iframe Hb Hl Ht Hm Hsat Hrun))
  iframe Pv3 Hrd Hws Hims His Hrev Hrp
  iframe Hb Hl Ht Hm

end Perennial.EtcdGrove.etcd_dist.authon
