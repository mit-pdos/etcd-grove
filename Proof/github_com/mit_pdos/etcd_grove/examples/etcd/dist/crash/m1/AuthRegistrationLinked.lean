/- Assemble the authenticated gRPC table at the member's current process.
   Replies use the original client address and its stable authorization history. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeLeaseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeAdminLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthWatchEntLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.MainServe
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__BcryptCost
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Net authon go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [ExtSemantics netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- **The server `v3rpc.Server` built serves the auth-on table**, whatever it is to be served on (`LP`, passed on; real start-up P11, 2026-12-25). The server's
goroutine rights (`srvGoRes`) come back. -/
theorem Serve_dist.servesOn_registeredOn [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF) (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (γn : NetNames GF)
    (gs : Loc) (LP : List GoString → IProp GF) (cid mid' : w64) (R : v3rpc.WSrv GF) (γa : auth.AuthNames)
    (hau : ρ.kv.au = true) (hM : E.authMode = .on γa)
    (hk : kvCongr ρ.rd.kv Γ.kv) (hh : ρ.rd.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets) (hlp : leasePeersOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗
      server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ srvAuthStoreOn s E.authMode E.RD ∗
      stableHist (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa ∗
      □ (srvTLSId s -∗ False) ∗ R1Upd γa Γ.cl ∗
      etcdstart.srvPeerCtl γn s mid ∗
      etcdstart.grpcUpMOn ρ.kv.au s E ρ ρ.rd none gs LP cid mid' R extra ⊢ |={⊤}=>
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ LP svcs ∗ srvGoRes s ∗ ⌜grpcSrvNodup c⌝ ∗ registrationAt extra s E ρ none c ∗
      grpcServes (etcdSvcOn (GF := GF) Γ mid) c.ics c.sics c.regs c.sregs := by
  have Hrb48 : receiptBound GF ≤ 2 ^ 48 := ReceiptBoundLe.le (GF := GF) (2 ^ 48)
  have Hrb62 : receiptBound GF ≤ 2 ^ 62 :=
    Nat.le_trans Hrb48 (Nat.pow_le_pow_right (by decide) (by decide))
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  have HT : threadBound GF ≤ 2 ^ 30 - 1 := by omega
  have Htbr : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; omega
  iintro ⟨#Pv3, #Psrv, #HreqM, #HrdM, #HaLb, #Hrp, #Hrev, #Hsf, #Hlr, #Hstore, #Hhist, #Hlive,
    #Htls, #Hupd, Hpc, Hup⟩
  ihave #Hmem : memberWV (srvTLSId s) (memberView Γ γa) mid $$ []
  · iunfold memberWV; simp only [memberView]; iframe Htls Hupd
  icases Hup with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC, #Hcfg,
    Hgsn, #Hq, #Hkvs, #Has, #Hws, #Hil, #Him, #Hiu, #Hnr, #HilNR, #HimNR, #Hims, #His, -, -, Hgo, Hlis, #Hlu, -, %ql0, %pc0, %pm0, %Hregs0, Hextra⟩
  obtain ⟨hA, hE, Hkv, Hauth, Hwreg, hRs, hRE, hRw, -, hRm, hnd, hn⟩ := HC
  -- the member id: the peer control's and the configuration's
  iunfold etcdstart.srvPeerCtl at Hpc
  icases Hpc with ⟨%τ, #Hnm, -⟩
  iunfold srvNetMember at Hnm
  icases Hnm with ⟨⟨%γd, #Hproc⟩, -⟩
  iunfold srvProcOk at Hproc
  icases Hproc with ⟨%l, %c, %st, %γ, -, -, #Hmid, -⟩
  ihave #Hcfg' := Hcfg
  iunfold v3rpc.grpcCfgOk at Hcfg'
  icases Hcfg' with ⟨-, -, -, -, -, -, -, -, -, #HmidC, -⟩
  ihave %hmid := typedPointsto_agree_wand _ _ _ _ _ $$ HmidC Hmid
  iunfold etcdstart.grpcLeaseUp at Hlu
  icases Hlu with ⟨%ql, %pl, %lcid, %lmid, %Hlease, #Hql, #Hpl⟩
  iunfold srvAuthStoreOn at Hstore
  icases Hstore with ⟨%stl, %cost, #Hast, #Hc, #Hauthn⟩
  ihave #Hbc := etcd_auth.bcryptCostOk_of_field auth.authStore.BcryptCost.wp_proof stl cost $$ Hc
  ihave #HrdT : isServerReadM true s E ρ.rd $$ []
  · rw [← hau]; iexact HrdM
  ihave #HreqT : isServerReqM true s E ρ $$ []
  · rw [← hau]; iexact HreqM
  ihave #⟨Hraft, -, -⟩ := isServerReadM_tie s E ρ.rd $$ HrdT
  ihave #Hpin : kvWlIsM ρ.kv.au ρ.kv none $$ []
  · rw [hau]; iunfold kvWlIsM; ipureintro; rfl
  ihave #Hread : readMember (srvTLSId s) s E ρ.rd Γ mid γa $$ []
  · iunfold readMember; iframe Hhist Hlive Hmem HrdM
  imod readBridge_of_live s E ρ.rd γa (Γ.au mid) Γ.kv hM hk hr hau $$ [$Hhist $Hlive $HrdM] with #Hbridge
  ihave #HNR : iprop(□ (|==> idCred ρ.ids 1)) $$ []
  · iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb48
  ihave #Hleft := Hil $$ %v3rpc.learnerReqOk
  ihave #Hmiddle := Him $$ %v3rpc.learnerReqOk
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid' C.n $$ Hkvs
  ihave #HkvRuns := authKVRuns_of_server p q s E ρ ρ.rd none cid mid C.n mid' il im iu
      hau rfl rfl HL Hrb62 Γ γa hM hk hh hr $$ []
  · iframe #
    isplitr
    · ipureintro; rw [hM]; simp
    rw [← hA]
    iexact Hkva
  ihave #HleaseRuns := authLeaseRuns_of_server ql pl s C.A lcid lmid E ρ il im iu γa Γ mid
      hk hh hr hM HL hau (by rw [hA]; rfl) HT Hrb62 hlp $$ []
  · iframe #
  ihave #Hadmin : memberAdmV (srvTLSId s) ρ (memberView Γ γa) mid $$ []
  · iunfold memberAdmV; simp only [memberView]; iframe Htls Hupd Hraft
  ihave #HadminRuns := authAdminRuns_of_server pa s E ρ ρ.rd mid il im iu
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.authStore.ty, #stl⟩ γa hM HL Γ hk hh hr hc hk hh hr $$ []
  · iframe #
  ihave %hws := etcdstart.kv_wsIface_of_cfg s E cfg C $$ [$Hsf $Hcfg]
  imodintro
  iexists ⟨[il, im, iu], [ims, is], regs, sregs⟩, svcs
  iframe Hgsn Hlis Hgo
  isplitr
  · ipureintro; exact hnd
  isplitl [Hextra]
  · iunfold registrationAt
    iexists C, q, pw, ql0, pc0, pa, pm0, il, im, iu
    isplitr
    · ipureintro; exact ⟨hA, hE, Hregs0, rfl⟩
    iframe Hil Him Hiu Hextra
    iexists ims, is
    isplitr
    · ipureintro; rfl
    iframe Hims His
  iapply authTable_served Γ mid q ql pa [il, im, iu] [ims, is] regs sregs Hkv Hlease Hauth hnd
  iframe HkvRuns HleaseRuns HadminRuns
  iintro !>
  iapply watchEnt_live Γ mid γa pw R ρ.rd [il, im, iu] ims is regs sregs
    (by rw [hRE]; exact hM) (hRm.trans hmid) hau (by rw [hRE, hRw]; exact hws) hk Hwreg hnd Htbr HL Hms Hrb62
  rw [hRs, hRE]
  iframe #

/-- `servesOn_registeredOn` on `etcdstart.Serve`'s own listener. -/
theorem Serve_dist.servesOnAt [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF) (γa : auth.AuthNames)
    (hau : ρ.kv.au = true) (hM : E.authMode = .on γa)
    (hk : kvCongr ρ.rd.kv Γ.kv) (hh : ρ.rd.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets) (hlp : leasePeersOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗
      server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ srvAuthStoreOn s E.authMode E.RD ∗
      stableHist (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa ∗
      □ (srvTLSId s -∗ False) ∗ R1Upd γa Γ.cl ∗
      etcdstart.srvPeerCtl γn s mid ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd none gs lis a cid mid' R ⊢ |={⊤}=>
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      grpcServes (etcdSvcOn (GF := GF) Γ mid) c.ics c.sics c.regs c.sregs := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13, #H14, Hpc, Hup⟩
  iunfold etcdstart.grpcUpMAt at Hup
  imod Serve_dist.servesOn_registeredOn (fun _ _ _ => iprop(True)) s ρ E cfg mid Γ γn gs (fun _ => netListenerOpen lis a) cid mid' R γa hau hM hk hh hr hc HL Hms hlp
    $$ [Hpc Hup] with ⟨%c, %svcs, Hnew, Hlis, -, %Hnd, -, Hsv⟩
  · iframe Hpc Hup; iframe #
  imodintro
  iexists c, svcs
  iframe Hnew Hlis Hsv
  ipureintro; exact Hnd

end Perennial.EtcdGrove.etcd_dist
