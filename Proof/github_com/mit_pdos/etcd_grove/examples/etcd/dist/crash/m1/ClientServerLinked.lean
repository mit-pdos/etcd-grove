/-
**A deployment's member as the server that `embed`'s `serve` serves its clients from** (real start-up P11, 2026-12-25; Lean-first, no Rocq counterpart).

* `Serve_dist.clientRes au Γ mid γn s C`: what the member gives, once it is ready, to have its services served: the `U` of
  `embed.clientServer.law`.
* `clientMember_of_memberUp`: a started member gives `embed.clientMember` at this `U`, and the thread's token of level 1 beside it. This is also the
  proof that the premises of `embed.clientServer.law` hold together: they are what `serve` gets from it at a receive from `ReadyNotify`.
* `clientServer_law_holds`: `embed.clientServer.law` at this `U`, for the deployment's table, in each auth setting and lease mode, over
  **one hypothesis**, `v3rpc.Server`'s contract for the options that `serveClients` passes. The branch has no proof of it: `grpc.NewServer.spec` does
  not take `KeepaliveParams` (`notes/specs-only/ledger.md`, the keepalive entry of 2026-12-25).

Linking tier: `Serve_dist.servesOn_registeredOn` and `servesOff_registeredOn` are linked results.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintServeMemberLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LockElectionServices
public import Proof.go_etcd_io.etcd.server.v3.embed.ServeParts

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
variable [_root_.Perennial.net.Assumptions]
variable [embed_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **What a ready member gives to have its services served** at the gRPC configuration `C`: the server's views, its links to what the clients have
seen (`serveLink`), and the slots and tokens that the server's handlers start from. -/
def Serve_dist.clientRes (au : Bool) (Γ : DistView) (mid : w64) (γn : NetNames GF) (s : Loc) (C : v3rpc.GrpcCfg GF) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (ρ : ReqNames) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γa : auth.AuthNames),
    ⌜server.kvServeCongr au ρ Γ ∧ ρ.kv.au = au ∧ E.authMode = .on γa ∧
      C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd none (W64 0) [] .none 0 none ∧ C.E = E ∧ C.n = W64 128⌝ ∗
    srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
    serveLink au none Γ mid E ∗ (bif au then iprop(srvAuthStoreOn s E.authMode E.RD ∗ server.memberRegistry E ρ.rd.raft) else iprop(True)) ∗
    kvWlIsM au Γ.kv none ∗ srvServeFacts s E cfg ∗ srvBemuReader s ∗ etcdstart.memberReadSlots s ρ.rd ∗ etcdstart.srvPeerCtl γn s mid ∗
    server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
    srvWgReader s ∗ levelTok 0)

/-- **What the clients have seen is in the serving store** once the member has applied the log `high` that earlier generations published. -/
theorem serveLink_of_publish (au : Bool) (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF) (Γ : DistView) (mid : w64) (high : List EntryModel)
    (γa : auth.AuthNames) (hcg : kvCongr ρ.rd.kv Γ.kv) (hau : ρ.kv.au = au) (hM : E.authMode = .on γa) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ readyPublished E ρ high ∗ server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ startBoth au none Γ mid high ∗ notCrashed ⊢
      |={⊤}=> notCrashed ∗ serveLink au none Γ mid E := by
  iintro ⟨#Hrd, #Hpub, #Hlr, Hstart, Hnc⟩
  iunfold startBoth at Hstart
  icases Hstart with ⟨%A, %L, %B, %hp, Ha, Hl, -⟩
  ihave #Hpl := readyPublished_weaken E ρ hp.2.1 $$ Hpub
  imod lease_live_of_publish s ρ E Γ mid L hcg $$ [$Hrd $Hpl $Hl $Hlr $Hnc] with ⟨Hnc, #Hlease⟩
  ihave Hal : iprop(|={⊤}=> notCrashed ∗ (bif au then serveAuthLink Γ mid E else iprop(True))) $$ [Ha Hnc]
  · cases au <;> simp only [startAuthLink, Bool.cond_true, Bool.cond_false]
    · imodintro; iframe Hnc
    icases Ha with ⟨#Hstable, Ha⟩
    ihave #Hpa := readyPublished_weaken E ρ hp.1 $$ Hpub
    imod live_of_publish s ρ E Γ mid A γa hcg hau hM $$ [$Hrd $Hpa $Ha $Hnc] with ⟨Hnc, #Hlive⟩
    imodintro; iframe Hnc
    iunfold serveAuthLink; iexists γa; iframe Hstable Hlive; ipureintro; exact hM
  imod Hal with ⟨Hnc, Hal⟩
  imodintro; iframe Hnc
  simp only [serveLink, serveKvLink]
  iframe Hal Hlease

/-- **A started member is a server that `serve` can serve** (see the file header). The thread's token of level 1 is given beside it. -/
theorem clientMember_of_memberUp (au K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (lm : lease.Mode) (γl : GName) (Γ : DistView) (high : List EntryModel) (hcg : server.kvServeCongr au ρ Γ) (hlm : Γ.kv.lm = lm)
    (df : Option (Loc → apply.AEnv GF → IProp GF)) (wt : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ v3rpc.eofVar ∗ zapLoggerOk lg ∗
      server.memberUpAt au K s ρ E₀ lg γn mid lm γl false high (df := df) (pub := server.needPub lm none) (wt := wt) ∗
      srvReadyBoot s ρ ∗ startBoth au none Γ mid high ∗ kvWlIsM au Γ.kv none ⊢
    levelTok 1 ∗ embed.clientMember (Serve_dist.clientRes au Γ mid γn) s := by
  have hlt := threadBound_gt (GF := GF)
  haveI hper : ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames), Persistent (PROP := IProp GF)
      (bif au then iprop(srvAuthStoreOn s E.authMode E.RD ∗ server.memberRegistry E ρ.rd.raft) else iprop(True)) := by
    intro s E ρ; cases au <;> simp only [Bool.cond_true, Bool.cond_false] <;> infer_instance
  iintro ⟨#Pv3, #Psrv, #Heof, #Hzlg, Hup, #Hboot, Hstart, #Hpin⟩
  iunfold server.memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, -, #Hrs, -, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, #Hsf, Hbemu, Hpc, #Hlrd, -, Hcca⟩
  obtain ⟨-, hau, ⟨γa, hM⟩, hlg, hto, hwpi, -, hmto⟩ := HE
  subst hlg
  have hany : E.authMode ≠ .any := by rw [hM]; intro h; cases h
  ihave #Hcc : srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false $$ [Hcca]
  · cases df with
    | none => iexact Hcca
    | some D => icases Hcca with ⟨-, #H⟩; iexact H
  iclear Hcca
  -- the thread's tokens
  iunfold srvGoRes at Hgo
  icases Hgo with ⟨Hwg, Ht⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Ht with ⟨Ht0, Ht⟩
  icases (threadTokFrom_succ (GF := GF) 1 hlt).1 $$ Ht with ⟨Ht1, -⟩
  iframe Ht1
  -- what `serve` reads from the start
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%v, #Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hstopping, #Hstopc, -, -, -, -, #Hst, -⟩
  iunfold srvStatusRO at Hst
  icases Hst with ⟨⟨%cfg', #Hcfg'⟩, -⟩
  ihave %hgw : ⌜cfg'.EnableGRPCGateway' = false⌝ $$ []
  · ihave #Hg := srvServeFacts_gateway s E cfg $$ Hsf
    have hgwf : AccessStrict (PROP := IProp GF) _ _ _ _ :=
      go_etcd_io.etcd.server.v3.config.ServerConfig.ServerConfig_access_load_EnableGRPCGateway (srvCfgAddr s) cfg' DFrac.discard
    icases hgwf.access_strict $$ Hcfg' with ⟨#Hg', -⟩
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ Hg' Hg
    ipureintro; rw [h]; exact hto.2.2
  -- what a receive from `ReadyNotify` gives
  ihave ⟨%P, #Hready, Hnext⟩ : iprop(∃ P : IProp GF, srvReadyRecvAt s P ∗ (P -∗ notCrashed ={⊤}=∗ notCrashed ∗ srvAuthLb s E ∗ serveLink au none Γ mid E ∗
      (bif au then iprop(srvAuthStoreOn s E.authMode E.RD ∗ server.memberRegistry E ρ.rd.raft) else iprop(True)))) $$ [Hauth Hstart]
  · by_cases hq : au = false ∧ server.needPub lm none = false
    · obtain ⟨rfl, hq⟩ := hq
      iunfold srvReadyBoot at Hboot
      icases Hboot with ⟨%P, #Hr, -⟩
      iexists P
      iframe Hr
      iintro - Hnc
      imodintro
      iframe Hnc
      simp only [hq, Bool.cond_false]
      iframe Hauth
      have hn : Γ.kv.lm = .none := hlm.trans (needPub_false hq).2
      simp only [serveLink, serveLeaseLink, serveKvLink, hn, ↓reduceIte, Bool.cond_false]
      isplitl
      · isplitl
        · itrivial
        isplitl <;> itrivial
      itrivial
    iexists readyPublished E ρ high
    ihave ⟨#Hr, #Hlb, #Hst⟩ : iprop(srvReadyRecvAt s (readyPublished E ρ high) ∗ srvAuthLb s E ∗
        (bif au then iprop(srvAuthStoreOn s E.authMode E.RD ∗ server.memberRegistry E ρ.rd.raft) else iprop(True))) $$ [Hauth]
    · cases au <;> simp only [Bool.cond_true, Bool.cond_false]
      · have hp : server.needPub lm none = true := by
          cases h : server.needPub lm none
          · exact (hq ⟨rfl, h⟩).elim
          · rfl
        rw [hp, Bool.cond_true]
        icases Hauth with ⟨H1, H2⟩; iframe H1 H2
      · icases Hauth with ⟨H1, H2, H3, -, H5⟩; iframe H1 H2 H3 H5
    iframe Hr
    iintro #Hpub Hnc
    ihave #Hlr : server.memberLeaseReady s E ρ.rd Γ.kv.lm $$ []
    · rw [hlm]; iexact Hlrd
    imod serveLink_of_publish au s ρ E Γ mid high γa hcg.basic hau hM $$ [$Hrd $Hpub $Hlr $Hstart $Hnc] with ⟨Hnc, Hlink⟩
    imodintro
    iframe Hnc Hlink Hlb Hst
  iunfold embed.clientMember
  iexists v.stopping, cfg', P
  simp only [named]
  iframe Hstopping Hstopc Hcfg' Hready
  isplitr
  · ipureintro; exact hgw
  iintro HP Hnc
  imod Hnext $$ HP Hnc with ⟨Hnc, #Hlb, Hlink, Hst⟩
  -- the gRPC configuration
  ihave #Hkv := client.raftKV_serverM_law_holds s E { ρ with wait := γw } ρ.rd none (W64 0) [] .none 0 none $$ []
  · iframe #; ipureintro; exact hany
  imod (client.grpcCfgOk_of_startedM_law_holds s E { ρ with wait := γw } ρ.rd cfg [] ρ.kv.au
      (v3rpc.srvKVAnsM ρ.kv.au s E { ρ with wait := γw } ρ.rd none (W64 0) [] .none 0 none)) $$ [Hwb]
    with ⟨%C, #Hgc, %HC⟩
  · iframe Hwb; iframe #
    rw [hto.1]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · ileft; ipureintro; exact hto.2.1
  ihave #Hwp := srvServeFacts_interval s E cfg $$ Hsf
  imodintro
  iframe Hnc
  iexists C, cfg.WatchProgressNotifyInterval'
  iframe Hgc Hwp Hlg
  isplitr
  · ipureintro; simp [hwpi]
  iunfold Serve_dist.clientRes
  iexists E, { ρ with wait := γw }, cfg, γa
  isplitr
  · ipureintro; exact ⟨hcg, hau, hM, HC.1, HC.2.1, HC.2.2.trans hmto⟩
  rw [hlm]
  iframe Hlink Hst Hbemu Hrr Hpc Hwg Ht0
  iframe #

/-- **`v3rpc.Server` at a ready member** (see the file header): the server it returns serves the deployment's table, and still does with the lock and
election services beside its own. -/
theorem clientServer_law_holds [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] (au : Bool) (Γ : DistView) (mid : w64) (γn : NetNames GF)
    (hA : Γ.auth = au) (hlp : leasePeersOk) (hbuq : apply.backendUnderQuota) (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (law_Server : v3rpc.Server.withMaintenanceOpts (GF := GF) (hG := hG) embed.clientOptOk (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True))) :
    embed.clientServer.law (GF := GF) (hG := hG) (etcdSvcW Γ none mid) (Serve_dist.clientRes au Γ mid γn) := by
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  haveI hper : ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames), Persistent (PROP := IProp GF)
      (bif au then iprop(srvAuthStoreOn s E.authMode E.RD ∗ server.memberRegistry E ρ.rd.raft) else iprop(True)) := by
    intro s E ρ; cases au <;> simp only [Bool.cond_true, Bool.cond_false] <;> infer_instance
  intro s C d gsl gvs
  iintro %Φ ⟨#Pv3, #Hgc, #Hd, %hd, Hlg, HU, Ht, #Hgsl, #Hopts⟩ HΦ
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  iunfold Serve_dist.clientRes at HU
  icases HU with ⟨%E, %ρ, %cfg, %γa, %hp, #Hpool, #Hrev, #HreqM, #HrdM, #Hlb, #Hlink, #Hst, #Hpin, #Hsf, Hbemu, Hrr, Hpc, #Hlr, #Hcca, Hwg, Ht0⟩
  obtain ⟨hcg, hau, hM, hCA, hCE, hCn⟩ := hp
  iapply wp_fupd
  wp_apply (law_Server Hms s C d gsl gvs hbuq (by omega)) $$ [Hlg Hbemu Hwg Ht Ht0]
    as %gs ⟨%q, %p, %pw, %pa, %ql, %pl, %pc, %pm, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %cid, %mid', %lcid, %lmid, %R,
      -, Hgsn, %HregsAll, #Has, #Hql, #Hlat, #Hq, #Hkvs, #Hws, %HR, #Hil, #Him, #Hiu, #HiuNR, #HilNR, #HimNR, #Hims, #His, Hlg,
      Hbemu, Hgo, #Hics, %hsv⟩
  · dsimp only
    iframe Hlg Hbemu; iframe #
    isplitl
    · iunfold srvGoRes
      iframe Hwg
      iapply (threadTok_level0 (GF := GF)).2
      iframe Ht0 Ht
    ipureintro; exact hd
  have Hregs := v3rpc.serverRegsOk_sub HregsAll
  obtain ⟨hRs, hRE, hRw, hRγ, hRm⟩ := HR
  ihave #Hlu : etcdstart.grpcLeaseUp s C.A regs $$ []
  · iunfold etcdstart.grpcLeaseUp
    iexists ql, pl, lcid, lmid
    iframe #
    ipureintro; exact Hregs.2.2.2.1
  ihave Hup : etcdstart.grpcUpMOn ρ.kv.au s E ρ ρ.rd none gs (fun svcs => iprop(⌜svcs = v3rpc.serverSvcs⌝)) cid mid' R $$ [Hgsn Hlg Hbemu Hgo]
  · iexists C, q, p, pw, pa, il, im, iu, ims, is, svcs, regs, sregs
    ihave Hregistered : iprop(∃ (ql pc pm : Loc), ⌜v3rpc.serverRegsOk q pw ql pc pa pm regs sregs⌝ ∗ True) $$ []
    · iexists ql, pc, pm; ipureintro; exact ⟨HregsAll, trivial⟩
    iframe Hregistered Hgsn Hlg Hbemu Hgo; iframe #
    ipureintro
    exact ⟨⟨hCA, hCE, Hregs.1, Hregs.2.2.1, Hregs.2.1, hRs, by rw [hRE, hCE], hRw, hRγ, hRm, Hregs.2.2.2.2.2, hCn⟩, hsv⟩
  -- the entries served
  ihave Hsrv : iprop(|={⊤}=> ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ ⌜svcs = v3rpc.serverSvcs⌝ ∗ srvGoRes s ∗
      registrationAt (fun _ _ _ => iprop(True)) s E ρ none c ∗
      grpcServes (etcdSvcW (GF := GF) Γ none mid) c.ics c.sics c.regs c.sregs) $$ [Hup Hrr Hpc]
  · cases au with
    | true =>
      obtain ⟨hkv, hh, hai, hr, hc, hcl⟩ := hcg
      simp only [Bool.cond_true, serveLink, serveAuthLink]
      icases Hst with ⟨Hstore, Hreg⟩
      icases Hlink with ⟨⟨%γa', %hM', Hhist, Hlive⟩, -, -⟩
      obtain rfl : γa = γa' := by rw [hM] at hM'; cases hM'; rfl
      iunfold server.memberRegistry at Hreg
      ihave #Hregistry := Hreg $$ %γa %hM
      ihave #Hupd := tokRegistry_R1Upd ρ.rd.raft γa Γ.cl hai hcl $$ Hregistry
      ihave #Htls : iprop(□ (srvTLSId s -∗ False)) $$ []
      · iintro !> Htls
        iapply srvTLSId_false s $$ [$Htls $Hcca]
      imod Serve_dist.servesOn_registeredOn (fun _ _ _ => iprop(True)) s ρ E cfg mid Γ γn gs _ cid mid' R γa hau hM hkv hh hr.symm hc HL Hms hlp
        $$ [Hpc Hup] with ⟨%c, %svcs', Hnew, Hs, Hgo, -, Hreg', Hsv⟩
      · iframe Hpc Hup; iframe #
      imodintro
      iexists c, svcs'
      iframe Hnew Hs Hgo Hreg'
      have hs : etcdSvcW (GF := GF) Γ none mid = etcdSvcOn Γ mid := by
        funext name; simp [etcdSvcW, hA]
      rw [hs]; iexact Hsv
    | false =>
      have hkv : kvCongr ρ.rd.kv Γ.kv := hcg
      simp only [Bool.cond_false, serveLink]
      icases Hlink with ⟨-, Hlease, -⟩
      ihave Hpc := etcdstart.srvPeerCtl_procOk γn s mid $$ Hpc
      ihave #Hpin' : kvWlIs ρ.kv none $$ []
      · rw [show kvWlIs (GF := GF) ρ.kv none = kvWlIs Γ.kv none from kvWlIs_congr hkv.wlg none, ← kvWlIsM_false]; iexact Hpin
      imod Serve_dist.servesOff_registeredOn Serve_dist.kvNRim_law_of Hms (fun _ _ _ => iprop(True)) s ρ E cfg mid Γ none γn gs _ cid mid' R hA hau hkv HL
          _ (leaseEntriesAtMember s E ρ Γ mid hkv hau hlp HL) (kaReadyAt_memberLeaseReady s E ρ Γ mid)
        $$ [Hrr Hpc Hup] with ⟨%c, %svcs', Hnew, Hs, Hgo, -, Hreg', Hsv, -⟩
      · iframe Hrr Hpc Hup; iframe #
      imodintro
      iexists c, svcs'
      iframe Hnew Hs Hgo Hreg' Hsv
  imod Hsrv with ⟨%c, %svcs', Hnew, %hs', Hgo, Hreg, #Hsv⟩
  subst hs'
  imodintro
  iapply HΦ
  iexists c.ics, c.sics, c.regs, c.sregs
  iframe Hnew
  iunfold srvGoRes at Hgo
  icases Hgo with ⟨-, Ht⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Ht with ⟨-, Ht⟩
  iframe Ht
  iunfold registrationAt at Hreg
  icases Hreg with ⟨%C', %q', %pw', %ql', %pc', %pa', %pm', %il', %im', %iu', %hreg, -⟩
  iunfold embed.servesBeside
  iintro !> %el %lk
  isplitr
  · ipureintro; exact lockElection_nodup q' pw' ql' pc' pa' pm' el lk c.regs c.sregs hreg.2.2.1
  iapply grpcServes_lockElection Γ none mid el lk c.ics c.sics c.regs c.sregs $$ Hsv

end Perennial.EtcdGrove.etcd_dist
end
