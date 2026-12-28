/- Instantiate the guarded restart adapter at the deployment configuration.
   Keep the selected writer visible in the ticket family. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartAdapterPreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartMemberPreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartWalkRtDefs

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootContractRCQPreH_map {K K' : RestartSeam GF} {R : IProp GF}
    {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {U : BootURLs} {γ : SrvRaft} {id : w64} {N : Nat}
    {dir : w64 → List GoString} {ρo : ReqNames} {k0 : Nat}
    {T T' : ApplyNames → GName → RestartSeam GF}
    (hPb : K.Pb = K'.Pb) (hEb : K.Eb = K'.Eb)
    (hQb : ∀ γA ρw B I h σ Hs idx A D,
      (T γA ρw).Qb B I h σ Hs idx A D ⊢ (T' γA ρw).Qb B I h σ Hs idx A D) :
    bootContractRCQPreH K R cfg U γ id N dir ρo k0 T ⊢
      bootContractRCQPreH K' R cfg U γ id N dir ρo k0 T' := by
  unfold bootContractRCQPreH
  rw [hPb, hEb]
  iintro #H !> %ρ %γil %γs %Ir %hN %Φ !> Hpre HΦ
  iapply H $$ %ρ %γil %γs %Ir %hN Hpre
  inext
  iintro %b %err ⟨HR, Htok, Ho⟩
  iapply HΦ
  iframe HR Htok
  icases Ho with (He | ⟨%he, %γB, %i0, %h, %σ, %Hs, %i, %A, %D, %mb, %u, %Hk, %γA,
    %gBoot, %tag, %ρw, Hpk, HA0, Hmvi, Hpair, Hconf, HcrW, HsealI, Hseal0I, Hb, HpreHk, HQb⟩)
  · ileft; iexact He
  iright
  isplitr
  · ipureintro; exact he
  iexists γB, i0, h, σ, Hs, i, A, D, mb, u, Hk, γA, gBoot, tag, ρw
  iframe Hpk HA0 Hmvi Hpair Hconf HcrW HsealI Hseal0I Hb HpreHk
  iapply hQb γA ρw γB i0 h σ Hs i A D $$ HQb

/-- `bootContractRCQPreH_map` for any predicate of the error (p2-su-err). -/
theorem bootContractRCQPreHErr_map (Er : GoInterface → IProp GF) {K K' : RestartSeam GF} {R : IProp GF}
    {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {γ : SrvRaft} {id : w64} {N : Nat}
    {dir : w64 → List GoString} {ρo : ReqNames} {k0 : Nat}
    {T T' : ApplyNames → GName → RestartSeam GF}
    (hPb : K.Pb = K'.Pb) (hEb : K.Eb = K'.Eb)
    (hQb : ∀ γA ρw B I h σ Hs idx A D,
      (T γA ρw).Qb B I h σ Hs idx A D ⊢ (T' γA ρw).Qb B I h σ Hs idx A D) :
    bootContractRCQPreHErr Er K R cfg γ id N dir ρo k0 T ⊢
      bootContractRCQPreHErr Er K' R cfg γ id N dir ρo k0 T' := by
  unfold bootContractRCQPreHErr
  rw [hPb, hEb]
  iintro #H !> %ρ %γil %γs %Ir %hN %Φ !> Hpre HΦ
  iapply H $$ %ρ %γil %γs %Ir %hN Hpre
  inext
  iintro %b %err ⟨HR, Htok, Ho⟩
  iapply HΦ
  iframe HR Htok
  icases Ho with (He | ⟨%he, %γB, %i0, %h, %σ, %Hs, %i, %A, %D, %mb, %u, %Hk, %γA,
    %gBoot, %tag, %ρw, Hpk, HA0, Hmvi, Hpair, Hconf, HcrW, HsealI, Hseal0I, Hb, HpreHk, HQb⟩)
  · ileft; iexact He
  iright
  isplitr
  · ipureintro; exact he
  iexists γB, i0, h, σ, Hs, i, A, D, mb, u, Hk, γA, gBoot, tag, ρw
  iframe Hpk HA0 Hmvi Hpair Hconf HcrW HsealI Hseal0I Hb HpreHk
  iapply hQb γA ρw γB i0 h σ Hs i A D $$ HQb

theorem bootContractRCQPreH_congr {K K' : RestartSeam GF} {R : IProp GF}
    {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {U : BootURLs} {γ : SrvRaft} {id : w64} {N : Nat}
    {dir : w64 → List GoString} {ρo : ReqNames} {k0 : Nat}
    {T T' : ApplyNames → GName → RestartSeam GF}
    (hPb : K.Pb = K'.Pb) (hEb : K.Eb = K'.Eb)
    (hQb : ∀ γA ρw, (T γA ρw).Qb = (T' γA ρw).Qb) :
    bootContractRCQPreH K R cfg U γ id N dir ρo k0 T =
      bootContractRCQPreH K' R cfg U γ id N dir ρo k0 T' := by
  unfold bootContractRCQPreH
  rw [hPb, hEb]
  simp only [hQb]

end

section law4SelRt

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **What a restart's `bootstrap` needs of the configuration**: `restartWalkCfg` without the initial cluster, its token and the
URLs, which it does not read (p2-su-mlaw). -/
def restartCfgOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.UnsafeNoFsync' = false ∧
    cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ cfg.DataDir'.length < 2 ^ 60

theorem restartWalkCfg.ok {γ : SrvRaft} {id : w64} {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {U : BootURLs}
    (h : restartWalkCfg γ id cfg U) : restartCfgOk cfg := h.2.2.2

/-- `restartWalk_deploymentPreH` for any predicate of the error (p2-su-err). -/
theorem restartWalk_deploymentPreHErr (Ew : GoInterface → IProp etcdDistGF) [hPE : ∀ e, Persistent (Ew e)] (Er : GoInterface → IProp etcdDistGF) (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) [HasExt reflectExt]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (R : ImgR etcdDistGF) (W : RestartWI etcdDistGF) (DM : GooseLocalGS etcdDistGF → RestartDM etcdDistGF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp etcdDistGF)
    (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    {lm : lease.Mode} (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (r : GName) (ρo : ReqNames) (γw γd γf : GName)
    (hcfg : restartCfgOk cfg) (HT : T cfg.PeerTLSInfo')
    (hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (PrR : GooseLocalGS etcdDistGF → GName → WalH etcdDistGF → StorContents → RaftState → IProp etcdDistGF)
    (Qo : GooseLocalGS etcdDistGF → GName → RNNames etcdDistGF → IProp etcdDistGF)
    (Qs : GooseLocalGS etcdDistGF → GName → GName → GName → Fs.Ino → WalH etcdDistGF → IProp etcdDistGF)
    (Sd : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF)
    (Hn : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    [hA : ErrAny (hG := ⟨G, atCtx L⟩) Er]
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (F : IProp etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let γ := { c.γ with reg := r }
    letI : MemStorReg etcdDistGF := ⟨r⟩
    ∀ (hC : walkR.calleesErr T Ew Er (GF := etcdDistGF) (hG := hG))
      (hFinPr : finalizePreHSpecErr Er (GF := etcdDistGF) (hG := hG))
      (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp etcdDistGF)
      (H : RestartHypsPreHErr Ew Er R W (DM L) WOc CU cfg γ (memberIdD d i) QdAt)
      (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp etcdDistGF),
        Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM PrR Qo Qs Sd Hn cfg γ (memberIdD d i) L γw γd γf
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo (memberIdD d i) (au := d.cfg.auth) (lm := lm) ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRCQPreHErr Er K F cfg γ (memberIdD d i) (2 ^ 48 - 1) (dirD d) ρo c.γ.boot.length
        (fun γA ρw => KSwalk R W (fun L => { (DM L) with Qd := QdAt ρw γA }) PrR Qo Qs Sd Hn
          cfg γ (memberIdD d i) L γw γd γf) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : MemStorReg etcdDistGF := ⟨r⟩
  intro γ hC hFinPr QdAt H hCU
  have hidd : memberIdD d i ∈ d.ids := by
    unfold memberIdD
    cases h : d.ids[i]? with
    | none =>
      have hn : memberIdD d i = W64 0 := by simp [memberIdD, List.getD, h]
      rw [hn] at hpok
      exact False.elim (hpok.1 rfl)
    | some x =>
      simpa only [List.getD, h, Option.getD] using List.mem_of_getElem? h
  have hp := BootGoD.distPs_perm Hd
  have Hpid : memberIdD d i ∈ distPs d := hp.mem_iff.2 hidd
  have hU := BootGoD.distURLs_initOf d
  have Hp0 : W64 0 ∉ distPs d := fun h0 =>
    (BootGoD.initMapOk Hd hU).2.1 ((BootGoD.entryIds_perm Hd hU).mem_iff.2 (hp.mem_iff.1 h0))
  have Hpdir : ∀ f ∈ distPs d, ((memBoot (LogEntry.toEntries bl 0)).lookup f).map apply.MemberM.peerURLs =
      some (dirD d f) := by
    intro f hf
    have hbl : BootLog (bootGo.ps (distURLs d) d.token) (bootGo.ctxs (distURLs d) d.token) bl := by
      rw [BootGoD.ps_eq Hd hU, BootGoD.ctxs_eq Hd hU]; exact hs.2.2.boot
    rw [memBoot_bootLog _ _ bl (BootGoD.urlsPlain Hd hU) (BootGoD.namesPlain Hd hU) hbl, ← BootGoD.dir_eq Hd hU]
    rw [← BootGoD.ps_eq Hd hU] at hf
    unfold bootGo.ps at hf
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hf
    have hnd : (bootGo.ps (distURLs d) d.token).Nodup := BootGoD.members_ids_nodup Hd hU
    rw [show (bootGo.memMap (distURLs d) d.token).lookup mm.id = some mm from
      bootGo.memMap_lookup _ _ hnd mm hmm]
    unfold bootGo.dir
    rw [BootGoD.find?_id _ (BootGoD.members_ids_nodup Hd hU) mm hmm mm.id rfl]
    rfl
  have Hvs : γ.vs = distPs d := hs.1.2.2.2.2.2.2.2.1
  have Hdir : ∀ f ∈ distPs d, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f) := by
    change ∀ f ∈ distPs d, ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f)
    rw [hs.2.1.1]
    exact Hpdir
  obtain ⟨Hcok, Hfnc, Hns, Hwd, Hlen⟩ := hcfg
  have Hpss : (distPs d).Pairwise (fun a b => uint.Z a < uint.Z b) := by
    rw [← BootGoD.ps_eq Hd hU]
    exact bootGo.ps_lt _ _ (BootGoD.members_ids_nodup Hd hU)
  have HidR : memberIdD d i ≠ W64 18446744073709551615 ∧ memberIdD d i ≠ W64 18446744073709551614 := by
    cases hm : d.members[i]? with
    | none =>
      have hn : memberIdD d i = W64 0 := by
        have hl : d.ids[i]? = none := by
          rw [List.getElem?_eq_none_iff] at hm ⊢; rw [ids_length]; exact hm
        simp [memberIdD, List.getD, hl]
      rw [hn] at hpok
      exact False.elim (hpok.1 rfl)
    | some m =>
      have h := ((BootGoD.of_wf Hd).go (gmOf m) _ (gms_zip_mem d i m hm)).1
      rw [← ids_getD d i m hm] at h
      exact h
  have Hbnd : threadBound etcdDistGF ≤ backend.rdPoolN := by
    change @ThreadGS.threadBound etcdDistGF (atCtx L).goose_threadGS ≤ 2 ^ 28
    have : (atCtx L).goose_threadGS = L.goose_threadGS := rfl
    rw [this, ht]
    exact Nat.le_refl _
  have HN : 2 ^ 48 - 1 + 7 + bootWB ≤ backend.wbInit := by
    change 2 ^ 48 - 1 + 7 + bootWB ≤ backend.wbInit; decide
  exact restartWalk_adapterPreHErr Ew Er T R W DM WOc CU CR cfg γ (memberIdD d i) ρo (2 ^ 48 - 1) (dirD d) (distPs d)
    γw γd γf Hvs Hpss Hp0 Hpid HidR Hdir Hcok HT Hfnc Hns Hwd Hlen HN
    PrR Qo Qs Sd Hn L hL F d.cfg.auth lm Hbnd hC hFinPr (by exact True.intro) QdAt H hCU

theorem restartWalk_deploymentPreH [HasExt reflectExt]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (R : ImgR etcdDistGF) (W : RestartWI etcdDistGF) (DM : GooseLocalGS etcdDistGF → RestartDM etcdDistGF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp etcdDistGF)
    (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    {lm : lease.Mode} (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (r : GName) (ρo : ReqNames) (γw γd γf : GName)
    (hcfg : restartWalkCfg c.γ (memberIdD d i) cfg U)
    (hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (PrR : GooseLocalGS etcdDistGF → GName → WalH etcdDistGF → StorContents → RaftState → IProp etcdDistGF)
    (Qo : GooseLocalGS etcdDistGF → GName → RNNames etcdDistGF → IProp etcdDistGF)
    (Qs : GooseLocalGS etcdDistGF → GName → GName → GName → Fs.Ino → WalH etcdDistGF → IProp etcdDistGF)
    (Sd : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF)
    (Hn : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (F : IProp etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let γ := { c.γ with reg := r }
    letI : MemStorReg etcdDistGF := ⟨r⟩
    ∀ (hC : walkR.callees (GF := etcdDistGF) (hG := hG))
      (hFinPr : finalizePreHSpec (GF := etcdDistGF) (hG := hG))
      (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp etcdDistGF)
      (H : RestartHypsPreH R W (DM L) WOc CU cfg γ (memberIdD d i) QdAt)
      (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp etcdDistGF),
        Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM PrR Qo Qs Sd Hn cfg γ (memberIdD d i) L γw γd γf
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo (memberIdD d i) (au := d.cfg.auth) (lm := lm) ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRCQPreH K F cfg U γ (memberIdD d i) (2 ^ 48 - 1) (dirD d) ρo c.γ.boot.length
        (fun γA ρw => KSwalk R W (fun L => { (DM L) with Qd := QdAt ρw γA }) PrR Qo Qs Sd Hn
          cfg γ (memberIdD d i) L γw γd γf) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : MemStorReg etcdDistGF := ⟨r⟩
  intro γ hC hFinPr QdAt H hCU
  intro K
  exact (restartWalk_deploymentPreHErr (fmtErrorOk (hG := ⟨G, atCtx L⟩)) errNe (fun _ => True) R W DM WOc CU CR c d bl i Hd hs cfg r ρo γw γd γf hcfg.ok trivial hpok PrR Qo Qs Sd Hn L hL ht F
    hC.toErr hFinPr QdAt H.toErr hCU).trans (bootContractRCQPreH_of_err _ _ _ _ _ _ _ _ _ _ _)

end law4SelRt
end Perennial.EtcdGrove.etcd_dist.Skel
