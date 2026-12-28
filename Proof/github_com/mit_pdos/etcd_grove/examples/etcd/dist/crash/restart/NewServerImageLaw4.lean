/- Lean-first (no Rocq counterpart).

**Law (4) `newServer` at an image** (theorem A M2, restart walk G3 piece 6, zeldovich-proving-3, 2026-12-11; I-R, I-W,
I-B, I-S, I-CU): `Robust.MemberDiskI.newServer.law (ImgR.IB R)` for a realization `R` whose first-start arm is given
(`newServerFresh.law`, G1/G2's), at a restart (`examples/etcd/dist/server/server.go` `MainLogger`: `NewServer(cfg)` at
member `i`'s configuration, the member's disk at an image):
* the boot program's side at the image (`codeImg`) gives, at the member's configuration, the restart walk's conclusion
  with raft's keep arm (`hImg`; pieces 2-4 and raftcrash's `codeR_restart.law` prove it): an incarnation's
  names `ρo` with their persistent facts (`memberRestartFacts`), an empty storage registry, `bootstrap`'s crash-aware
  contract `bootContractRC` at the member's seam `KS L γw γd γf` (the stores' names `codeImg` binds) with its frame, the seam's `Pb`, and `restartFactsLaw`;
* the generation's names: the lessor's slot and the auth names (fresh), the restarted request names `ρ`
  (`memberRestartFacts_alloc`, `restartNames ρo ρ`);
* `NewServer` by the core's triple `NewServer.specRCore` (`hCore`) at the seam `KS L γw γd γf`;
* the post into `builtI`'s `.image` row: `R.BuiltR` from `builtRF (KS L γw γd γf)` (`builtR.law`).
Defs tier: the core's triple and the walk's conclusion are hypotheses. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartBuilt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.FacadeRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberGen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

/-- `kvCongr` is symmetric. -/
theorem kvCongr_symmR {a b : KVNames} (h : kvCongr a b) : kvCongr b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hw, h12, hd, hl, hr, hc, ht, ha⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, hw.symm,
    h12.symm, hd.symm, hl.symm, hr.symm, hc.symm, ht.symm, ha.symm⟩

section law4

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- I-M, I-R. The server starts this member with the URLs of its deployment.
The directory check alone cannot identify the peer or exclude forced restarts. -/
def restartWalkCfg (γ : SrvRaft) (id : w64)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) : Prop :=
  γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ id = bootGo.id cfg U ∧
    bootGo.idRaftOk cfg U ∧ bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧
    cfg.UnsafeNoFsync' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
    cfg.DataDir'.length < 2 ^ 60

/-- **The restart walk's conclusion with raft's keep arm** (I-R, I-W, I-B, I-S, I-CU; pieces 2-4 and raftcrash's
`codeR_restart.law` prove it; the coordinator's shape, 2026-12-11): at generation `L`, the boot program's side at an
image gives, at the member configuration and URLs (`R.cfgOk`, `restartWalkCfg`), an incarnation's
names `ρo` (the cluster's KV names, `kvCongr`; its ids' prefixes' map) with their persistent facts, an empty storage
registry at some name `r`, and the inputs of `NewServer.specRCore` at the seam `KS L γw γd γf` (at the names `codeImg` binds) that are the restart's: the
crash-aware contract of `bootstrap` with its frame `Rf`, the seam's `Pb`, the facts law, and the install ticket's
crash mode's facts (ledger 2026-12-12 (a): `startOk` at every server and restart commit, the ticket's bind, the
member's guarantee). A ghost step at a mask holding the ID allocator and WAL store's invariants (ledger `7a924ef013f`, S4: the keep inside
`codeImg` is, in the realization, the invariant at `walStoreRN`). -/
abbrev imgRestart.law (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (c : ClusterNames) (d : Deployment) (i : Nat) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (x : Robust.DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (E : CoPset),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (↑walStoreRN : CoPset) ⊆ E → (↑idClusterN : CoPset) ⊆ E →
    idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) →
    R.cfgOk cfg →
    restartWalkCfg c.γ (memberIdD d i) cfg U →
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.clusterFacts c.γ c.γk c.issued c.cnt c.wn c.fs c.gen ∗ codeImg R L (.image x) ⊢ |={E}=> ∃ (γw γd γf : GName) (r : GName) (ρo : ReqNames) (Rf : IProp etcdDistGF),
      ⌜kvCongr ρo.rd.kv c.γk ∧ ρo.ids.gen = c.γk.ids.gen ∧
        -- (ledger 2026-12-12 (a)) the seam's crash mode at every server and restart commit has the facts `Start` at
        -- it reads (the data owner's `DM` laws: the ticket monotone, the floor raise, `memOk`), the facts law's
        -- ticket binds to the server, and the member's guarantee holds at the cluster's raft names and the member
        (∀ (s : Loc) (c0 : Nat), SrvLent.startOk ((KS L γw γd γf).modeAt s c0)) ∧
        RestartSeam.bind.law (KS L γw γd γf) cfg.DataDir' ∧ RestartSeam.cb.law (KS L γw γd γf) ∧
        RestartSeam.hn.law (KS L γw γd γf) ∧
        (∀ (s : Loc) (γr : ReadNames) (c0 : Nat), γr.raft.raft = { c.γ with reg := r } →
          (KS L γw γd γf).Mem s γr (memberIdD d i) c0)⌝ ∗
      etcdstart.memberRestartFacts { c.γ with reg := r } ρo (memberIdD d i) ∗
      (letI : MemStorReg etcdDistGF := ⟨r⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
      -- (I-R; D67 lead 12) at the meta-read mode `true`: the deployment's `!au` (auth off)
      bootContractRC (KS L γw γd γf) Rf cfg U { c.γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d) ρo true ∗
      Rf ∗ (KS L γw γd γf).Pb ∗ restartFactsLaw (KS L γw γd γf) cfg { c.γ with reg := r } (memberIdD d i)

-- `GooseGlobalGS.gooseInvGS` only after `imgRestart.law`: its fancy update is at the generation's `hG`, as the `WP`
-- of `NewServer`'s step it is eliminated in.
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **Law (4) at a first start** (`Robust.MemberDiskI.newServer.law`'s body at `ds = .fresh`): G1/G2's arm, which
`newServer_law_image` takes as given. -/
abbrev newServerFresh.law (I : Robust.MemberDiskI etcdDistGF) (c : ClusterNames) (d : Deployment)
    (boot : List LogEntry) (i : Nat) (lm : lease.Mode := .none) (au : Bool := false)
    (Addr : IProp etcdDistGF := memberAddrD c d i)
    (withRaft : Bool := false) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i Addr -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (if lm = .revocable then iprop(I.code γm L .fresh ∗
          spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))) else I.code γm L .fresh) -∗
      server.MainLogger.nsStepB
        (fun srv ρ E₀ γl => I.built γm L .fresh srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) cv lg (d.members.map peerOf) (c.view au) au (Robust.serveMemberAt c au withRaft))

set_option maxHeartbeats 3200000 in
/-- **Law (4) at an image** (see the file header). Hypotheses: the deployment's (theorem A's: `Hd`, `Hcls`, `hb`,
`Henv`, `Hfips`, `hSO`), the mvcc names' inhabitant (`hnn`, linked), the core's triple (`hCore`), the walk's
conclusion (`hImg`), raft's node start at the member's seam (`hNS`), the facade's laws at the realization (`hBuilt`, `hClId`, `hCfg`), and the first-start arm
(`hFresh`). -/
theorem newServer_law_image (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    (hSO : Robust.MemberDiskI.StartOk c d bl)
    (hnn : mvcc.api.names_nonempty.law)
    (hCore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NewServer.specRCore (GF := etcdDistGF))
    -- (member-start lead 19, step F) raft's node restarted over the seam's restart input, at the member and the
    -- cluster's names at any storage registry (`specRCore`'s premise; until then the core's `hNSK`, at every seam)
    -- (member-start lead 22) at the seam's snapshot hook (`specRCore`'s; X04's: `srvSnapSd γsd γf`, `storeDurR`'s)
    (hNS : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        (KS L γw γd γf).Sd (KS L γw γd γf).Pr
        (KS L γw γd γf).Qo)
    (hImg : imgRestart.law R KS c d i)
    (hBuilt : builtR.law R KS)
    (hClId : clId.law R c.γ.cl (memberIdD d i))
    (hCfg : cfgOk.law R d i)
    -- (#99 walx, 2026-12-19) `wal.Exist(cfg.WALDir())` before `NewServer` (`server.go` `MainLogger`) at the image:
    -- code's WAL handle read and given back (`walR.Exist.spec`, as `bootstrap.go:77`'s; `X04.restart_wal_exist` at the
    -- member)
    (hEx : ∀ (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), R.cfgOk cfg →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walR.Exist.spec R cfg)
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (hFresh : newServerFresh.law (ImgR.IB R) c d bl i) :
    Robust.MemberDiskI.newServer.law (ImgR.IB R) c d bl i := by
  intro L γm ds cv lg hL h3
  cases ds with
  | fresh => exact hFresh L γm cv lg hL h3
  | image x =>
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  obtain ⟨Hcok, Hγb, Hbf⟩ := hSO
  iintro #Hpkg #Hzlg #Hcfg #Hdf #Hcf
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  simp only [ImgR.IB, ImgR.I, codeI, ↓reduceIte, show lease.Mode.none ≠ .revocable by decide]
  iintro Hcode
  -- the deployment's facts
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  simp only [memberClD, memberClOf]
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at hb; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdirm : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  generalize hcl' : cv.Cluster' = cl at Hcv
  subst Hcv
  -- `NewServer`'s step
  iunfold server.MainLogger.nsStepB
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
  have hCfgOk := hCfg m cl lg cluster pu cu
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) hm
  rw [← Hcfgeq] at hCfgOk
  rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
    rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
  subst Hcfgeq
  -- (#99 walx, 2026-12-19) `restart := wal.Exist(cfg.WALDir())` (`hEx`): code's WAL handle read and given back, `true`;
  -- then the old `NewServer` proof
  simp only [codeImg]
  icases Hcode with ⟨%γw0, %γd0, %γf0, HW0, HD0, HR0, Hrc0⟩
  wp_apply (hEx ⟨fl, lctx, nh, gs, th, cr⟩ _ hCfgOk γw0 γf0) $$ [HW0] as %rb ⟨%hrb, HW0⟩
  · iExactEq HW0; rfl
  subst hrb
  iapply HΦe
  iintro %Φ' HΦ'
  ihave Hcode : codeImg R ⟨fl, lctx, nh, gs, th, cr⟩ (.image x) $$ [HW0 HD0 HR0 Hrc0]
  · simp only [codeImg]
    iexists γw0, γd0, γf0
    iframe HD0 HR0 Hrc0
    iExactEq HW0; rfl
  -- Derive the walk inputs while the actual member and URL map are in scope.
  have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
    ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
  obtain ⟨Hidr, HU⟩ := (BootGoD.of_wf Hd).go (gmOf m) (memberIdD d i)
    (by rw [hidm']; exact gms_zip_mem d i m hm)
  obtain ⟨-, hps, -, -, hid, -⟩ := HU _ Hurls
  have hwcfg : restartWalkCfg c.γ (memberIdD d i)
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := by
    refine ⟨?_, hid.symm, ?_, bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl, rfl, rfl, hwd, ?_⟩
    · exact hvs.trans hps.symm
    · have hId : memberIdD d i = bootGo.id
          (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
            (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
          ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := hid.symm
      unfold bootGo.idRaftOk
      rw [← hId]
      exact Hidr
    · have hn : m.name.length ≤ 200 := Hd.members.2.2.2.2 m (List.mem_of_getElem? hm)
      change (go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd").length < 2 ^ 60
      simp only [List.length_append]
      have h1 : (go!"/tmp/etcd-grove-data/").length = 21 := by decide
      have h2 : (go!".etcd").length = 5 := by decide
      omega
  ihave #HpkgR : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  have hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) := by
    have hidmem : d.ids.getD i (W64 0) ∈ d.ids := by
      rw [ids_getD d i m hm]
      exact List.mem_of_getElem? (ids_getElem? d i m hm)
    obtain ⟨-, hok, -⟩ := idPfxsOf_ok d.ids Hd.idsLow.1 Hd.idsLow.2
    exact hok _ (by unfold idPfxsOf; exact List.mem_map_of_mem hidmem)
  imod (hImg ⟨fl, lctx, nh, gs, th, cr⟩ x _ _ ⊤ rfl h3
      CoPset.subseteq_top CoPset.subseteq_top hpok hCfgOk hwcfg)
    $$ [$HpkgR $Hcf $Hcode] with ⟨%γw, %γd, %γf, %r, %ρo, %Rf, %Hρo, #Hrf, Hrauth, #Hboot, HRf, HPb, Hfacts⟩
  obtain ⟨hcgo, hgeno, hok, hbind, hcbl, hhnl, hmem⟩ := Hρo
  -- the generation's fresh names: the lessor's slot, the auth names; the restarted request names
  imod (Robust.lessorSlot_allocR (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  imod (etcdstart.memberRestartFacts_alloc hnn { c.γ with reg := r } ρo (memberIdD d i)) $$ Hrf
    with ⟨%ρ, %E₀, %Φs, %Hρr, Hrb⟩
  obtain ⟨Hrn, -⟩ := Hρr
  iunfold etcdstart.memberRestartBoot at Hrb
  icases Hrb with ⟨%Hρ, %Hnsn, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx, Hsh, Hwt, Hkvs, Hcok',
    Hrev, Hrdn, Hlw, #Hkvρ⟩
  obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hrun, hau', -⟩ := Hρ
  have hcg : kvCongr ρ.rd.kv c.γk := kvCongr_trans (kvCongr_symmR Hrn.2.1) hcgo
  have hlmρ : ρ.rd.kv.lm = .none := hcg.2.2.2.2.2.2.2.2.1.trans hklg
  -- the deployment's pure facts (as `newServer_law_bootOnly`)
  have Hbgo := BootGoD.of_wf Hd
  obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
  simp only [typed.maxMembers] at Hmlen
  have Hdok : netDirOk (dirD d) := dirD_ok Hd
  have Hmm : m ∈ d.members := List.mem_of_getElem? hm
  have Hpf : addrFits m.peer := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.peer ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hcfit : addrFits m.client := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.client ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hbc : rafthttp.bootCfg (dirD d) (distPs d) := rafthttp.bootCfg_of_le _ (distPs d)
    (fun f => by rw [dirD_ne_nil Hd, Hbgo.perm.mem_iff])
    (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
  have hblen : bl.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
  have Hbl : (LogEntry.toEntries bl 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen, ids_length]; omega
  have Hret : d.cfg.retention = W64 0 := by
    have h := Hcls.2.2
    word
  have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  have hvsγ : ({ c.γ with reg := r } : SrvRaft).vs = distPs d := hvs
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by rw [hlmρ]; exact lease.runCfg_none
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave #Hpao : peerAddrsOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) $$ []
  · iapply peerAddrsOk_of_facts c.net c.γ c.γk d
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave Hγa' : srvAuthNamesFresh γa $$ [Hγa]
  · iapply (MemberDir.namesFresh_true_iff_srv γa).1; iexact Hγa
  ihave #Hro : bootCfgRO (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iunfold bootCfgRO
    isplitr
    · iExactEq Hpu; rfl
    isplitr
    · iExactEq Hcu; rfl
    isplitr
    · iExactEq Hclm; rfl
    isplitr
    · iExactEq Hsls'; rfl
    ipureintro; exact fun _ => etcd_dist.advOk_iuOf (by assumption) m (by first | assumption | exact List.mem_of_getElem? (by assumption))
  letI : MemStorReg etcdDistGF := ⟨r⟩
  iapply (hCore ⟨fl, lctx, nh, gs, th, cr⟩
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := r } (memberIdD d i)
      ρ ρo E₀ (2 ^ 48 - 1) Φs (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (dirD d) .none γl γa Rf
      (KS ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf)
      hraft Hrn (by show c.γ.rule = _; exact Hγb.2) Hnsn hc0' hch' hau'
      (by rw [hlmρ]; exact fun h => nomatch h) hlog'
      (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
      (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default (v3compactor.bootCfg_off _ _ _ Hret) hNx Htb Hrb48 HrbN
      (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl) hpfx hΦs ⟨fgp, Hfgp, rfl⟩
      Hdok (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm) (etcdURLsFit_httpURL m.peer Hpf)
      (etcdURLsFit_httpURL m.client Hcfit) (nameFits_of m.name (Hnlen m (List.mem_of_getElem? hm))) (raftNode.bootCfg_of _ rfl)
      (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hcg hlt).1
        (etcdstart.memberLtOk_of_kvCongr hcg hlt).2) (by rw [hvsγ]; exact Hbc)
      (memberCfg_tokenOk _ _ _ _ _ _)
      (lease.bootCfg_of_run hslg)
      (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) rfl hwd HwbN hbind hcbl hhnl
      (hNS ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf r))
    $$ [Hγa' Hlh Hls Htok HRf HPb Hrauth Hfacts Hsh Hwt Hkvs Hcok' Hrev Hrdn Hlw]
  · -- (D67 lead 12) the contract's mode `true` is the core's `!au` (`hau'`)
    rw [show (!ρ.rd.kv.au) = true by rw [hau']; rfl]
    iframe Hγa' Htok Hro Hboot HRf HPb Hrauth Hfacts Hsrl Hidc Hpfxi Hidk HNZ0 Hpmint Hrdctx Hsh Hwt Hkvs Hcok' Hrev
      Hrdn Hlw Hkvρ Hnet Hpao Hcci
    isplitl [Hlh Hls]
    · ihave Hlsl : iprop(ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
          lease.lessorSlot (Gg := hG.goose_globalGS) γl) $$ [Hlh Hls]
      · iframe Hlh Hls
      iExactEq Hlsl; rfl
    isplitr
    · iPkgInit
    isplitr
    · iExactEq Hfg; rfl
    isplitr
    · iExactEq Hflc; rfl
    isplitr
    · iExactEq Hzlg; rfl
    isplitr
    · ipureintro; exact HEnvOff
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro; exact Henv.disk
    ipureintro; exact (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1
  -- the post: the error arm as is; on success, `builtI`'s `.image` row (`R.BuiltR` by `builtR.law`)
  iintro !> %srv %err ⟨-, Hres⟩
  icases Hres with (⟨%Hse, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %i0, %h,
    %k0, %HE, HQo, HQs, Hstk, Hwb, Hbg, Hserve, Hsv, Hmon, Hraw, Hrc, Hnm, Htokp, Hslots, #Hli, Hcca, #Hauth, Hkeep⟩)
  · iapply HΦ'
    ileft
    iframe Htok
    ipureintro; exact Hse.2
  -- (#99 walx, 2026-12-19) the corruption checks' resources, from the post's raw materials and the stop's keep
  -- (`srvCorruptRes_initCheck`): the running monitors' for the row, and the initial check, which borrows a store
  -- token from the keep and gives it back before the row is built
  have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd := by
    refine ⟨?_, hcg.2.1, hcg.2.2.1, hcg.2.2.2.1⟩
    rw [hraft]
  ihave #Hprt : srvPeerRt srv $$ []
  · icases Hli with ⟨%recs, %ls, %mt, -, #Hinv⟩
    iapply lease.srvInvAt_peerRt $$ Hinv
  icases CorruptionCheck.srvBuiltRCL_storage (by rw [hch']; rfl) $$ Hbg with ⟨Hbg, #Hai, #Hsi⟩
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
  · -- (#99 boot8) the peers clause: mux's tie and length step, the directory from the start's peer facts
    iapply (CorruptionCheck.srvCheckFacts_of_dir (memberNet (hG := hG) c.net (dirD d) c.γ c.γk)
        (CorruptionCheck.hkvProtoLen_net _) srv E (dirD d) _ _ ρ.rd
        (etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
    iframe Hcci Hprt Hai Hsi
    isplitr
    · iPkgInit
    iapply (CorruptionCheck.peerDirOk_of_addrs _ (dirD d) rfl Hdok)
    iexact Hpao
  icases CorruptionCheck.srvCorruptRes_initCheck (hCK ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf
      (srvStop.keepL_borrow (hCK ⟨fl, lctx, nh, gs, th, cr⟩).1.2.2.2.2.2.2 _ _ _ _ _ _)
      $$ [Hraw] Hkeep with ⟨Hcres, Hic⟩
  · iframe Hcf Hraw
  have hLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold srvLevelK srvRevokeK etcdThreads; omega
  iapply HΦ'
  iright
  isplitr
  · ipureintro; exact Herr
  iframe Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro; exact ⟨⟨hcg, ⟨by rw [hraft]; try rfl, hcg.2.1, hcg.2.2.1, hcg.2.2.2.1⟩⟩, trivial⟩
  iright
  iapply Hic
  iintro Hkeep
  simp only [Robust.MemberDiskI.built, builtI]
  iapply (hBuilt ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)))
  isplitr
  · ipureintro; exact ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, (by first | exact hwd | exact srvWalDirOf_lit _)⟩, hok⟩
  -- (G2) the monitors off, from the deployment's configuration (as `MainLogger`'s first start)
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
      rfl rfl (by exact Hct) rfl hLv)
    iframe Hcres Hstk
    isplitr
    · iExactEq Hmc; rfl
    isplitr
    · iExactEq Hmd; rfl
    isplitr
    · iExactEq Hmf; rfl
    isplitr
    · iexact Hfgc
    iExactEq Hmw; rfl
  iunfold builtRF
  iexists γa, γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D', i0, h, k0
  isplitr
  · ipureintro
    refine ⟨rfl, HE.1, HE.2.1, HE.2.2.1, HE.2.2.2.1, ?_, hau'⟩
    rw [HE.2.2.2.2.1]
    exact hmem srv ρ.rd γrn.commit0 (by rw [hraft])
  iframe Hauth HmonR
  iframe
  iunfold srvMonitorCfg
  iframe Hmc Hmd Hmf Hlgm Hmw
  iexact Hli

end law4

end Skel
end etcd_dist
end EtcdGrove
end Perennial
