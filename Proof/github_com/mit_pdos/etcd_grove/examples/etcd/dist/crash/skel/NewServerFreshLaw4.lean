/- Lean-first (no Rocq counterpart).

**Law (4) `newServer` at the boot-only realization** (G2 r2, d4 hSC M1, 2026-12-11; `ImgR.BootHyps.newServer`,
`FacadeBootOnly.lean`; I-F, I-R, I-N, I-B, I-W, I-S): `Robust.MemberDiskI.newServer.law (ImgR.IB (ImgR.bootOnly R))`.
At an image the code is `False` (`ImgR.bootOnly`: no `Save` runs, so no restart). At a first start
(`codeFresh`, `examples/etcd/dist/server/server.go` `MainLogger`: `NewServer(cfg)` at member `i`'s configuration):
* the generation's names `NewServer` takes are made: the lessor's slot and the auth names (fresh), the store's state
  names at the run's store log (`facadeRun.law`), the request names `ρ` at the run's request-id key
  (`srvMemberBoot_allocK`, over law (4)'s `clusterFacts` moved to the generation's registry), the node's boot fact
  (`nodeBootG` with `bootMarshal`), the network's facts; the pure premises from the deployment, as
  `RestartGlue.newServerF_of_specCaseComp` and `SlotNewServerF.slotNS_fresh`; `memBoot` from the bootstrap log
  (`memBoot_bootLog`, as `BootDist.lean:197`);
* `NewServer` by the core's triple (`NewServer.specFreshK`, `hCore`), at the seam's law (`bootFreshK_of_walk`, from the
  walk's `bootstrap.specFresh` and the stores' `serverRows` laws) and raft's lend (`codeR_lend.law`);
* the post into `builtI`'s `.fresh` row: `R.BuiltC` from `builtCF` (`builtC.law`) and the Start kit.
Defs tier: the core's triple is a hypothesis (`NewServerFreshCoreLinked.lean` proves it). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.FacadeRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshSeam
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeBootOnly
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootDist
public import Proof.go_etcd_io.raft.v3.BootMarshal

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

section law4

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

set_option maxHeartbeats 3200000 in
/-- **I-F. The first start of law (4) at any member realization** (see the file header). Hypotheses: the deployment's (theorem A's: `Hd`,
`Hcls`, `hb`, `Henv`, `Hfips`, `hSO`), the core's triple (`hCore`, linked), the walk's contract (`hW`, G1), the stores'
rows (`hDs`, `hWs`), raft's lend (`hLend`), `proto.Marshal`'s spec (`hMarsh`, linked), the mvcc names' inhabitant
(`hnn`, linked), and the facade's laws (`Specs/FacadeRun.lean`) at the deployment's values. -/
theorem newServerFresh_of_core (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (γsd : GName)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hSO : Robust.MemberDiskI.StartOk c d bl)
    (hCore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      bootFreshK.law R L → codeR_lend.law R L → NewServer.specFreshK R L)
    (hW : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads → bootstrap.specFresh R L)
    (hDs : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; dataU.serverRows.law R L)
    (hWs : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walU.serverRows.law R L)
    (hLend : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; codeR_lend.law R L)
    (hMarsh : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hnn : mvcc.api.names_nonempty.law)
    (hRun : facadeRun.law R c.cnt c.wn c.fs (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hRows : facadeRows.law R (memberClD c d bl).γ (memberIdD d i) γsd)
    (hPfx : dataPfx.law R c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hClId : clId.law R c.γ.cl (memberIdD d i))
    (hDataCl : dataCl.law R (memberClD c d bl).γ.cl)
    (hBuilt : builtC.law R) (hClb : clbNil.law R) (hMade : αwMadeNil.law R)
    (hCfg : cfgOk.law R d i)
    (hDn : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      dataNamesOk.law R L c.γ.cl (memberNet c.net (dirD d) c.γ).N.img γsd) :
    newServerFresh.law (ImgR.IB R) c d bl i := by
  intro L γm cv lg hL h3
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  -- (kernel) the heap at `atCtx L`, the statement's own form: at `⟨G, L⟩` the kernel's check of the package facts
  -- against the core's (at `atCtx L`) unfolded `isPkgInit` (> 300 GB, 2026-12-11)
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  obtain ⟨Hcok, Hγb, Hbf⟩ := hSO
  iintro #Hpkg #Hzlg #Hcfg #Hdf #Hcf
  have γmv : mvcc.api.MvccName := Classical.choice hnn.1
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  simp only [ImgR.IB, ImgR.I, codeI]
  iunfold codeFresh
  iintro Hcode
  icases Hcode with ⟨%γw, %γds, %γc, %γmt, %γma, %γh, %γp, %γcl, %γst, %γr, %x, %dd0, Hws, Hds, #Hmi, Hbpre,
    #Hcell, Hth, Hts, Hvac, Hreg, Hrun, Hrows⟩
  icases (hRows ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hrows with %hRows'
  -- (R1) the prefix's invariant from the data store's handle; the run's request-id key and store log
  icases (BI.persistent_entails_left (hPfx ⟨fl, lctx, nh, gs, th, cr⟩ γds)) $$ Hds with ⟨Hds, #Hpi0⟩
  icases (hRun ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hrun with ⟨%inc, %slog, Hkey, Hwt0, #Hkf0, Hslog⟩
  -- the deployment's facts
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hsrl0, #Hcl0, #H00, #Hpm0, #Hrc0, #Hkv0, -⟩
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
  iintro %cfg %cluster %M %pu %cu %fgp %Φ' Hpre HΦ'
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  obtain ⟨Hcfgeq, Hfgp, Hdom⟩ := Hsc
  have hCfgOk := hCfg m cl lg cluster pu cu
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) hm
  rw [← Hcfgeq] at hCfgOk
  rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
    rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
  subst Hcfgeq
  -- the generation's fresh names: the lessor's slot, the auth names, the store's state names at the run's log
  imod (Robust.lessorSlot_allocR (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  imod (ghostVar_alloc (GF := etcdDistGF) ((([[], []] : mvcc.Log), (none : Option (List mvcc.Change)))))
    with ⟨%gst, Hst⟩
  imod (ghostVar_alloc (GF := etcdDistGF) (-1 : Int)) with ⟨%gcr, Hcr⟩
  imod (mono_list_own_alloc (GF := etcdDistGF) ([[], []] : mvcc.Log)) with ⟨%gnl, Hnl, -⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := w64) (V := mvcc.Log)) with ⟨%cok, Hcok'⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := w64) (V := Unit)) with ⟨%rev, Hrev⟩
  -- the request names at the generation's registry `γr` and the run's key (`srvMemberBoot_allocK`)
  ihave #Hkvr : kvInv ⟨{ c.γ with reg := γr }, [], W64 0⟩ c.γk $$ []
  · iapply (kvInv_reg c.γ γr c.γk); iexact Hkv0
  ihave #Hclk : idClusterInv c.γk.ids.issued c.cnt c.γk.ids.wn c.γk.ids.fs c.γk.ids.gen srvFloorFacts $$ []
  · rw [hiss, hwn, hfs, hgen]; iexact Hcl0
  ihave #Hpik : idPfxInv c.γk.ids.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) $$ []
  · rw [hgen]; iexact Hpi0
  ihave #Hkfk : idKeyFactAt c.γk.ids.fs (idPfxOf (W16 (uint.Z (memberIdD d i))), inc) slog $$ []
  · rw [hfs]; iexact Hkf0
  ihave #H0k : idNoZero c.γk.ids $$ []
  · iunfold idNoZero; rw [hiss]; iexact H00
  imod (srvMemberBoot_allocK (GF := etcdDistGF) { c.γ with reg := γr } c.cnt c.γk (memberIdD d i) cok slog inc
    (fun h => by rw [hklg] at h; cases h) hpo) $$ Hkvr Hclk Hpik Hkfk H0k Hkey [Hwt0]
    with ⟨%ρ, %Hρ, #Hkvρ, Hrdn, Hlw, Hmem⟩
  · rw [hwn]; iexact Hwt0
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, hrl', hcr', hklg', hwn', hfs', hinc',
    hgen', hcg, hau'⟩ := Hρ
  icases idutil.idMember_elim ρ.ids slog _ srvFloorFacts $$ Hmem with ⟨%-, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hsh, Hwt⟩
  -- raft's names, the cluster's rows at them
  have hγ : ρ.rd.raft.raft = { c.γ with reg := γr } := by rw [hraft]
  ihave #Hsrl : srvRaftLogInv ρ.rd.raft $$ []
  · rw [hraft]; iapply (srvRaftLogInv_reg c.γ γr); iexact Hsrl0
  ihave #Hpmint : srvPropMint ρ.rd.raft ρ.ids $$ []
  · rw [hraft, ← srvPropMint_congr _ c.γk.ids ρ.ids (by rw [hiss'])]
    iapply (srvPropMint_reg c.γ γr c.γk.ids); iexact Hpm0
  ihave #Hrdctx : srvRdCtxInv ρ.rd.raft ρ.ids.issued $$ []
  · rw [hraft, hiss', hiss]; iapply (srvRdCtxInv_reg c.γ γr c.issued); iexact Hrc0
  -- the node's boot fact (`nodeBootG` with `proto.Marshal`'s contract)
  ihave #Hpp : isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec (hMarsh ⟨fl, lctx, nh, gs, th, cr⟩) _ _ _ Hbf.wire $$ Hpp
  letI : MemStorReg etcdDistGF := ⟨γr⟩
  ihave #Hnb0 : nodeBoot c.γ.cl srvClusterN (distPs d) (distCtxs d) (memberIdD d i) $$ []
  · iapply (nodeBoot_of_G c.γ.cl srvClusterN (distPs d) (distCtxs d) (memberIdD d i) (LogEntry.toEntries bl 0))
    iframe Hnbg Hmarsh
  -- the deployment's pure facts (as `SlotNewServerF.slotNS_fresh`)
  have Hbgo := BootGoD.of_wf Hd
  obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
  simp only [typed.maxMembers] at Hmlen
  have HnL : m.name.length ≤ 200 := by
    have h := Hnlen m (List.mem_of_getElem? hm); unfold typed.maxNameLen at h; exact h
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
  have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
    intro k hk
    have h := (Hdom k).1 hk
    rw [peerOf_names] at h
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
    exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
  have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
    ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
  obtain ⟨Hidr, HU⟩ := Hbgo.go (gmOf m) (memberIdD d i) (by rw [hidm']; exact gms_zip_mem d i m hm)
  obtain ⟨hplain, hps, hctxs, hdir, hid, hnp, hune, hiok, -, -, -, -⟩ := HU _ Hurls
  have hidG : bootGo.id (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ = memberIdD d i := by
    unfold bootGo.id; exact hid
  have hvsγ : ({ c.γ with reg := γr } : SrvRaft).vs = distPs d := hvs
  have hγboot : ({ c.γ with reg := γr } : SrvRaft).boot = LogEntry.toEntries bl 0 := Hγb.1
  have hbootlog : BootLog (distPs d) (distCtxs d) bl := Hbf.boot
  have hlmρ : ρ.rd.kv.lm = .none := hklg'.trans hklg
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by rw [hlmρ]; exact lease.runCfg_none
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave #Hpao : peerAddrsOk (memberNet (hG := hG) c.net (dirD d) c.γ) $$ []
  · iapply peerAddrsOk_of_facts c.net c.γ d
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ({ c.γ with reg := γr } : SrvRaft).vs ∧ pid ≠ memberIdD d i ∧ go!"http://" ++ a ∈ dirD d pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh (memberNet (hG := hG) c.net (dirD d) c.γ))) $$ []
  · imodintro
    iintro %pid %a %ha
    iapply (peerFactAt c.net c.γ d pid a ha.2.2)
    iexact Hpaf
  have htok : (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)).InitialClusterToken'
      = d.token := rfl
  ihave #Hbnet : ∃ H : http.HttpNet etcdDistGF, bootNetOk H (memberCfg { configOf d m cl with Auth' := false } lg
      cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iapply (bootNetOk_of_bootRTOk { c.γ with reg := γr } (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        (⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ : BootURLs) (by rw [htok, hps]; exact hvsγ))
    rw [hidG, htok, hdir]
    iunfold bootRTOk
    iexists memberNet (hG := hG) c.net (dirD d) c.γ
    isplitr
    · iexact Hpeers
    iexact Hnp
  -- (#90 pg13) at the mode `none` no registration right (as `CompFirst.compCodeRows_first`)
  ihave Hspn := spWand_vac (GF := etcdDistGF) (γk := ρ.rd.kv) (memberIdD d i) (ρ.rd.kv.lm = .revocable)
    (by rw [hlmρ]; exact fun h => nomatch h)
  -- the core's triple, at the seam's law and raft's lend
  have hB := bootFreshK_of_walk R ⟨fl, lctx, nh, gs, th, cr⟩ (hW _ rfl h3) (hDs _ rfl) (hWs _ rfl)
    ((hDataCl _).trans hClId.1.symm)
  have hNS := hCore ⟨fl, lctx, nh, gs, th, cr⟩ hB (hLend _ rfl)
  have HbFok : bootFreshOk (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := γr } := by
    refine ⟨by unfold bootGo.idRaftOk; rw [hidG]; exact Hidr, hune, hplain, Hfips, by rw [htok]; exact hiok,
      by rw [htok, hps]; exact hvsγ, ⟨bl, by rw [htok, hps, hctxs]; exact hbootlog, hγboot⟩, hwd⟩
  have Hmem0 : memBoot ({ c.γ with reg := γr } : SrvRaft).boot = bootGo.memMap
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)).InitialClusterToken' := by
    rw [hγboot, htok]
    exact memBoot_bootLog _ _ bl hplain hnp (by rw [hps, hctxs]; exact hbootlog)
  -- the generation's rows `NewServer` takes, in its precondition's shapes
  ihave Hγa' : srvAuthNamesFresh γa $$ [Hγa]
  · iapply (MemberDir.namesFresh_true_iff_srv γa).1; iexact Hγa
  ihave Hkvs : srvApi.newServerStoreFreshA (⟨gst, gcr, slog, gnl⟩ : srvApi.KVSNames) $$ [Hst Hcr Hslog Hnl]
  · iunfold srvApi.newServerStoreFreshA; iframe
  ihave Hcok2 : ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) $$ [Hcok']
  · rw [hcok]; iexact Hcok'
  ihave Hnboot : nodeBoot ({ c.γ with reg := γr } : SrvRaft).cl srvClusterN ({ c.γ with reg := γr } : SrvRaft).vs
      (distCtxs d) (memberIdD d i) ∗ nodeVacantA ({ c.γ with reg := γr } : SrvRaft).cl (memberIdD d i) x $$ [Hvac]
  · isplitr
    · rw [hvsγ]; iexact Hnb0
    iExactEq Hvac
    rw [hClId.1, hClId.2]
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
    ipureintro; exact fun k _ => iuOf_sorted _ k
  iapply (hNS (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := γr } (memberIdD d i)
      (distCtxs d) ρ (env₀ γmv ⟨gst, gcr, slog, gnl⟩ rev (srvApi.kvNx ρ.rd)) (2 ^ 48 - 1)
      (fun _ => srvFloorFacts slog) (memberNet (hG := hG) c.net (dirD d) c.γ) (dirD d) γsd .none γl γa
      γw γds γc γmt γma γh γp γcl γst x dd0
      hraft (by show c.γ.rule = _; exact Hγb.2) (fun h => absurd h hns)
      (by rw [hc0', hc0]) (by rw [hch', hch]) (by rw [hlog', hlog])
      (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
      (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default (v3compactor.bootCfg_off _ _ _ Hret) rfl Htb Hrb48 HrbN
      (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl) hpfx rfl ⟨fgp, Hfgp, rfl⟩
      Hdok (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm) (etcdURLsFit_httpURL m.peer Hpf)
      (etcdURLsFit_httpURL m.client Hcfit) (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hcg hlt).1
        (etcdstart.memberLtOk_of_kvCongr hcg hlt).2) (by rw [hvsγ]; exact Hbc)
      (memberCfg_tokenOk _ _ _ _ _ _)
      (lease.bootCfg_of_run hslg (fun h => absurd ((hau'.trans hcau).symm.trans h) Bool.false_ne_true))
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
      HwbN hClId.1 hClId.2 hCfgOk (hDn _) HbFok hidG.symm (by rw [htok]; exact hctxs.symm)
      (by rw [htok]; exact hdir.symm) Hmem0)
    $$ [Hγa' Hlh Hls Htok Hws Hds Hbpre Hth Hts Hreg Hnboot Hsh Hwt Hspn Hkvs Hcok2 Hrev Hrdn Hlw]
  · iframe Hbnet Hγa' Htok Hro Hws Hds Hmi Hbpre Hcell Hth Hts Hnboot Hsrl Hidc Hpfxi HNZ0 Hpmint
      Hrdctx Hsh Hwt Hspn Hcok2 Hrdn Hlw Hnet Hpao Hcci
    isplitl [Hlh Hls]
    · ihave Hlsl : iprop(ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
          lease.lessorSlot (Gg := hG.goose_globalGS) γl) $$ [Hlh Hls]
      · iframe Hlh Hls
      iExactEq Hlsl; rfl
    -- (kernel) the package's facts at the triple's own instance (framing `Pesrv` made the kernel unfold `isPkgInit`)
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
    isplitl [Hreg]
    · iExactEq Hreg; rfl
    isplitr
    · iExactEq Hidk; rfl
    isplitl [Hkvs]
    · iExactEq Hkvs; rfl
    isplitl [Hrev]
    · iExactEq Hrev; rfl
    isplitr
    · rw [hraft]; iexact Hkvρ
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro; exact hRows'
    isplitr
    · ipureintro; exact Henv.underQuota
    isplitr
    · ipureintro; exact Henv.disk
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  -- the post: the error arm as is; on success, `builtI`'s `.fresh` row (`R.BuiltC` by `builtC.law`, the Start kit)
  iintro !> %srv %err Hres
  icases Hres with (⟨%Hse, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %i0, %h, %HE, Hth, #H0,
    ⟨%hl, %bkl, Hho, Hbk⟩, ⟨%cid, HwA⟩, HdsO, Hstk, Hwb, Hbg, Hgap, Hserve, Hsv, Hmon, Hrc, Hnm, Htokp, Hslots, Hli,
    Httl, Hcca, #Hauth, Hkeep⟩)
  · iapply HΦ'
    ileft
    iframe Htok
    ipureintro; exact Hse.2
  iapply HΦ'
  iright
  isplitr
  · ipureintro; exact Herr
  iframe Htok
  iexists ρ, env₀ γmv ⟨gst, gcr, slog, gnl⟩ rev (srvApi.kvNx ρ.rd), γl
  isplitr
  · ipureintro; exact ⟨hcg, trivial⟩
  simp only [Robust.MemberDiskI.built, builtI]
  isplitl [Hstk Hwb Hbg Hgap Hserve Hsv Hmon Hrc Hnm Htokp Hslots Hli Httl Hcca Hkeep]
  · iapply (hBuilt ⟨fl, lctx, nh, gs, th, cr⟩)
    iunfold builtCF
    iexists (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)), γa, x, γA, ci, TM, E, γrn, b, γk, τ, i0, h
    isplitr
    · ipureintro; exact ⟨rfl, HE⟩
    rw [hγ]
    iframe Hauth
    iframe
  iexists γw, γds, γma, γh, γp, γcl, γst, hl, bkl, srvLink { c.γ with reg := γr } ρ.lw, (fun _ => iprop(True)),
    .made (walMetaEnc (memberIdD d i) cid) [] 0, [], (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
  isplitr
  · ipureintro; exact hMade _ _ _
  iframe Hcell Hth H0 Hho HwA HdsO Hbk
  iapply hClb

set_option maxHeartbeats 3200000 in
/-- **Law (4) at the boot-only realization** (see the file header). Hypotheses: the deployment's (theorem A's: `Hd`,
`Hcls`, `hb`, `Henv`, `Hfips`, `hSO`), the core's triple (`hCore`, linked), the walk's contract (`hW`, G1), the stores'
rows (`hDs`, `hWs`), raft's lend (`hLend`), `proto.Marshal`'s spec (`hMarsh`, linked), the mvcc names' inhabitant
(`hnn`, linked), and the facade's laws (`Specs/FacadeRun.lean`) at the deployment's values. -/
theorem newServer_law_bootOnly (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (γsd : GName)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hSO : Robust.MemberDiskI.StartOk c d bl)
    (hCore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      bootFreshK.law (ImgR.bootOnly R) L → codeR_lend.law (ImgR.bootOnly R) L → NewServer.specFreshK (ImgR.bootOnly R) L)
    (hW : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads → bootstrap.specFresh (ImgR.bootOnly R) L)
    (hDs : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; dataU.serverRows.law (ImgR.bootOnly R) L)
    (hWs : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walU.serverRows.law (ImgR.bootOnly R) L)
    (hLend : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; codeR_lend.law (ImgR.bootOnly R) L)
    (hMarsh : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hnn : mvcc.api.names_nonempty.law)
    (hRun : facadeRun.law (ImgR.bootOnly R) c.cnt c.wn c.fs (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hRows : facadeRows.law (ImgR.bootOnly R) (memberClD c d bl).γ (memberIdD d i) γsd)
    (hPfx : dataPfx.law (ImgR.bootOnly R) c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hClId : clId.law (ImgR.bootOnly R) c.γ.cl (memberIdD d i))
    (hDataCl : dataCl.law (ImgR.bootOnly R) (memberClD c d bl).γ.cl)
    (hBuilt : builtC.law (ImgR.bootOnly R)) (hClb : clbNil.law (ImgR.bootOnly R)) (hMade : αwMadeNil.law (ImgR.bootOnly R))
    (hCfg : cfgOk.law (ImgR.bootOnly R) d i)
    (hDn : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      dataNamesOk.law (ImgR.bootOnly R) L c.γ.cl (memberNet c.net (dirD d) c.γ).N.img γsd) :
    Robust.MemberDiskI.newServer.law (ImgR.IB (ImgR.bootOnly R)) c d bl i := by
  intro L γm ds cv lg hL h3
  cases ds with
  | fresh =>
    exact newServerFresh_of_core (ImgR.bootOnly R) c d bl i γsd Hd Hcls hb Henv Hfips hSO
      hCore hW hDs hWs hLend hMarsh hnn hRun hRows hPfx hClId hDataCl hBuilt hClb hMade hCfg hDn
      L γm cv lg hL h3
  | image x =>
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    intro _
    iintro - - - - - Hcode
    iexfalso
    simp only [ImgR.IB, ImgR.I, codeI, codeImg, ImgR.bootOnly]
    icases Hcode with ⟨%_, %_, %_, HF, -, -⟩
    iexact HF

end law4

end Skel
end etcd_dist
end EtcdGrove
end Perennial
