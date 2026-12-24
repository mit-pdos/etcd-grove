module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerFreshGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshExistStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashesLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

open go_etcd_io.etcd.server.v3.etcdserver.cindex WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- The unopened data store determines the floor used to start raft. -/
private theorem freshFloor (a : Inputs) (L : GooseLocalGS etcdDistGF) (γd : GName) :
    ((member c d bl i (pinInputs a)).FD L).isDataStoreU γd ⊢
      ∃ γf : GName, bornPinD (GF := etcdDistGF) γd γf := by
  simp only [member, ImgR.ofParts, parts, FDB]
  iintro ⟨H, -⟩
  iunfold isDataStoreUB at H
  icases H with ⟨%γf, %g, #Hp, -, -, -⟩
  iexists γf
  iexact Hp

/-- A successful first start returns the pinned writer and the corresponding
WAL view to the fresh branch of the member's built server. -/
theorem newServerFresh_law_guarded_lx [π : NetProtoGS] (a : Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    -- (#99 boot6, 2026-12-19) the #99 premises, bundled (`CorruptLaws.lean`; the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (Addr : IProp etcdDistGF := memberAddrD c d i)
    (withRaft : Bool := false) :
    newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr withRaft := by
  let R := member c d bl i (pinInputs a)
  let im := image c d bl
  let pB : BackendPU etcdDistGF := ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩
  let X := extra c d bl i (pinInputs a)
  let γsd := (memberDataNU c d bl i).γsd
  have hRun : facadeRun.law R c.cnt c.wn c.fs (idPfxOf (W16 (uint.Z (memberIdD d i)))) :=
    facadeL_run c d bl i im pB (W64 0) X
  have hRows : facadeRows.law R (memberClD c d bl).γ (memberIdD d i) γsd :=
    facadeL_rowsSnap c d bl i im pB (W64 0) X
  have hPfx : dataPfx.law R c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) :=
    dataPfxB c d bl i (pinInputs a)
  have hClId : clId.law R c.γ.cl (memberIdD d i) :=
    facadeL_clId c d bl i im pB (W64 0) X
  have hCfg : cfgOk.law R d i := facadeL_cfgOk c d bl i im pB (W64 0) X
  have hDn : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      dataNamesOk.law R L c.γ.cl (memberNet c.net (dirD d) c.γ c.γk).N.img γsd :=
    facadeL_dataNamesOk c d bl i im pB (W64 0) X
  have hRecv : ImgR.freshRecv.spec R a.seams γsd c (memberIdD d i) :=
    freshRecv c d bl i (pinInputs a) hsd
  have hnn : mvcc.api.names_nonempty.law := mvcc.api.mvccApi_names_nonempty_law_holds
  intro L γm cv lg hL h3
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  -- Keep the heap instance identical to the one in the constructor.
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  haveI : ∀ L, Persistent (R.rows L) := by
    intro L
    simp only [R, member, ImgR.ofParts, parts]
    exact memberRowsD_persistent c d bl i
  obtain ⟨Hcok, Hγb, Hbf⟩ := hSO
  iintro #Hpkg #Hzlg #Hcfg Hdf #Hcf
  have γmv : mvcc.api.MvccName := Classical.choice hnn.1
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  simp only [ImgR.IB, ImgR.I, codeI]
  iintro Hcode
  ihave ⟨Hcode, Hsp⟩ := spenderRun_split _ ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))
    lm hklg $$ Hcode
  ihave Hfresh : codeFresh R ⟨fl, lctx, nh, gs, th, cr⟩ $$ [Hcode]
  · iExactEq Hcode; rfl
  iunfold codeFresh at Hfresh
  icases Hfresh with ⟨%γw, %γds, %γc, %γmt, %γma, %γh, %γp, %γcl, %γst, %γr, %x, %dd0, Hws, Hds, #Hmi, Hbpre,
    #Hcell, Hth, Hts, Hvac, Hreg, Hrun, #Hrows⟩
  icases (hRows ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hrows with %hRows'
  -- The request prefix and the pinned floor come from the same unopened store.
  icases (BI.persistent_entails_left (hPfx ⟨fl, lctx, nh, gs, th, cr⟩ γds)) $$ Hds with ⟨Hds, #Hpi0⟩
  icases (BI.persistent_entails_left (freshFloor c d bl i a ⟨fl, lctx, nh, gs, th, cr⟩ γds)) $$ Hds with ⟨Hds, HPex⟩
  icases HPex with ⟨%γf, #HPf⟩
  icases (hRun ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hrun with ⟨%inc, %slog, Hkey, Hwt0, #Hkf0, Hslog⟩
  -- the deployment's facts
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, -, #Hnbg⟩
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
  have hidnz : memberIdD d i ≠ W64 0 := by
    intro he
    apply Hd.idsNodup.2
    rw [← he, memberIdD, ids_getD d i m hm]
    exact List.mem_of_getElem? (ids_getElem? d i m hm)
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
  -- (#99 boot6) `restart := wal.Exist(cfg.WALDir())` on the first start's WAL probe: either answer gives the probe
  -- back (`FreshExistStep.lean`), which `NewServer`'s `bootstrap` examines again
  ihave #Pwal : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  wp_apply (WalU.walU_exist_spec (G := G) (fun L0 => by
        letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
        intro _ _ _ _
        exact walfs.wal.wp_ExistFree walCodec walSrvMr)
      (memberWalLoc (memberNameD d i)) ⟨fl, lctx, nh, gs, th, cr⟩ rfl cfg hCfgOk.2 γw) $$ [Hws] as %rb Hws
  · iExactEq Hws; rfl
  ihave Hws : (R.FW ⟨fl, lctx, nh, gs, th, cr⟩).walProbeU γw $$ [Hws]
  · ihave Hp := WalU.walProbeU_of_exist (hG := hG) (memberWalLoc (memberNameD d i)) γw rb $$ [Hws]
    · iExactEq Hws; rfl
    iExactEq Hp; rfl
  iapply HΦe
  iintro %Φ' HΦ'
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
  imod (srvMemberBoot_allocK_hist (GF := etcdDistGF) { c.γ with reg := γr } c.cnt c.γk (memberIdD d i) cok slog inc
    hprefix hpo) $$ Hkvr Hclk Hpik Hkfk H0k Hkey [Hwt0]
    with ⟨%ρ, %Hρ, #Hkvρ, Hrdn, Hlw, Hmem⟩
  · rw [hwn]; iexact Hwt0
  obtain ⟨Hρ, hhist⟩ := Hρ
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, hrl', hcr', hklg', hwn', hfs', hinc',
    hgen', hcg, hau'⟩ := Hρ
  imod server.kvInv_startLog ⟨{ c.γ with reg := γr }, [], W64 0⟩ c.γk $$ Hkvr with %hrlog
  icases idutil.idMember_elim ρ.ids slog _ srvFloorFacts $$ Hmem with ⟨%-, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hsh, Hwt⟩
  -- raft's names, the cluster's rows at them
  have hγ : ρ.rd.raft.raft = { c.γ with reg := γr } := by rw [hraft]
  ihave #Hsrl : srvRaftLogInv ρ.rd.raft $$ []
  · rw [hraft]; iapply (srvRaftLogInv_reg c.γ γr); iexact Hsrl0
  -- I-L. The opener and the installed writer use this same generation's flag.
  imod dghostVar_alloc (GF := etcdDistGF) false with ⟨%γil, HilFlag⟩
  ihave #Hpmint : srvPropMint ρ.rd.raft ρ.ids $$ []
  · rw [hraft, ← srvPropMint_congr _ c.γk.ids ρ.ids (by rw [hiss'])]
    iapply (srvPropMint_reg c.γ γr c.γk.ids); iexact Hpm0
  ihave #Hrdctx : srvRdCtxInv ρ.rd.raft ρ.ids.issued $$ []
  · rw [hraft, hiss', hiss]; iapply (srvRdCtxInv_reg c.γ γr c.issued); iexact Hrc0
  -- the node's boot fact (`nodeBootG` with `proto.Marshal`'s contract)
  ihave #Hpp : isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec (proto.wp_MarshalBootConfChange (GF := etcdDistGF) (hG := hG)) _ _ _ Hbf.wire $$ Hpp
  letI : MemStorReg etcdDistGF := ⟨γr⟩
  ihave #Hnb0 : Perennial.EtcdGrove.nodeBoot c.γ.cl srvClusterN (distPs d) (distCtxs d) (memberIdD d i) $$ []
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
  have Hcmp := bootCfg_of_kvCongr Hd hcret hcg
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
  have hidG : bootGo.id (memberCfg (configOf d m cl) lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ = memberIdD d i := by
    unfold bootGo.id; exact hid
  have hvsγ : ({ c.γ with reg := γr } : SrvRaft).vs = distPs d := hvs
  have hγboot : ({ c.γ with reg := γr } : SrvRaft).boot = LogEntry.toEntries bl 0 := Hγb.1
  have hbootlog : BootLog (distPs d) (distCtxs d) bl := Hbf.boot
  have hlmρ : ρ.rd.kv.lm = lm := hklg'.trans hklg
  have hbootLease : lease.bootCfg (GF := etcdDistGF) ρ.rd.kv.lm lm ρ.rd.kv.au := by
    exact leaseBootCfg_at_lx (GF := etcdDistGF) Hd hlx hlmρ (hau'.trans hcau) h3
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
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
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ({ c.γ with reg := γr } : SrvRaft).vs ∧ pid ≠ memberIdD d i ∧ go!"http://" ++ a ∈ dirD d pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh (memberNet (hG := hG) c.net (dirD d) c.γ c.γk))) $$ []
  · imodintro
    iintro %pid %a %ha
    iapply (peerFactAt c.net c.γ c.γk d pid a ha.2.2)
    iexact Hpaf
  have htok : (memberCfg (configOf d m cl) lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)).InitialClusterToken'
      = d.token := rfl
  ihave #Hbnet : ∃ H : http.HttpNet etcdDistGF, bootNetOk H (memberCfg (configOf d m cl) lg
      cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iapply (bootNetOk_of_bootRTOk { c.γ with reg := γr } (memberCfg (configOf d m cl) lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        (⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ : BootURLs) (by rw [htok, hps]; exact hvsγ))
    rw [hidG, htok, hdir]
    iunfold bootRTOk
    iexists memberNet (hG := hG) c.net (dirD d) c.γ c.γk
    isplitr
    · iexact Hpeers
    iapply noProxyEnv_http $$ Hnp
  ihave Hsp0 := spenderRun_open (γ := c.γ) ρ (memberIdD d i) (memberDataNU c d bl i).γr γr hcg hraft $$ [Hsp]
  · iExactEq Hsp; rfl
  iapply wp_notCrashed_acc _ _ rfl
  try imodintro
  iintro Hnc
  imod fresh_spender_at c d bl i a ⟨fl, lctx, nh, gs, th, cr⟩ γds ρ.rd.raft ρ.rd.kv (memberIdD d i)
    $$ [$Hds $Hsp0] Hnc with ⟨Hnc, Hds, Hspn⟩
  imodintro; iframe Hnc
  -- Use the same pinned member for the node lend and the constructor.
  have hLend := facadeI_codeRLend_at c d bl i im pB (W64 0) X R ⟨fl, lctx, nh, gs, th, cr⟩ rfl
  have hNS := Perennial.EtcdGrove.NewServer.wp_proofFreshGuarded (G := G) (π := π)
    c d bl i a hcw ⟨fl, lctx, nh, gs, th, cr⟩ h3 hb
    zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onH
    srv_uber_kit_on
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
    rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain
    lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote
    lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size
    backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock
    backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term
    EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState
    srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries
    srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process
    EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot
    backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get
    bootstrappedServer.wp_Close
    backend.backend.wp_LockForSafeRangeDelete
    backend.backend.wp_UnlockForSafeRangeDelete
    backend.batchTxBuffered.wp_UnsafePut EtcdServer.wp_Compact
    raftNode_of_StartNode_law_holds srvTermPos_of_cluster_holds wp_clusterRestLaw membership.RaftCluster.wp_MembersMem
    bootstrappedServer.wp_CloseTag hLend
  have HbFok : bootFreshOk (memberCfg (configOf d m cl) lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := γr } := by
    refine ⟨by unfold bootGo.idRaftOk; rw [hidG]; exact Hidr, hune, hplain, Hfips, by rw [htok]; exact hiok,
      by rw [htok, hps]; exact hvsγ, ⟨bl, by rw [htok, hps, hctxs]; exact hbootlog, hγboot⟩, hwd⟩
  have Hmem0 : memBoot ({ c.γ with reg := γr } : SrvRaft).boot = bootGo.memMap
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      (memberCfg (configOf d m cl) lg cluster pu cu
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
  ihave Hnboot : Perennial.EtcdGrove.nodeBoot ({ c.γ with reg := γr } : SrvRaft).cl srvClusterN ({ c.γ with reg := γr } : SrvRaft).vs
      (distCtxs d) (memberIdD d i) ∗ nodeVacantA ({ c.γ with reg := γr } : SrvRaft).cl (memberIdD d i) x $$ [Hvac]
  · isplitr
    · rw [hvsγ]; iexact Hnb0
    iExactEq Hvac
    rw [hClId.1, hClId.2]
  ihave #Hro : bootCfgRO (memberCfg (configOf d m cl) lg cluster pu cu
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
  ihave #HrowsBox : iprop(□ R.rows ⟨fl, lctx, nh, gs, th, cr⟩) $$ []
  · imodintro; iexact Hrows
  iapply (hNS (memberCfg (configOf d m cl) lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := γr } (memberIdD d i)
      (distCtxs d) ρ (env₀ γmv ⟨gst, gcr, slog, gnl⟩ rev (srvApi.kvNx ρ.rd)) (2 ^ 48 - 1)
      (fun _ => srvFloorFacts slog) (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (dirD d) γsd lm γl γa
      γw γds γc γmt γma γh γp γcl γst γil x dd0
      (memberSdL (G := G) γsd ⟨fl, lctx, nh, gs, th, cr⟩ γf) γf rfl
      hidnz hraft rfl (by show c.γ.rule = _; exact Hγb.2) (fun h => absurd h hns)
      (by rw [hc0', hc0]) (by rw [hch', hch]) (by rw [hlog', hlog])
      (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
      (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default Hcmp rfl Htb Hrb48 HrbN
      (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl) hpfx rfl ⟨fgp, Hfgp, rfl⟩
      Hdok (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm) (etcdURLsFit_httpURL m.peer Hpf)
      (etcdURLsFit_httpURL m.client Hcfit) (nameFits_of m.name HnL) (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hcg hlt).1
        (etcdstart.memberLtOk_of_kvCongr hcg hlt).2) (by rw [hvsγ]; exact Hbc)
      (memberCfg_tokenOk _ _ _ _ _ _)
      hbootLease
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
      HwbN hClId.1 hClId.2 hCfgOk (hDn _) HbFok hidG.symm (by rw [htok]; exact hctxs.symm)
      (by rw [htok]; exact hdir.symm) Hmem0)
    $$ [Hγa' Hlh Hls Htok Hws Hds Hbpre Hth Hts Hreg Hnboot Hsh Hwt Hspn Hkvs Hcok2 Hrev Hrdn Hlw HilFlag]
  · iframe Hbnet Hγa' Htok Hro Hws Hds Hmi Hbpre Hcell Hth Hts Hnboot Hsrl Hidc Hpfxi HNZ0 Hpmint
      Hrdctx Hsh Hwt Hspn Hcok2 Hrdn Hlw HilFlag Hnet Hpao Hcci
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
    · iexact HPf
    isplitr
    · iintro !>; iExactEq HrowsBox; rfl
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
    · iintro !> #Hav HdsO
      have hsdr := hRecv ⟨fl, lctx, nh, gs, th, cr⟩ γr γw γds γc γmt γma γp γst γf hRows'
      rw [hsd] at hsdr
      ihave #Hpf : (R.FD ⟨fl, lctx, nh, gs, th, cr⟩).pinF γds γf $$ []
      · iExactEq HPf; rfl
      ihave Hresult := hsdr $$ Hmi Hpf Hav [HdsO]
      · iExactEq HdsO; rfl
      iExactEq Hresult; rfl
    isplitr
    · ipureintro; exact Henv.underQuota
    isplitr
    · ipureintro; exact Henv.disk
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  iintro !> %srv %err Hres
  icases Hres with (⟨%Hse, Htok⟩ | ⟨%Herr, Htok, %gBoot, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %i0, %h,
    %p, %key, %HE, #Hil, HQo, HQs, Hstk, Hwb, #Hlive, #HreadySnap, Hbg, Hserve, Hsv, Hmon, Hraw, Hrc, #Hnm, Htokp, Hslots, Hli, Htag, Hcca, #Hauth, #HtokReg, #Hroot, Hkeep⟩)
  · iapply HΦ'
    ileft
    iframe Htok
    ipureintro; exact Hse.2
  -- (#99 boot6) the corruption checks' resources, from the post's raw materials and serving stock
  -- (`srvCorruptRes_initCheck`, as the restart arm): the running monitors' for the row, and the initial check, which
  -- borrows a store token from the stock and gives it back before the row is built (valid at either `Exist` answer)
  have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
    ⟨by rw [hraft], by rw [hc0', hc0], by rw [hch', hch], by rw [hlog', hlog]⟩
  icases (BI.persistent_entails_left (lease.srvInv_peerRt srv E _)) $$ Hli with ⟨Hli, #Hprt⟩
  -- (#99 boot7) the storage facts of `srvCheckFacts`, kept from the built row (walx's `srvBuiltRCL_storage`)
  icases CorruptionCheck.srvBuiltRCL_storage (by rw [hch', hch]; rfl) $$ Hbg with ⟨Hbg, #Hst⟩
  icases Hst with ⟨#Hai, #Hsi⟩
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
  icases CorruptionCheck.srvCorruptRes_initCheck (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf (1 : Qp).half.half $$ [Hraw Hstk] with ⟨Hcres, Hic⟩
  · iframe Hcf Hraw Hstk
  have hLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold srvLevelK srvRevokeK etcdThreads; omega
  iapply HΦ'
  iright
  isplitr
  · ipureintro; exact Herr
  iframe Htok
  iexists ρ, env₀ γmv ⟨gst, gcr, slog, gnl⟩ rev (srvApi.kvNx ρ.rd), γl
  isplitr
  · ipureintro
    refine ⟨⟨Robust.serveCongrAt.of_reg c d.cfg.auth withRaft ρ ?_ (by rw [hraft]), hmemOf⟩, trivial⟩
    exact server.kvServeCongr.of_hist d.cfg.auth ρ (c.view d.cfg.auth) hcg hhist
      (by rw [hraft]; rfl) (by rw [hraft]; exact hrlog) (by rw [hraft, hc0', hc0]; exact Int.le_refl _)
      (by rw [hraft]; rfl)
  iright
  iapply Hic
  iintro Hstk
  simp only [Robust.MemberDiskI.built, builtI, memberGuarded_built]
  iunfold builtPinned
  ileft
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res_pooled srv E ρ.rd
      (memberCfg (configOf d m cl) lg cluster pu cu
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
  iunfold builtRFFreshPinned
  iexists γw, γds, γf, (memberCfg (configOf d m cl) lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)),
    γa, gBoot, γA, ci, TM, E, γrn, b, γk, τ, i0, h, γil, p, key
  isplitr
  · ipureintro
    refine ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, HE.1, HE.2.1, HE.2.2.1, HE.2.2.2.1, ?_, ⟨trivial, hau'.trans hcau⟩⟩
    rw [HE.2.2.2.2]
    exact ⟨⟨γr, hγ⟩, hRows'⟩
  iframe Hil Hauth HtokReg Hroot HmonR
  iframe Hwb Hlive Hserve Hsv Hrc Hnm Htokp Hslots Hli Htag Hcca
  isplitl [HQo]
  · iExactEq HQo; rfl
  isplitl [HQs]
  · iExactEq HQs; rfl
  isplitr; · iExactEq HreadySnap; rfl
  isplitl [Hbg]
  · iExactEq Hbg; rfl
  isplitl [Hlgm]
  · iunfold srvMonitorCfg
    iframe Hmc Hmd Hmf Hlgm Hmw
  iExactEq Hkeep; rfl

/-- `newServerFresh_law_guarded_lx` at the deployment's own lease mode. -/
theorem newServerFresh_law_guarded [π : NetProtoGS] (a : Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlm : lmOf d = lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth :=
  newServerFresh_law_guarded_lx c d bl i a hcw hsd Hd hcret hb Henv (Or.inr hlm) hprefix hSO Hfips hCL

end X04

/-- Both startup paths serve the selected client address. They return a
reader for this backend and identify the Raft log used by the service. -/
theorem Stage1.liveLaws [π : NetProtoGS] (c : ClusterNames) (d : Deployment)
    (bl : List LogEntry) (i : Nat) (Addr : IProp etcdDistGF)
    (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) (pub : Bool := decide (lm ≠ .none)) (backup : Bool := false) :
    Robust.MemberDiskI.Laws (ImgR.IB (Stage1.realRGuarded (G := G) d π bl c i))
      c d bl i d.cfg.auth lm Addr (some (if backup then X04.backupAt c else etcd_dist.server.liveDfAt)) pub (wt := false) := by
  let a := Stage1.inputs Stage1.seamsX π bl c d i
  apply laws_imgR (Stage1.realRGuarded (G := G) d π bl c i) c d bl i
  exact X04.hypsGuarded_lx c d bl i a Hd hcret hb Henv hlx hprefix hs hCL Addr true
    (X04.newServerFresh_law_guarded_lx c d bl i a (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) Hd hcret hb Henv hlx hprefix hs Hfips hCL Addr true) pub backup

end member
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The #99 premises at every dist machine's instances** (#99 boot6, 2026-12-19; the lead's ruling): `corruptLinks.law`
(`CorruptLaws.lean`) at the boot's instances and any heap. A hypothesis of the crash boot theorems on the #99 branches
only, up to `etcdBootCOff_retention`/`_mono`/`_revocable`; THE LANDING GATE: `corruptLinks_law_holds` must discharge
it before #99 lands. -/
abbrev distCorruptLinks.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF),
        letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; CorruptionCheck.corruptLinks.law (GF := etcdDistGF)

/-- The two boot paths and all client machines, parameterized by the RPC
server proof for the deployment's auth mode. -/
theorem etcdBootCMode_of_serve (au : Bool) (lm : lease.Mode)
    -- (#99 boot6) the #99 premises, bundled (`CorruptLaws.lean`; the landing gate)
    (hCL : distCorruptLinks.law)
    (hServe : ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
        Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) au lm) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = au ∧ lmOf d = lm) := by
  intro _ _ _ _ _ _ _ _ _ d Hd Hcls σs σc σn Hp Hfips Hmux G hb
  obtain ⟨hlegacy, Hcls⟩ := Hcls
  have he : EtcdEnv d := by
    obtain ⟨_, _, h, _⟩ := Hp
    exact h
  refine etcdBootCMode_R_retention (wt := false) d Hd hlegacy Hcls.2 σs σc σn Hp Hfips Hmux hb
    (fun π boot c i => ImgR.IB (Stage1.realRGuarded (G := G) d π boot c i))
    ?_ ?_ (hCL (G := G))
  · intro π bl c i hcret hprefix hs
    let a := Stage1.inputs Stage1.seamsX π bl c d i
    apply laws_imgR (Stage1.realRGuarded (G := G) d π bl c i) c d bl i
    exact X04.hypsGuarded c d bl i a Hd hcret hb he Hcls.2 hprefix hs
      (hCL (G := G))
      (X04.newServerFresh_law_guarded c d bl i a (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) Hd hcret hb he Hcls.2 hprefix hs Hfips (hCL (G := G)))
  · intro π L
    rw [Hcls.1]
    exact hServe L

theorem etcdBootCNone_of_serve (au : Bool)
    (hCL : distCorruptLinks.law)
    (hServe : ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
        Serve_dist.specAtNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) au) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = au ∧ lmOf d = .none) := by
  exact etcdBootCMode_of_serve au .none hCL hServe

/-- Both startup paths accept the deployment's configured compactor. -/
theorem etcdBootCOff_retention
    -- (#99 boot6, 2026-12-19; the lead's ruling) the #99 premises, bundled (`CorruptLaws.lean`): a hypothesis on the
    -- #99 branches only, until `corruptLinks_law_holds` discharges it (THE LANDING GATE)
    (hCL : distCorruptLinks.law) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = false ∧ lmOf d = .none) := by
  apply etcdBootCNone_of_serve false hCL
  intro _ _ _ _ _ _ _ _ _ G π L
  exact Serve_dist.offNone_of_canon (hG := ⟨G, atCtx L⟩) (Stage1.hServe L)

/-- Stage 1 boot for the deployed member, with both startup paths supplied. -/
theorem etcdBootCOff_real [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment)
    (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (hCL : distCorruptLinks.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  exact etcdBootCOff_retention hCL d Hd ⟨hlegacy, Hcls.1, Hcls.2.1⟩ σs σc σn Hp Hfips Hmux

end Perennial.EtcdGrove.etcd_dist.Skel
end
