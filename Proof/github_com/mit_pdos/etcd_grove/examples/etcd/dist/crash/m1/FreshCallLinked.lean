/-
**`NewServer` at a member's first start, for either start code** (`p2-su-mlaw`, 2026-12-24): `X04.fresh_callE`, the proof of
`X04.newServerFresh_law_guarded_lx` (`FreshLawGuardedLinked.lean`, which derives its text from this) from `codeFresh` to
`server.newServerAt` (`NewServerStep.lean`): any server configuration of the member with the initial cluster, any predicate `Er`
of the error the constructor's `NewServer.specFreshGuardedErr` gives. Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerFreshGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshExistStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.NewServerStep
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

/-- **`NewServer` at a first start**, the initial cluster in the configuration: an error `Er` holds of, or the built member. -/
theorem fresh_callE [π : NetProtoGS] (a : Inputs) (Er : GoInterface → IProp etcdDistGF) (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop)
    (hTn : ∀ tls, transport.tlsNone tls → T tls)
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
    (Addr : IProp etcdDistGF) (withRaft : Bool) (rb : Bool)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (h3 : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hNS : NewServer.specFreshGuardedErr T Er c d bl i a L (member c d bl i (pinInputs a))
      (memberSdL (G := G) (memberDataNU c d bl i).γsd)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d bl i Addr -∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen -∗
      noProxyEnv (hG := hG) -∗ threadTok -∗
      (if lm = .revocable then iprop(codeFresh (member c d bl i (pinInputs a)) L ∗
          spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)))
        else codeFresh (member c d bl i (pinInputs a)) L) -∗
      server.newServerAt Er
        (fun srv ρ E₀ γl => builtPinned c d bl i π a L srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) cv lg (d.members.map peerOf) (Robust.serveMemberAt c d.cfg.auth withRaft) true rb) := by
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
  iintro #Hpkg #Hzlg #Hcfg Hdf #Hcf #Hnp Htok
  have γmv : mvcc.api.MvccName := Classical.choice hnn.1
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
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
  iunfold server.newServerAt
  iintro %cfg %Φ' #Hsc HΦ'
  iunfold server.srvCfgIs at Hsc
  icases Hsc with ⟨%o, %cluster, %token, %pu, %cu, %fgp, %bch, %Hsc, #Hcl, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc⟩
  obtain ⟨Hcfgeq, HoOk, Hfgp, Hct⟩ := Hsc
  iunfold server.srvCfgCluster at Hcl
  simp only [↓reduceIte]
  icases Hcl with ⟨%M, %hM, #Hclm, #Hsls⟩
  obtain ⟨rfl, Hdom⟩ := hM
  subst Hcfgeq
  have hCfgOk : R.cfgOk (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp)) :=
    hCfg m cl lg cluster pu cu (server.gateI fgp) hm
  have hwd : (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp)).DedicatedWALDir' =
      srvWalDirOf (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp)).DataDir' :=
    srvWalDirOf_lit _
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
  have Hcmp : v3compactor.bootCfg o.compactorMode d.cfg.retention ρ.rd.kv.cret := by
    have h := bootCfg_of_kvCongr Hd hcret hcg
    by_cases h0 : d.cfg.retention = W64 0
    · exact v3compactor.bootCfg_off _ _ _ h0
    rw [ite_eq_right h0] at h
    rw [HoOk.mode h0]; exact h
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
  have hidG : bootGo.id (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp))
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
  have htok : (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp)).InitialClusterToken'
      = d.token := rfl
  ihave #Hbnet : ∃ H : http.HttpNet etcdDistGF, bootNetOk H (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iapply (bootNetOk_of_bootRTOk { c.γ with reg := γr } (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp))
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
  have HbFok : bootFreshOk (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := γr } := by
    refine ⟨by unfold bootGo.idRaftOk; rw [hidG]; exact Hidr, hune, hplain, Hfips, by rw [htok]; exact hiok,
      by rw [htok, hps]; exact hvsγ, ⟨bl, by rw [htok, hps, hctxs]; exact hbootlog, hγboot⟩, hwd⟩
  have Hmem0 : memBoot ({ c.γ with reg := γr } : SrvRaft).boot = bootGo.memMap
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp)).InitialClusterToken' := by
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
  ihave #Hro : bootCfgRO (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp))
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
  iapply (hNS (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp))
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
      (memberCfg_tokenOk (configOf d m cl) lg cluster pu cu (server.gateI fgp))
      hbootLease
      (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl HoOk.noTLS rfl rfl rfl) ⟨rfl, HoOk.noDiscovery, HU8, dirFits_memberDataDir m.name HnL⟩
      HwbN hClId.1 hClId.2 hCfgOk (hDn _) HbFok hidG.symm (by rw [htok]; exact hctxs.symm)
      (by rw [htok]; exact hdir.symm) Hmem0 (hTn _ HoOk.noTLSN))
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
    · ipureintro; exact Henv.disk
    ipureintro; exact (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl HoOk.noTLS rfl rfl rfl).1
  iintro !> %srv %err Hres
  icases Hres with (⟨%Hn, He, Htok⟩ | ⟨%Herr, Htok, %gBoot, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %i0, %h,
    %p, %key, %HE, #Hil, HQo, HQs, Hstk, Hwb, #Hlive, #HreadySnap, Hbg, Hserve, Hsv, Hmon, Hraw, Hrc, #Hnm, Htokp, Hslots, Hli, Htag, Hcca, #Hauth, #HtokReg, #Hroot, Hkeep⟩)
  · iapply HΦ'
    ileft
    iframe He Htok
    ipureintro; exact Hn
  -- (#99 boot6) the corruption checks' resources, from the post's raw materials and the stop's keep
  -- (`srvCorruptRes_initCheck`, as the restart arm): the running monitors' for the row, and the initial check, which
  -- borrows a store token from the keep and gives it back before the row is built (valid at either `Exist` answer)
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
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf
      (srvStop.keepL_borrow (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1.2.2.2.2.2.2 _ _ _ _ _ _)
      $$ [Hraw] Hkeep with ⟨Hcres, Hic⟩
  · iframe Hcf Hraw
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
  iintro Hkeep
  iunfold builtPinned
  ileft
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
      (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp))
      (server.gateI fgp) bch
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
  iexists γw, γds, γf, (memberCfgAt (configOf d m cl) lg o cluster (configOf d m cl).Token' pu cu (server.gateI fgp)),
    γa, gBoot, γA, ci, TM, E, γrn, b, γk, τ, i0, h, γil, p, key
  isplitr
  · ipureintro
    refine ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, srvWalDirOf_lit _⟩, rfl, HE.1, HE.2.1, HE.2.2.1, HE.2.2.2.1, ?_, ⟨trivial, hau'.trans hcau, srvWalDirOf_lit _⟩⟩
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

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
