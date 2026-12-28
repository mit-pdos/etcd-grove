/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/MainLogger.lean` (N5, `notes/etcd-dist-plan.md`
§19). Lean-first (no Rocq counterpart).

`MainLogger(c, lg)` on member `i`'s machine: `proxyEnvSet()` (its `false` gives `noProxyEnv`) and `inCluster(c)`
return at once otherwise. Member `i`'s share of the start (`memberShareD`) unpacked as putgetK's member does
(`putgetk/Member.lean`): its `memberBoot` from its slice (`etcdstart.memberBoot_of_slice`, at the member's record
`{ c.γ with reg := c.reg id }`), `bootstrap`'s contract from the interim axiom (`bootPremiseDist_of_specDist`, what
Go computes at its URLs `BootGoD`), the request names' KV names `kvCongr` to the cluster's view's (O1 option B,
`notes/etcd-dist-plan.md` §18.3, no publication). `serverConfig(c, lg)`'s
configuration (`memberCfg`, auth off) to `NewServer` on a member machine (`NewServer.specG_dist` at the deployment's
setting off and the share's compaction mode; no-mode N3 m5a: the member built at `.on (c.au id)`, its fresh auth names
`Hγa` from the share's `memberNamesShare`; the member's network `memberNet c.net (dirD d) c.γ c.γk`, its HTTP side from the start's
`peerAddrFactsAt`, `netHttpOk_of_facts`; the
member's lessor at `c.ls id`, its half and slot from the share's `memberNamesShare`; `etcdURLsFit` from the
deployment's `addrOk`), its post made `memberBuiltL` (as `etcdstart.newServerMode`) and split (`memberBuiltL_split`)
before `s.Start()` (`wp_Start_builtL`); `net.Listen` at the member's own peer address (its `httpProtoAtG`), etcd's peer handler served on
it by a goroutine (`NewPeerHandler_dist`, `PeerServe_dist`); `<-s.ReadyNotify()` (the broadcast idiom's receive);
`etcdstart.Serve` on a member machine (`Serve_dist`, at the view's lessor `c.ls id` and the start's lease mode `lm`);
`holdForever()` does not return.

Two branches on the deployment's auth mode (#50 F7 S2 step 4). Auth off: as above (`memberCfg_off`). Auth on: the
member's `memberBootOn` (`memberBootOn_of_slice`; no compactor, `ClusterOk`'s last conjunct; in the revocable mode no
lease expiring, the scope's premise), `NewServer` at auth on with the member's auth names `c.au id` (`Hγa`), its post
made `memberBuiltOnL` (no TLS identity: `memberCfg` leaves `ClientCertAuthEnabled` false) and split
(`memberBuiltOnL_split`) before `s.Start()` (`wp_Start_builtOnL`), and `Serve_dist` at the view `c.view true`
(distinct auth names from the start's `NamesInj`, the request names' history the view's).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.proxyEnvSet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.inCluster
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.serverConfig
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.holdForever
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PeerServeDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify
public import Spec.net.ListenProto
public import Spec.google_golang_org.protobuf.proto.MarshalBootConfChange
public import Proof.go_etcd_io.raft.v3.BootMarshal
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.AllocN
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberSplit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberBuiltK
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVMemberSrc

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 6400000 in
theorem MainLogger.wp_proof
    (hWR : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG))
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_NewServer_dist : ∀ [π : NetProtoGS] (on : Bool), NewServer.specG_dist (GF := GF) (hG := hG) on)
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_ReadyNotify : EtcdServer.ReadyNotify.spec (GF := GF) (hG := hG))
    (wp_Serve_dist : Serve_dist.spec (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    -- (#102 item 9) the member's health endpoints
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG))
    (wp_Alarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG))
    (wp_MarshalBoot : proto.MarshalBootConfChange.spec (GF := GF) (hG := hG))
    (wp_bootstrap_dist : ∀ [π : NetProtoGS] [MemStorReg GF],
      _root_.Perennial.EtcdGrove.bootstrap.specDist (GF := GF) (hG := hG))
    -- (#85 fsCtx, 2026-12-10) the program's file-extension instances with `FsNoErrAll` (`bootstrap.specDist`'s premise)
    (hFsCtx : bootFs.fsCtx.law (GF := GF))
    (hne : mvcc.api.names_nonempty.law)
    -- (#99 boot6, 2026-12-19) `restart := wal.Exist(cfg.WALDir())` before `NewServer` (f8b106da6e0): `WALDir()`, the
    -- checker's accessor, `Exist` on the fresh areas; the running hash monitors' resources from `NewServer`'s raw
    -- materials: the #99 premises (`corruptLinks.law`, `CorruptLaws.lean`)
    (wp_WALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG))
    (hEx : existBefore.fresh.law (GF := GF) (hG := hG))
    (hCL : CorruptionCheck.corruptLinks.law (GF := GF) (hG := hG))
    -- (#99, helper "http", 2026-12-19) mvcc's `persistent.law`, for the peer hashKV route's interim answer source
    -- (`hkvAnsSrc_trivial`)
    (hMvccP : mvcc.api.persistent.law (GF := GF) := by exact mvcc.api.mvccApi_persistent_law_holds) :
    MainLogger.spec (GF := GF) (hG := hG) := by
  intro CS π TB RB cv lg d i m ps ctxs boot lm Hwf Hm Hfips Hmux Hbf Hbgo Hrun HLv Hrf Hdbo Hms
  have Htb : threadBound GF ≤ 2 ^ 28 := TB.threadBound_le
  have Hrb48 : receiptBound GF ≤ 2 ^ 48 := RB.receiptBound_le
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  wp_start_folded as ⟨#Hzlg, Htok, #Hcfg, %Hvoff, #Hover, Hwa, Hshare⟩
  -- the configuration: member `i`'s
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m', %Hm', #Hcl⟩
  obtain ⟨Hm'', Hcv⟩ := Hm'
  obtain rfl : m = m' := Option.some.inj (Hm.symm.trans Hm'')
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  -- the deployment's pure facts
  obtain ⟨-, Hnnd, Hnok, Hmlen, Hnlen⟩ := Hwf.members
  simp only [typed.maxMembers] at Hmlen
  have HnL : m.name.length ≤ 200 := by
    have h := Hnlen m (List.mem_of_getElem? Hm); unfold typed.maxNameLen at h; exact h
  obtain ⟨Hidnd, H0⟩ := Hwf.idsNodup
  have Hdok : netDirOk (dirD d) := dirD_ok Hwf
  -- the share of the start
  icases Hshare with ⟨%c, #Hcap, Hshare⟩
  iunfold memberShareD at Hshare
  icases Hshare with ⟨%cret, %Hsh, #Hcf, #Hpaf, Hsl, #Hat, Hnames, -⟩
  -- the member's lessor name's half and slot (`NewServer_dist`'s `Hlslot`), and its auth names (`Hγa`, auth on)
  iunfold memberNamesShare at Hnames
  icases Hnames with ⟨Hlh, Hlslot, Hau⟩
  obtain ⟨Hcok, Hbcfg, Hinj⟩ := Hsh
  obtain ⟨hvs, hrule, hboot, hc0, hch, hlog, hiss, hwn, hfs, hgen, hkr, hklg, hpo, hns, hgps, hcau, hlt⟩ := Hcok
  -- (#99 boot8) the cluster's chain compacts (the peer hashKV contract's source, `hkvAnsSrc_member`)
  have hcc0 : apply.chainCompacts c.γk.ch0 = true := by rw [hch]; rfl
  iunfold memberAddrD at Hat
  rw [members_getD d i m Hm]
  generalize hidm : d.ids.getD i (W64 0) = idm
  have hidm' : idm = memberId (go!"http://" ++ m.peer) d.token := by
    rw [← hidm]; exact ids_getD d i m Hm
  have hidmem : idm ∈ d.ids := by rw [hidm']; exact List.mem_of_getElem? (ids_getElem? d i m Hm)
  have Hdir : go!"http://" ++ m.peer ∈ dirD d idm := by rw [hidm', dirD_self d Hidnd i m Hm]; simp
  -- (#102 item 9) the health address's protocol, beside the client address's
  iunfold withHealth at Hat
  icases Hat with ⟨#Hat, #Hha0⟩
  ihave #Hha : healthAddrPlain d.cfg.auth m.health $$ []
  · have e : healthOf d idm = m.health := by rw [hidm']; exact healthOf_member d Hidnd m (List.mem_of_getElem? Hm)
    rw [← e]; iExactEq Hha0; rfl
  -- the member's addresses within etcd's URL bounds (`NewServer_dist`'s `etcdURLsFit`), from the deployment's
  -- `addrOk` (one URL per member, `http://` and the address)
  have Hmm : m ∈ d.members := List.mem_of_getElem? Hm
  have Hpf : addrFits m.peer := by
    refine etcd_dist.addrOk_addrFits (Hwf.addrs.2 m.peer ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hcf : addrFits m.client := by
    refine etcd_dist.addrOk_addrFits (Hwf.addrs.2 m.client ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hbc : rafthttp.bootCfg (dirD d) ps := rafthttp.bootCfg_of_le _ ps
    (fun f => by rw [dirD_ne_nil Hwf, Hbgo.perm.mem_iff])
    (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
  obtain ⟨Hpfxnd, -, -⟩ := idPfxsOf_ok d.ids Hwf.idsLow.1 Hwf.idsLow.2
  have Hx : xsOf d.ids c.idx (idPfxOf (W16 (uint.Z idm))) = (c.idx idm).slog :=
    xsOf_at _ _ Hpfxnd _ hidmem
  have hblen : boot.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
  have Hbl : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen, ids_length]; omega
  -- `proto.Marshal`'s bytes at the bootstrap log's conf changes
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec wp_MarshalBoot _ _ _ Hbf.wire $$ Hpp
  -- the member's bootstrap contract, given the round tripper's, from the interim axiom
  ihave #Pesrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨Nat.le_trans TB.threadBound_le (by decide)⟩
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨Nat.le_trans RB.receiptBound_le (by decide)⟩
  obtain ⟨Hidr, HU⟩ := Hbgo.go (gmOf m) idm (by rw [hidm']; exact gms_zip_mem d i m Hm)
  ihave #Hbp := bootPremiseDist_of_specDist wp_bootstrap_dist hFsCtx (2 ^ 48 - 1) ps
      (LogEntry.toEntries boot 0) ctxs (dirD d) d.token (gmOf m).Name' (urlsN (gmsD d) (gmOf m)) idm Hfips
      Hidr HU ⟨boot, Hbf.boot, rfl⟩ $$ Pesrv
  -- (#84 S4) the member's network names: the cluster's stream registry `c.net`, the directory and its raft names
  -- (`memberNet`), the start's peer address facts at them (`peerFactAt`): its own peer address and every other peer's
  obtain ⟨γn, hγn⟩ : ∃ γn : NetNames GF, γn = memberNet (hG := hG) c.net (dirD d) c.γ c.γk := ⟨_, rfl⟩
  have HγnN : γn.N = srvNet ({ c.γ with reg := c.reg idm } : SrvRaft) := by rw [hγn]; rfl
  have Hγndir : γn.dir = dirD d := by rw [hγn]; rfl
  have Hγn0 : γn.N = srvNet ({ c.γ with reg := c.reg idm } : SrvRaft) ∧ γn.dir = dirD d := ⟨HγnN, Hγndir⟩
  ihave #Hown : http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) $$ []
  · rw [hγn]
    iapply (peerFactAt c.net c.γ c.γk d idm m.peer Hdir)
    iexact Hpaf
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ({ c.γ with reg := c.reg idm } : SrvRaft).vs ∧ pid ≠ idm ∧ go!"http://" ++ a ∈ dirD d pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh γn)) $$ []
  · imodintro
    iintro %pid %a %ha
    rw [hγn]
    iapply (peerFactAt c.net c.γ c.γk d pid a ha.2.2)
    iexact Hpaf
  -- the member's `memberBoot`, from its slice
  have γm : mvcc.api.MvccName := Classical.choice hne.1
  cases hau : d.cfg.auth
  · -- auth off (the members serve without a token provider)
    rw [hau] at hcau
    -- (#90 pg13) the slice's registration right, for `memberBoot`'s carried wand
    iunfold memberSliceOf at Hsl
    icases Hsl with ⟨Hsl, Hspr⟩
    ihave Hspr := etcdstart.spWand_intro idm (lm = .revocable) $$ Hspr
    imod (etcdstart.memberBoot_of_slice c.γ ps ctxs (LogEntry.toEntries boot 0) (c.reg idm)
        c.issued c.cnt c.wn c.fs c.gen c.γk (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog)
        idm γm (c.idx idm) (c.cok idm) (c.rev idm)
        (xsOf d.ids c.idx (idPfxOf (W16 (uint.Z idm))))
        Hx hiss hwn hfs hgen hc0 hch hlog hcau hvs lm Hrun hklg (fun h => hgps idm hidmem h)
        hpo rfl hns {} hlt) $$ Hmarsh Hcf Hsl Hspr with ⟨%ρ, %Hρ, Hmb⟩
    -- the request names' KV names agree with the cluster's view's
    have Hcg : kvCongr ρ.rd.kv c.view.kv := Hρ.2.2.2.2.2
    have hcr : ρ.rd.kv.cret = cret := by
      obtain ⟨-, -, -, -, -, -, -, h, -⟩ := Hcg; rw [h]; exact hkr
    ihave #Pes : isPkgInit (PROP := IProp GF)
        pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
    · iPkgInit
    ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
    · iapply context.isClosedchanInit_of_init
      iPkgInit
    -- (P4-11) the run through `MainLogger.wp_proofRunC` at `K = false` and the view's lessor `c.ls idm`: the `Serve` step
    -- from `Serve_dist` (`memberUpLK_false`), the `NewServer` step from `NewServer_dist` (below)
    have hServe : ∀ γl, γl = c.ls idm → MainLogger.serveStepC (GF := GF) (hG := hG) false γl lg m idm lm c.view := by
      rintro γl rfl s ρ' E₀' γn' Hcg'
      wp_start_folded as ⟨#Hz, Hup, #Hpin, #Ha⟩
      wp_apply (wp_Serve_dist s m.client ρ' E₀' lg γn' idm c.view none (fun h => absurd h Bool.false_ne_true)) $$ [Hup]
        as %serr -
      · unfold callerSupplied; isplitr
        · iexact Hz
        isplitr
        · ipureintro; exact ⟨Hms, Hrf, HLv, Hcg', Or.inl rfl⟩
        isplitl [Hup]
        · -- the auth-off branch, at the view's lessor `c.ls idm` and mode `c.γk.lm = lm` (`ClusterOk`'s)
          simp only [ClusterNames.view, Bool.false_eq_true, ↓reduceIte, hklg]
          iapply memberUpLK_false $$ Hup
        isplitr
        · iapply kvWlIsM_none; iexact Hpin
        rw [← etcdAddrAt_eq_W]; iexact Ha
      iapply HΦ; itrivial
    iapply (MainLogger.wp_proofRunC wp_proxyEnvSet wp_inCluster wp_serverConfig wp_WALDir wp_CorruptionChecker wp_Start wp_ListenProto
        wp_NewPeerHandler_dist wp_PeerServe_dist wp_ReadyNotify wp_holdForever wp_HandleHealth wp_Alarms Hrb48 HLv Hmux false (· = c.ls idm)
        (configOf d m cl) lg d i m { c.γ with reg := c.reg idm } γn idm lm c.view HγnN Hγndir Hwf Hm Hdir hServe
        -- (#99 boot8, design (b)) the peer hashKV route's answer contract: the cluster's (`hkvMemberAns`), which the
        -- network claims (`memberNet_htie'`), its source from the row's request names (`memberOf`, `hkvAnsSrc_member`)
        (ReqOK := fun ρ => kvCongr ρ.rd.kv c.view.kv ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd)
        (hReq := fun _ h => h.1)
        (Hk := CorruptionCheck.hkvMemberAns ⟨c.γ, [], W64 0⟩ c.γk)
        (HγnHk := by rw [hγn]; exact etcd_dist.memberNet_htie' c.net (dirD d) c.γ c.γk)
        (hSrc := fun s E ρ ρ0 h he => hkvAnsSrc_member hMvccP _ _ s E ρ (by rw [he]; exact h.2) hcc0))
      $$ [Htok Hmb Hwa Hlh Hlslot Hau]
    · isplitr
      · iexact Hpkg
      isplitr
      · iexact Hzlg
      isplitl [Htok]
      · iexact Htok
      isplitr
      · iunfold configRepr
        iexists m
        isplitr
        · ipureintro; exact ⟨Hm, rfl⟩
        iExactEq Hcl; rfl
      isplitr
      · iexact Hown
      isplitr
      · iexact Hat
      isplitr
      · iexact Hha
      isplitr
      · -- (FIT (A) step 2) the cluster's workload pin, out of its facts
        simp only [ClusterNames.view]
        rw [← kvWlIsM_false]
        iapply (etcdstart.clusterFacts_pin c.γ c.γk c.issued c.cnt c.wn c.fs c.gen false)
        iexact Hcf
      isplitr
      · iexact Hover
      -- the `NewServer` step: `NewServer_dist` at auth off, its post made `memberBuiltLK false`
      iunfold MainLogger.nsStepC
      iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩ HΦe
      obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
      -- (#99 boot6) `restart := wal.Exist(cfg.WALDir())` on the fresh areas: `false`, the areas as they were
      wp_apply (hEx cfg) $$ [Hwa] as Hwa
      · rw [Hcfgeq, memberCfg_off (configOf d m cl) lg cluster pu cu _ hau]
        iapply memberCfg_bootRes
        iExactEq Hwa; rfl
      iapply HΦe
      iintro %Φ' HΦ'
      iapply wp_fupd
      rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ hau] at Hcfgeq
      subst Hcfgeq
      have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
        intro k hk
        have h := (Hdom k).1 hk
        rw [peerOf_names] at h
        obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
        exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
      have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
        ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
      ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
      · rw [← iuP_peerOf]; iexact Hsls
      have Hcmpcfg : v3compactor.bootCfg (if d.cfg.retention = W64 0 then go!"" else d.cfg.compactorMode)
          d.cfg.retention ρ.rd.kv.cret := by
        rw [hcr]
        by_cases h0 : d.cfg.retention = W64 0
        · exact v3compactor.bootCfg_off _ _ _ h0
        · simp only [h0, ↓reduceIte]; exact Hbcfg
      iunfold memberBoot at Hmb
      icases Hmb with ⟨%Hρb, %Hnsn, Hsp, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
        Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
      obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hslg, hrau, hmlt⟩ := Hρb
      have hblen' : ({ c.γ with reg := c.reg idm } : SrvRaft).boot.length ≤ 2 ^ 60 := by
        show c.γ.boot.length ≤ 2 ^ 60; rw [hboot]; exact Hbl
      have hrule' : ({ c.γ with reg := c.reg idm } : SrvRaft).rule =
          srvRule (W64 0) ({ c.γ with reg := c.reg idm } : SrvRaft).boot := by
        show c.γ.rule = srvRule (W64 0) c.γ.boot; rw [hboot]; exact hrule
      have Hbc' : rafthttp.bootCfg (dirD d) ({ c.γ with reg := c.reg idm } : SrvRaft).vs := by
        show rafthttp.bootCfg (dirD d) c.γ.vs; rw [hvs]; exact Hbc
      -- `NewServer` on a member machine, at auth off and the share's compaction mode, the member's lessor at `c.ls idm`
      ihave Hls : (ghostMapAuth (c.ls idm) (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot (c.ls idm))
          $$ [Hlh Hlslot]
      · isplitl [Hlh]
        · iexact Hlh
        iexact Hlslot
      -- (no-mode N3 m5a) the member's auth names `c.au idm` (the member is built at `.on (c.au idm)`)
      ihave Hγa : authNamesFreshD (GF := GF) (c.au idm) $$ [Hau]
      · iapply (authNamesFreshG_iff (c.au idm)).1
        iexact Hau
      -- (#84 S4) the member's network's HTTP side, from the start's peer facts
      ihave #Hnet : netHttpOk γn idm $$ []
      · rw [hγn]
        iapply netHttpOk_of_facts c.net c.γ c.γk d idm Hdok.1
        isplitr
        · iexact Hpaf
        iexact Hnp
      -- (lease 7(b) Phase B) every listed peer URL answers the raft protocol, for `NewServer`'s `#Hpao`
      ihave #Hpao : peerAddrsOk γn $$ []
      · rw [hγn]
        iapply peerAddrsOk_of_facts c.net c.γ c.γk d
        isplitr
        · iexact Hpaf
        iexact Hnp
      letI : MemStorReg GF := ⟨c.reg idm⟩
      have wpNS : NewServer.specG_dist (GF := GF) (hG := hG) false := wp_NewServer_dist false
      (try wp_auto)
      wp_apply (wpNS (memberCfg ({ Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token, CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount, CatchUp' := d.cfg.catchUp, Auth' := false, CorruptCheckTime' := d.cfg.corruptCheckTime, CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag, Quota' := d.cfg.quota } : server.Config)
            lg cluster pu cu
            (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
          { c.γ with reg := c.reg idm } idm ctxs ρ
          (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) (2 ^ 48 - 1)
          (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog) γn (dirD d) γd lm (c.au idm) (c.ls idm)
          hraft hrule' (fun h => absurd h Hnsn) hc0' hch' hrau hlog'
          (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
          (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
            simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
          v3rpc.maxTxnOpsOk_default Hcmpcfg hNx Htb Hrb48 HrbN
          hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdok (peerURLsDir_httpURL _ idm m.peer Hdok Hdir)
          (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcf) (nameFits_of m.name HnL)
          (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) Hbc'
          (memberCfg_tokenOk _ _ _ _ _ _)
          (lease.bootCfg_of_run hslg)
          (bootCfgOk_ofQ _ Hwf.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
          ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩ HwbN)
        $$ [Htok Hnboot Hids Hwtok Hsp Hidx Hcok Hrev Hnk Hlw Hreg Hsdir Hwa Hls Hγa] as %srv %err Hres
      · iunfold bootPremiseDist at Hbp
        iframe
        iframe #
        iframe %Hγn0
        isplitr
        · iExactEq Hfg; rfl
        isplitr
        · iExactEq Hflc; rfl
        isplitr
        · iapply Hbp
          · ipureintro
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Hurls, hvs, hrule, hboot⟩
          · iunfold bootRTOk
            iexists γn
            isplitr
            · iexact Hpeers
            · iapply noProxyEnv_http $$ Hnp
        isplitr
        · iExactEq Hzlg; rfl
        isplitr
        · ipureintro; exact Hvoff
        isplitr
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
        isplitl [Hreg]
        · iunfold memStorRegAuth; iExactEq Hreg; rfl
        isplitr
        · ipureintro; exact Hsloc
        isplitr
        · ipureintro; exact Hdbo
        -- (`Hγa`, the member's fresh auth names, framed above)
        ipureintro; exact (bootCfgOk_ofQ _ Hwf.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1
      icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, -,
        Hstk, #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, HCR, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, #Httl, #Hcca0, -, -, Hkeep⟩)
      · -- `NewServer` failed
        (try wp_auto)
        imodintro
        iapply HΦ'
        ileft
        isplitr
        · ipureintro; exact Herr
        iexact Htok
      subst Herr
      obtain ⟨HEa, -, HEam, HEl⟩ := HE
      -- `NewServer`'s post as `memberBuilt` (as `etcdstart.newServerMode`)
      -- (#99 boot7) the storage facts of `srvCheckFacts`, kept from the built row
      have hcc : apply.chainCompacts ρ.rd.kv.ch0 = true := by rw [hch']; rfl
      icases CorruptionCheck.srvBuiltG_storage hcc $$ Hbuilt with ⟨Hbuilt, #Hst⟩
      icases Hst with ⟨#Hai, #Hsi⟩
      ihave Hsb := isServerBuilt_of_gapM srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) _
          (2 ^ 48 - 1) $$ [Hbuilt Hgap]
      · iframe
      iunfold srvMonitorCfg at Hmon
      icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
      -- (#99 boot6) the running hash monitors' configuration, with the pool's stocks (`srvMonitorsRun_fresh`): the
      -- member's names those of the cluster's history (`memberBoot`'s, `ClusterOk`'s)
      have hmem : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
        ⟨by rw [hraft]; try rfl, hc0'.trans hc0.symm, hch'.trans hch.symm, hlog'.trans hlog.symm⟩
      ihave Hmr := CorruptionCheck.srvMonitorsRun_fresh hCL.1 γn (CorruptionCheck.hkvProtoLen_net γn) srv E (dirD d)
          ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmem (by rw [hγn]; exact etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk)
          (memberCfg ({ Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token, CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount, CatchUp' := d.cfg.catchUp, Auth' := false, CorruptCheckTime' := d.cfg.corruptCheckTime, CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag, Quota' := d.cfg.quota } : server.Config) lg cluster pu cu
            (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch rfl rfl (by simpa [memberCfg, configOf] using Hwf.checkPeriods.1) rfl HLv $$ [HCR Hstk]
      · iframe HCR Hstk
        isplitr; · iexact Pesrv
        isplitr; · iexact Hcci
        isplitr; · iapply lease.srvInv_peerRt; iexact Hlsrv
        isplitr; · iexact Hai
        isplitr; · imodintro; iexact Hsi
        isplitr; · iapply (CorruptionCheck.peerDirOk_of_addrs γn (dirD d) Hγndir Hdok); iexact Hpao
        iframe #
      ihave #Hlr : srvLeaseRd srv E lm $$ []
      · iapply srvLeaseRd_of_srvInv srv E lm true $$ Hlsrv
      -- (#84 part 2, B) the TLS fallback off: `memberCfg` leaves `ClientCertAuthEnabled` false
      ihave #Hcca0' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
      · iExactEq Hcca0 <;> rfl
      ihave Hmb : memberBuiltLR srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg γn idm
          (2 ^ 48 - 1) false lm (c.ls idm) $$ [Hmr Hsb Hserve Hsv Hlgm Hrc Htokp HServeR Hkeep]
      · iunfold memberBuiltLR
        iexists γA, ci, TM, E, γrn, b, _, γk, τ, c.au idm
        isplitr
        rotate_left
        isplitr
        · iexact Hwb
        isplitl [Hsb]
        · iExactEq Hsb; rfl
        isplitl [Hserve]
        · iexact Hserve
        isplitl [Hsv]
        · iexact Hsv
        isplitl [Hmr]
        · iexact Hmr
        isplitl [Hlgm]
        · iexact Hlgm
        isplitl [Hrc]
        · iexact Hrc
        isplitr
        · iexact Hnm
        isplitl [Htokp]
        · iexact Htokp
        isplitl [HServeR]
        · simp only [etcdstart.memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
          iexact HServeR
        isplitr
        · iexact Hlr
        isplitl [Hkeep]
        · iexact Hkeep
        iexact Hcca0'
        ipureintro; exact ⟨HEa, HEam, hrau, rfl, ⟨rfl, rfl, rfl⟩, rfl, HEl, rfl⟩
      -- the run at the keep mode `K = false` (P4-9): `memberBuiltLK false` (`memberBuiltL_K`), `Start` and `Serve` over
      -- `memberUpLK false`
      imod (memberBuiltLR_K srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg γn idm (2 ^ 48 - 1) false lm (c.ls idm)) $$ Hmb with Hmb
      (try wp_auto)
      imodintro
      iapply HΦ'
      iright
      isplitr
      · ipureintro; rfl
      isplitl [Htok]
      · iexact Htok
      iexists ρ, _, c.ls idm
      isplitr
      · ipureintro; exact ⟨⟨Hcg, hmem⟩, rfl⟩
      ileft
      isplitr
      · ipureintro; rfl
      iexact Hmb
    iexact HΦ
  · -- auth on (#50 F7 S2 step 4): the token provider, the member's
    -- auth names `c.au idm` to `NewServer_dist`, `Start` through the auth-on chain (`memberBuiltOnL`), and
    -- `Serve_dist` at the view `c.view true`
    (try (first | wp_func_call | (wp_method_call; (try wp_call)))); (try wp_call)
    rw [hau] at hcau
    -- the member's `memberBootOn`, from its slice (in the revocable mode no lease expiring: the scope)
    -- (#90 pg13) the slice's registration right, for `memberBoot`'s carried wand
    iunfold memberSliceOf at Hsl
    icases Hsl with ⟨Hsl, Hspr⟩
    ihave Hspr := etcdstart.spWand_intro idm (lm = .revocable) $$ Hspr
    imod (etcdstart.memberBootOn_of_slice c.γ ps ctxs (LogEntry.toEntries boot 0) (c.reg idm)
        c.issued c.cnt c.wn c.fs c.gen c.γk (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog)
        idm γm (c.idx idm) (c.cok idm) (c.rev idm)
        (xsOf d.ids c.idx (idPfxOf (W16 (uint.Z idm))))
        Hx hiss hwn hfs hgen hc0 hch hlog hvs lm Hrun hklg (fun h => hgps idm hidmem h)
        hpo rfl hcau {} hlt) $$ Hmarsh Hcf Hsl Hspr with ⟨%ρ, %Hρ, Hmb⟩
    -- the request names' KV names agree with the cluster's view's, and so does their history
    have Hcg : kvCongr ρ.rd.kv (c.view true).kv := Hρ.2.2.2.2.2.2.2
    have Hhist : ρ.rd.kv.hist = (c.view true).kv.hist := Hρ.2.2.2.2.1
    have hcr : ρ.rd.kv.cret = cret := by
      obtain ⟨-, -, -, -, -, -, -, h, -⟩ := Hcg; rw [h]; exact hkr
    ihave #Pes : isPkgInit (PROP := IProp GF)
        pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
    · iPkgInit
    ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
    · iapply context.isClosedchanInit_of_init
      iPkgInit
    (try wp_auto)
    -- `proxyEnvSet()`: return if set
    ihave #Ptl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
    · iPkgInit
    wp_apply wp_proxyEnvSet $$ [$Ptl] as %bp Hnp
    cases bp
    rotate_left
    · (try wp_auto)
      iapply HΦ; itrivial
    try simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hnp with #Hnp0
    ihave #Hnp := noProxyEnv_intro $$ [$Hnp0 $Hover]
    (try wp_auto)
    -- `!inCluster(c)`: return
    wp_apply (wp_inCluster _ (d.members.map peerOf)) $$ [] as %bc -
    · iExactEq Hcl; rfl
    cases bc
    · simp only [Bool.not_false]
      (try wp_auto)
      iapply HΦ; itrivial
    simp only [Bool.not_true]
    (try wp_auto)
    -- `serverConfig(c, lg)`: with the simple token provider
    wp_apply (wp_serverConfig _ (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd)) $$ []
      as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfic, #Hfgc, #Hflc, -⟩
    · isplitr
      · iExactEq Hcl; rfl
      iexact Hzlg
    (try wp_auto)
    -- (#99 boot6) `restart := wal.Exist(cfg.WALDir())`: `WALDir()` the dedicated WAL directory
    ihave #Hpcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    have Hwne : cfg.DedicatedWALDir' ≠ [] := by
      rw [Hsc.1]; simp [memberCfg]
    ipersist cfg
    ihave #Hcfgf := cfg
    iStructNamed Hcfgf
    wp_apply (wp_WALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) $$ [] as -
    · iframe #
    -- `wal.Exist` on the fresh areas: `false`, the areas as they were
    (try wp_auto)
    wp_apply (hEx cfg) $$ [Hwa] as Hwa
    · rw [Hsc.1]
      iapply memberCfg_bootRes
      iExactEq Hwa; rfl
    obtain ⟨Hcfgeq, Hfgp, Hdom⟩ := Hsc
    rw [memberCfg_on (configOf d m cl) lg cluster pu cu _ hau] at Hcfgeq
    subst Hcfgeq
    have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
      intro k hk
      have h := (Hdom k).1 hk
      rw [peerOf_names] at h
      obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
      exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
    have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
      ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
    ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
    · rw [← iuP_peerOf]; iexact Hsls
    have Hcmpcfg : v3compactor.bootCfg (if d.cfg.retention = W64 0 then go!"" else d.cfg.compactorMode)
        d.cfg.retention ρ.rd.kv.cret := by
      rw [hcr]
      by_cases h0 : d.cfg.retention = W64 0
      · exact v3compactor.bootCfg_off _ _ _ h0
      · simp only [h0, ↓reduceIte]; exact Hbcfg
    iunfold memberBootOn at Hmb
    icases Hmb with ⟨%Hρb, Hsp, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
      Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
    obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hslg, hrau, hmlt⟩ := Hρb
    have hblen' : ({ c.γ with reg := c.reg idm } : SrvRaft).boot.length ≤ 2 ^ 60 := by
      show c.γ.boot.length ≤ 2 ^ 60; rw [hboot]; exact Hbl
    have hrule' : ({ c.γ with reg := c.reg idm } : SrvRaft).rule =
        srvRule (W64 0) ({ c.γ with reg := c.reg idm } : SrvRaft).boot := by
      show c.γ.rule = srvRule (W64 0) c.γ.boot; rw [hboot]; exact hrule
    have Hbc' : rafthttp.bootCfg (dirD d) ({ c.γ with reg := c.reg idm } : SrvRaft).vs := by
      show rafthttp.bootCfg (dirD d) c.γ.vs; rw [hvs]; exact Hbc
    -- `NewServer` on a member machine, at auth on (no compactor), the member's lessor at `c.ls idm` and its
    -- auth names at `c.au idm`
    ihave Hls : (ghostMapAuth (c.ls idm) (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot (c.ls idm))
        $$ [Hlh Hlslot]
    · isplitl [Hlh]
      · iexact Hlh
      iexact Hlslot
    ihave Hγa : authNamesFreshD (GF := GF) (c.au idm) $$ [Hau]
    · iapply (authNamesFreshG_iff (c.au idm)).1
      iexact Hau
    -- (#84 S4) the member's network's HTTP side, from the start's peer facts
    ihave #Hnet : netHttpOk γn idm $$ []
    · rw [hγn]
      iapply netHttpOk_of_facts c.net c.γ c.γk d idm Hdok.1
      isplitr
      · iexact Hpaf
      iexact Hnp
    -- (lease 7(b) Phase B) every listed peer URL answers the raft protocol, for `NewServer`'s `#Hpao`
    ihave #Hpao : peerAddrsOk γn $$ []
    · rw [hγn]
      iapply peerAddrsOk_of_facts c.net c.γ c.γk d
      isplitr
      · iexact Hpaf
      iexact Hnp
    letI : MemStorReg GF := ⟨c.reg idm⟩
    have wpNS : NewServer.specG_dist (GF := GF) (hG := hG) true := wp_NewServer_dist true
    simp only [NewServer.specG_dist, ↓reduceIte] at wpNS
    (try wp_auto)
    wp_apply (wpNS (memberCfg ({ Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token, CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount, CatchUp' := d.cfg.catchUp, Auth' := true, CorruptCheckTime' := d.cfg.corruptCheckTime, CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag, Quota' := d.cfg.quota } : server.Config)
          lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
        { c.γ with reg := c.reg idm } idm ctxs ρ
        (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) (2 ^ 48 - 1)
        (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog) γn (dirD d) γd lm (c.au idm) (c.ls idm)
        hraft hrule' (fun h => absurd h hns) hc0' hch' hrau hlog'
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default Hcmpcfg hNx Htb Hrb48 HrbN
        hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdok (peerURLsDir_httpURL _ idm m.peer Hdok Hdir)
        (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcf) (nameFits_of m.name HnL)
        (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) Hbc'
        (memberCfg_tokenOk _ _ _ _ _ _)
        (lease.bootCfg_of_run hslg)
        (bootCfgOk_ofQ _ Hwf.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩ HwbN)
      $$ [Htok Hnboot Hids Hwtok Hsp Hidx Hcok Hrev Hnk Hlw Hreg Hsdir Hwa Hls Hγa] as %srv %err Hres
    · iunfold bootPremiseDist at Hbp
      iframe
      iframe #
      iframe %Hγn0
      isplitr
      · iExactEq Hfg; rfl
      isplitr
      · iExactEq Hflc; rfl
      isplitr
      · iapply Hbp
        · ipureintro
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Hurls, hvs, hrule, hboot⟩
        · iunfold bootRTOk
          iexists γn
          isplitr
          · iexact Hpeers
          · iapply noProxyEnv_http $$ Hnp
      isplitr
      · iExactEq Hzlg; rfl
      isplitr
      · ipureintro; exact Hvoff
      isplitr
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
      isplitl [Hreg]
      · iunfold memStorRegAuth; iExactEq Hreg; rfl
      isplitr
      · ipureintro; exact Hsloc
      isplitr
      · ipureintro; exact Hdbo
      -- (`Hγa`, the member's fresh auth names, framed above)
      ipureintro; exact (bootCfgOk_ofQ _ Hwf.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1
    icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, #Hreg,
      Hstk, #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, HCR, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, #Httl, #Hcca, #HBF, #Hroot,
      Hkeep⟩)
    · -- `NewServer` failed: return
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ; itrivial
    subst Herr
    obtain ⟨HEa, -, HEam, HEl⟩ := HE
    -- `NewServer`'s post as `memberBuiltOnL`
    -- (#99 boot7) the storage facts of `srvCheckFacts`, kept from the built row
    have hcc : apply.chainCompacts ρ.rd.kv.ch0 = true := by rw [hch']; rfl
    icases CorruptionCheck.srvBuiltG_storage hcc $$ Hbuilt with ⟨Hbuilt, #Hst⟩
    icases Hst with ⟨#Hai, #Hsi⟩
    ihave Hsb := isServerBuilt_of_gapM srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0)
        _ (2 ^ 48 - 1) $$ [Hbuilt Hgap]
    · iframe
    iunfold srvMonitorCfg at Hmon
    icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
    -- (#99 boot6) the running hash monitors' configuration, with the pool's stocks (`srvMonitorsRun_fresh`): the
    -- member's names those of the cluster's history (`memberBootOn`'s, `ClusterOk`'s)
    have hmem : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
      ⟨by rw [hraft]; try rfl, hc0'.trans hc0.symm, hch'.trans hch.symm, hlog'.trans hlog.symm⟩
    ihave Hmr := CorruptionCheck.srvMonitorsRun_fresh hCL.1 γn (CorruptionCheck.hkvProtoLen_net γn) srv E (dirD d)
          ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmem (by rw [hγn]; exact etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk)
        (memberCfg ({ Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token, CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount, CatchUp' := d.cfg.catchUp, Auth' := true, CorruptCheckTime' := d.cfg.corruptCheckTime, CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag, Quota' := d.cfg.quota } : server.Config) lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) _ rfl rfl (by simpa [memberCfg, configOf] using Hwf.checkPeriods.1) rfl HLv $$ [HCR Hstk]
    · iframe HCR Hstk
      isplitr; · iexact Pesrv
      isplitr; · iexact Hcci
      isplitr; · iapply lease.srvInv_peerRt; iexact Hlsrv
      isplitr; · iexact Hai
      isplitr; · imodintro; iexact Hsi
      isplitr; · iapply (CorruptionCheck.peerDirOk_of_addrs γn (dirD d) Hγndir Hdok); iexact Hpao
      iframe #
    ihave #Hlr : srvLeaseRd srv E lm $$ []
    · iapply srvLeaseRd_of_srvInv srv E lm true $$ Hlsrv
    -- no TLS identity (`memberCfg` leaves `ClientCertAuthEnabled` false), and the auth store's view
    ihave #Hntls : □ (srvTLSId srv -∗ False) $$ []
    · imodintro
      iintro #Htls
      iapply (srvTLSId_false srv)
      isplitl []
      · iexact Htls
      iExactEq Hcca; rfl
    ihave #Hbon : srvAuthStoreOn srv E.authMode E.RD $$ []
    · iexact HBF
    ihave Hmb : memberBuiltOnL srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg γn idm
        (2 ^ 48 - 1) false (c.au idm) lm (c.ls idm) $$ [Hmr Hsb Hserve Hsv Hlgm Hrc Htokp HServeR Hkeep]
    · iunfold memberBuiltOnL
      iexists γA, ci, TM, E, γrn, b, _, γk, τ
      isplitr
      rotate_left
      isplitr
      · iexact Hwb
      isplitl [Hsb]
      · iExactEq Hsb; rfl
      isplitl [Hserve]
      · iexact Hserve
      isplitl [Hsv]
      · iexact Hsv
      isplitl [Hmr]
      · iexact Hmr
      isplitl [Hlgm]
      · iexact Hlgm
      isplitl [Hrc]
      · iexact Hrc
      isplitr
      · iexact Hnm
      isplitl [Htokp]
      · iexact Htokp
      isplitl [HServeR]
      · simp only [etcdstart.memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
        iexact HServeR
      isplitr
      · iexact Hlr
      isplitl [Hkeep]
      · iexact Hkeep
      isplitr
      · iexact Hntls
      isplitr
      · iexact Hbon
      iexact Hreg
      ipureintro; exact ⟨HEa, HEam, rfl, ⟨rfl, rfl, rfl⟩, rfl, HEl, hrau, rfl⟩
    -- split before `Start`: the ready channel's receiver share, the peer handler's server's resources
    icases memberBuiltOnL_split srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg γn idm
      (2 ^ 48 - 1) (c.au idm) lm (c.ls idm) $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
    (try wp_auto)
    -- `s.Start()`
    iunfold srvRootAuthAt at Hroot
    ihave #Hrt := Hroot $$ %(c.au idm) %HEam
    ihave #Hcap' : authExpiryCap true ρ.kv $$ []
    · rw [authExpiryCap_congr true Hcg]
      iExactEq Hcap; rfl
    wp_apply (wp_Start_builtOnL wp_Start srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg
        γn idm (2 ^ 48 - 1) true HrbN (c.au idm) lm (c.ls idm) Hrb48 hWR) $$ [Hmb Htok] as Hup
    · iframe Hmb Hrt Hcap' Htok
    (try wp_auto)
    -- `net.Listen("tcp", c.Peer)`: at the member's own peer address
    ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
    · solve_pkg_init
    wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.peer (raftProto (netRh γn))) $$ [] as %pl %lerr Hl
    · (try iframe HnetPk)
      isplitr
      · ipureintro; rfl
      iexact Hown
    icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
    rotate_left
    · cases lerr with
      | nil => exact absurd rfl Hle
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ; itrivial
    subst Hle
    (try wp_auto)
    -- `go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))`, the request view at auth on
    icases memberUpOnL_reqRd srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg γn idm
      (c.au idm) lm (c.ls idm) $$ Hup with ⟨Hup, Hlg, %onr, %Er, %ρr, %Hρr, #Hreq, #Hpso⟩
    -- (#85 h39) the thread bound `2 ^ 29` (the `haveI` above, from the dist line's `2 ^ 28`), `srvLevels`, and the
    -- directory's distinct hosts (`dirD_ok`)
    -- (#99, helper "http") the hashKV route's interim answer contract (`True`; the network's `hkv` trivial) and its
    -- source at the started member (`hkvAnsSrc_trivial`)
    -- (#99 boot8, design (b)) the cluster's contract and its source at the row's read names (`memberOf`)
    ihave #Hsrc := hkvAnsSrc_member hMvccP ⟨c.γ, [], W64 0⟩ c.γk srv Er ρr (by rw [Hρr]; exact hmem) hcc0 $$ Hpso
    wp_apply (wp_NewPeerHandler_dist HLv lg srv γn idm τ' onr Er ρr m.peer (by rw [Hγndir]; exact Hdok.2.1)
        (by rw [Hγndir]; exact Hdir) Hmux (CorruptionCheck.hkvMemberAns ⟨c.γ, [], W64 0⟩ c.γk)
        (by rw [hγn]; exact etcd_dist.memberNet_htie' c.net (dirD d) c.γ c.γk)) $$ [Hlg] as %h ⟨Hh, Hlg⟩
    · iframe Hsrc
      isplitr
      · iexact Hzlg
      isplitr
      · iexact Hnm'
      isplitr
      · iexact Hreq
      isplitr
      · iexact Hpso
      iexact Hlg
    ihave Hup := Hup $$ Hlg
    (try wp_auto)
    wp_apply wp_fork $$ [Hsr Hlo Hh]
    · (try wp_auto)
      wp_apply (wp_PeerServe_dist pl h m.peer γn τ') $$ [Hsr Hlo Hh] as %perr -
      · isplitr
        · iexact Hown
        isplitl [Hlo]
        · iexact Hlo
        isplitl [Hh]
        · iexact Hh
        iExactEq Hsr; rfl
      ipureintro; exact isPanic_intoVal perr
    (try wp_auto)
    -- the health endpoints, at an address of their own if the member has one
    ipersist c
    ihave #Hcfl := c
    iStructNamed Hcfl
    ipersist lg
    ipersist s
    icases memberUpOnL_health srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg γn idm
      (c.au idm) lm (c.ls idm) hrau $$ [Hup] with ⟨Hup, %Eh, %ρh, %hρh, #Hhr, #Hhv, #Hhp⟩
    · iframe Hup Hrt
      iExactEq Hcca; rfl
    wp_join (Q := fun v => iprop(⌜v = executeVal ∨ v = returnVal #()⌝)) at (if: _ then _ else _) as %hvh
    · by_cases hh : m.health = []
      · simp only [hh, _root_.decide_true, Bool.not_true]
        wp_auto
        ipureintro; exact Or.inl rfl
      simp only [hh, _root_.decide_false, Bool.not_false]
      wp_auto
      iapply fupd_wp
      imod healthServeAt_plain wp_Alarms srv Eh ρh ρ.rd m.health hh $$ [] with #Hsv
      · rw [hρh]; iframe #
      imodintro
      ihave #Hsv' := Hsv
      iunfold etcdhttp.healthServeAt at Hsv'
      icases Hsv' with ⟨%Ph, %Eh', %ρh', %γrh, %ch, %Frh, -, #Hah, -⟩
      wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.health Ph) $$ [] as %hl %hlerr Hl
      · (try iframe HnetPk)
        isplitr
        · ipureintro; rfl
        iexact Hah
      icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
      rotate_left
      · cases hlerr with
        | nil => exact absurd rfl Hle
        | ok ei => ?_
        wp_auto
        ipureintro; exact Or.inr rfl
      subst Hle
      wp_auto
      have hNSM := http.NewServeMux_ok (GF := GF)
      unfold http.NewServeMux_spec at hNSM
      wp_apply hNSM $$ [] as %mux Hmx
      wp_apply (etcdhttp.wp_HandleHealth_at wp_HandleHealth HLv Hmux lg mux srv m.health) $$ [Hmx] as Hmx
      · iframe Hmx; iframe #
      (try wp_auto)
      wp_apply wp_fork $$ [Hlo Hmx]
      · (try wp_auto)
        wp_apply (etcdhttp.wp_ServeHealth_at hl mux m.health) $$ [Hlo Hmx] as %herr -
        · iframe Hlo Hmx
        ipureintro; exact isPanic_intoVal herr
      (try wp_auto)
      ipureintro; exact Or.inl rfl
    rcases hvh with rfl | rfl
    rotate_left
    · wp_auto
      iapply HΦ; itrivial
    (try wp_auto)
    -- `<-s.ReadyNotify()`
    wp_apply (wp_ReadyNotify srv) $$ [] as %rdc ⟨%γrd, #Hbc⟩
    · iexact Hrr
    ihave #Hich := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
    wp_apply_core chan.wp_receive (V := Unit) rdc γrd $$ Hich
    iintro ⟨-, -, -, -⟩
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
    iintro ⟨-, -⟩
    (try wp_auto)
    -- `etcdstart.Serve(s, c.Client)` on a member machine, at the view `c.view true` (distinct auth names from
    -- the start's `NamesInj`, the request names' history the view's)
    wp_apply (wp_Serve_dist srv m.client ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd)) lg γn
        idm (c.view true) none (fun _ => Hinj.2)) $$ [Hup] as %serr -
    · unfold callerSupplied; isplitr
      · iexact Hzlg
      isplitr
      · ipureintro; exact ⟨Hms, Hrf, HLv, Hcg, Or.inr ⟨Hhist, by rw [hraft]; rfl⟩⟩
      isplitl [Hup]
      · -- the auth-on branch, at the view's auth names `c.au idm`, lessor `c.ls idm` and mode `c.γk.lm = lm`
        simp only [ClusterNames.view, ↓reduceIte, hklg]
        iexact Hup
      isplitr
      · iapply (kvWlIsM_on_none (GF := GF) (on := (c.view true).auth) rfl)
      rw [← etcdAddrAt_eq_W]; iexact Hat
    cases serr with
    | ok ei =>
      (try wp_auto)
      iapply HΦ; itrivial
    | nil =>
    (try wp_auto)
    -- `holdForever()`: it does not return
    wp_apply wp_holdForever as HF
    iexfalso
    iexact HF

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
