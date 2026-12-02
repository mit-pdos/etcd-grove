/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/MainLogger.lean` (N5, `notes/etcd-dist-plan.md`
§19). Lean-first (no Rocq counterpart).

`MainLogger(c, lg)` on member `i`'s machine: `proxyEnvSet()` (its `false` gives `noProxyEnv`) and `inCluster(c)`
return at once otherwise. Member `i`'s share of the start (`memberShareD`) unpacked as putgetK's member does
(`putgetk/Member.lean`): its `memberBoot` from its slice (`etcdstart.memberBoot_of_slice`, at the member's record
`{ c.γ with reg := c.reg id }`), `bootstrap`'s contract from the interim axiom (`bootPremiseDist_of_specDist`, what
Go computes at its URLs `BootGoD`), the request names' KV names `kvCongr` to the cluster's view's (O1 option B,
`notes/etcd-dist-plan.md` §18.3, no publication). `serverConfig(c, lg)`'s
configuration (`memberCfg`, auth off) to `NewServer` on a member machine (`NewServer.specG_dist` at auth off and the
share's compaction mode; every other peer's address from the start's `peerAddrFactsAt`, of the same cluster; the
member's lessor at `c.ls id`, its half and slot from the share's `memberNamesShare`; `etcdURLsFit` from the
deployment's `addrOk`), its post made `memberBuiltL` (as `etcdstart.newServerMode`) and split (`memberBuiltL_split`)
before `s.Start()` (`wp_Start_builtL`); `net.Listen` at the member's own peer address (its `httpAddrAt`), etcd's peer handler served on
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
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The `NewServer` step of `MainLogger.wp_runC`** (P4-11): given `serverConfig`'s post at the member's
configuration `cv` and peer list `pl`, `proxyEnvSet`'s `noProxyEnv` and the thread token, `NewServer` at that
configuration either fails (the token back) or builds the member at keep mode `K` and lessor name `γl`
(`memberBuiltLK K … γl`, not yet served), its network names at the member's record `γ` and directory `dirD d`, its
request names' KV names `kvCongr` to the view `Γ`'s. What the caller's proof of this step uses (the start's
resources) is captured by the wand. -/
def MainLogger.nsStepC (K : Bool) (γl : GName) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config)
    (lg : Loc) (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (γ : SrvRaft)
    (d : Deployment) (idm : w64) (lm : lease.Mode) (Γ : DistView) : IProp GF :=
  iprop(∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cluster : Loc) (M : GMap GoString GoSlice)
      (pu cu : GoSlice) (fgp : Loc) (Φ : val → IProp GF),
    (⌜cfg = memberCfg cv lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∧ fgp ≠ null ∧
        ∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name')⌝ ∗
      cluster ↦$□ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n) ∗
      pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
      isFeatureGate (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"CompactHashCheck" false ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"LeaseCheckpoint" false ∗
      noProxyEnv (hG := hG) ∗ threadTok) -∗
    (∀ (srv : Loc) (err : GoInterface),
      ((⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γn : NetNames GF),
            ⌜γn.N = srvNet γ ∧ γn.dir = dirD d ∧ kvCongr ρ.rd.kv Γ.kv⌝ ∗
            memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl)) -∗
        Φ (PairV #srv #err)) -∗
    WP (App (Val (@! NewServer)) (Val #cfg)) {{ Φ }})

set_option maxHeartbeats 6400000 in
/-- **`MainLogger`'s run, generic in the keep mode `K` and the lessor name `γl`** (P4-11; `specC`'s shape,
`notes/etcd-crash-t7.md` § "P4-10", placed as a proof-tier lemma by etcd-grove-03): auth off, the start's resources
abstract (captured by the `NewServer` step `MainLogger.nsStepC`), the `Serve` step a hypothesis (`hServe`).
`proxyEnvSet`, `inCluster` and `serverConfig` as `MainLogger.wp_proof`'s, then the step, then the run after
`NewServer` at `K`: split, `Start` (`wp_Start_builtLK K`), the peer listener and handler, `ReadyNotify`, `Serve`,
`holdForever`. `MainLogger.wp_proof`'s auth-off case is the instance `K = false`, `γl = c.ls idm`; the member's
crash boot (P4) the instance `K = true` at a fresh `γl`. -/
theorem MainLogger.wp_runC
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.spec (GF := GF) (hG := hG))
    (wp_ReadyNotify : EtcdServer.ReadyNotify.spec (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    [π : NetProtoGS] (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    (K : Bool) (γl : GName) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (idm : w64) (lm : lease.Mode) (Γ : DistView)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (hServe : ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γn : NetNames GF), kvCongr ρ.rd.kv Γ.kv →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
          zapLoggerOk lg ∗ etcdstart.memberUpLK K s ρ E₀ lg γn idm lm γl ∗
          etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
          (Val #m.client))
      {{ (err : GoInterface), RET #err; True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        httpAddrAt (Gg := hG.goose_globalGS) γ idm m.peer ∗ etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm ∗
        MainLogger.nsStepC K γl cv lg (d.members.map peerOf) γ d idm lm Γ }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  wp_start as ⟨#Hzlg, Htok, #Hcfg, #Hown, #Hat, HNS⟩
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m', %Hm', #Hcl⟩
  obtain ⟨Hm'', Hcv⟩ := Hm'
  obtain rfl : m = m' := Option.some.inj (Hm.symm.trans Hm'')
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  obtain ⟨-, Hnnd, -, -, -⟩ := Hwf.members
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  -- `proxyEnvSet()`: return if set
  wp_apply wp_proxyEnvSet as %bp Hnp
  cases bp
  rotate_left
  · (try wp_auto)
    iapply HΦ; itrivial
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hnp with #Hnp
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
  -- `serverConfig(c, lg)`
  wp_apply (wp_serverConfig _ (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd)) $$ []
    as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc⟩
  · iExactEq Hcl; rfl
  -- the `NewServer` step
  iunfold MainLogger.nsStepC at HNS
  wp_apply HNS $$ [Htok] as %srv %err Hres
  · isplitr
    · ipureintro; exact Hsc
    iframe
    iframe #
    isplitr
    · iExactEq Hpu; rfl
    iExactEq Hcu; rfl
  icases Hres with (⟨%Herr, Htok⟩ | ⟨%Herr, Htok, %ρ, %E₀, %γn, %Hγn, Hmb⟩)
  · -- `NewServer` failed: return
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Herr
  obtain ⟨HγnN, Hγndir, Hcg⟩ := Hγn
  -- split before `Start`: the ready channel's receiver share, the peer handler's server's resources
  icases memberBuiltLK_split K srv ρ E₀ lg γn idm (2 ^ 48 - 1) lm γl $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
  (try wp_auto)
  -- `s.Start()`
  wp_apply (wp_Start_builtLK wp_Start K srv ρ E₀ lg γn idm (2 ^ 48 - 1) true HrbN lm γl Hrb48) $$ [Hmb Htok]
    as Hup
  · isplitl [Hmb]
    · iexact Hmb
    iexact Htok
  (try wp_auto)
  -- `net.Listen("tcp", c.Peer)`: at the member's own peer address
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply (wp_ListenProto go!"tcp" m.peer (httpPeerSvc (GF := GF) γ.cl idm).1
      (httpPeerSvc (GF := GF) γ.cl idm).2) $$ [] as %pl %lerr Hl
  · (try iframe HnetPk)
    isplitr
    · ipureintro; rfl
    iExactEq Hown; rfl
  icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hle
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Hle
  (try wp_auto)
  -- `go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))`
  icases memberUpLK_req K srv ρ E₀ lg γn idm lm γl $$ Hup with ⟨Hup, %onr, %Er, %ρr, #Hreq⟩
  wp_apply (wp_NewPeerHandler_dist lg srv γn idm τ' onr Er ρr) $$ [] as %h #Hh
  · isplitr
    · iexact Hzlg
    isplitr
    · iexact Hnm'
    iexact Hreq
  (try wp_auto)
  wp_apply wp_fork $$ [Hsr Hlo]
  · (try wp_auto)
    wp_apply (wp_PeerServe_dist pl h m.peer srv γn idm τ' onr Er ρr γ HγnN
        (by rw [Hγndir]; exact Hdir)) $$ [Hsr Hlo] as %perr -
    · isplitr
      · iexact Hown
      isplitl [Hlo]
      · iexact Hlo
      isplitr
      · iexact Hh
      isplitr
      · iexact Hnm'
      isplitr
      · iexact Hreq
      iexact Hsr
    ipureintro; exact isPanic_intoVal perr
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
  -- `etcdstart.Serve(s, c.Client)`: the `Serve` step
  wp_apply (hServe srv ρ E₀ γn Hcg) $$ [Hup] as %serr -
  · isplitr
    · iexact Hzlg
    isplitl [Hup]
    · iexact Hup
    iexact Hat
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


set_option maxHeartbeats 6400000 in
theorem MainLogger.wp_proof
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_NewServer_dist : ∀ [π : NetProtoGS] (on cmp : Bool), NewServer.specG_dist (GF := GF) (hG := hG) on cmp)
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.spec (GF := GF) (hG := hG))
    (wp_ReadyNotify : EtcdServer.ReadyNotify.spec (GF := GF) (hG := hG))
    (wp_Serve_dist : Serve_dist.spec (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    (wp_MarshalBoot : proto.MarshalBootConfChange.spec (GF := GF) (hG := hG))
    (wp_bootstrap_dist : ∀ [π : NetProtoGS] [MemStorReg GF],
      _root_.Perennial.EtcdGrove.bootstrap.specDist (GF := GF) (hG := hG))
    (hne : mvcc.api.names_nonempty.law) :
    MainLogger.spec (GF := GF) (hG := hG) := by
  intro CS π TB RB cv lg d i m ps ctxs boot lm Hwf Hm Hauth Hfips Hbf Hbgo Hrun HLv Haf Hbuq Hrf Hdbo Hms
  have Htb : threadBound GF ≤ 2 ^ 28 := TB.threadBound_le
  have Hrb48 : receiptBound GF ≤ 2 ^ 48 := RB.receiptBound_le
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  wp_start as ⟨#Hzlg, Htok, #Hcfg, %Hvoff, Hwa, Hshare⟩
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
  icases Hshare with ⟨%c, Hshare⟩
  iunfold memberShareD at Hshare
  icases Hshare with ⟨%cmp, %cret, %Hsh, #Hcf, #Hpaf, Hsl, #Hat, Hnames⟩
  -- the member's lessor name's half and slot (`NewServer_dist`'s `Hlslot`), and its auth names (`Hγa`, auth on)
  iunfold memberNamesShare at Hnames
  icases Hnames with ⟨Hlh, Hlslot, Hau⟩
  obtain ⟨Hcok, Hbcfg, Hinj⟩ := Hsh
  obtain ⟨hvs, hrule, hboot, hc0, hch, hlog, hiss, hwn, hfs, hgen, hkc, hkr, hklg, hpo, hns, hgps, hlast⟩ := Hcok
  rw [members_getD d i m Hm]
  generalize hidm : d.ids.getD i (W64 0) = idm
  have hidm' : idm = memberId (go!"http://" ++ m.peer) d.token := by
    rw [← hidm]; exact ids_getD d i m Hm
  have hidmem : idm ∈ d.ids := by rw [hidm']; exact List.mem_of_getElem? (ids_getElem? d i m Hm)
  have Hdir : go!"http://" ++ m.peer ∈ dirD d idm := by rw [hidm', dirD_self d Hidnd i m Hm]; simp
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
  ihave #Hbp := bootPremiseDist_of_specDist wp_bootstrap_dist (2 ^ 48 - 1) ps
      (LogEntry.toEntries boot 0) ctxs (dirD d) d.token (gmOf m).Name' (urlsN (gmsD d) (gmOf m)) idm Hfips
      Hidr HU ⟨boot, Hbf.boot, rfl⟩ $$ Pesrv
  -- the member's peer address and every other peer's, at its record
  ihave #Hown : httpAddrAt (Gg := hG.goose_globalGS) { c.γ with reg := c.reg idm } idm m.peer $$ []
  · iapply (peerFactAt c.γ { c.γ with reg := c.reg idm } rfl d idm m.peer Hdir)
    iexact Hpaf
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ({ c.γ with reg := c.reg idm } : SrvRaft).vs ∧ pid ≠ idm ∧ go!"http://" ++ a ∈ dirD d pid⌝ -∗
      httpAddrAt (Gg := hG.goose_globalGS) { c.γ with reg := c.reg idm } pid a $$ []
  · imodintro
    iintro %pid %a %ha
    iapply (peerFactAt c.γ { c.γ with reg := c.reg idm } rfl d pid a ha.2.2)
    iexact Hpaf
  -- the member's `memberBoot`, from its slice
  have γm : mvcc.api.MvccName := Classical.choice hne.1
  cases hau : d.cfg.auth
  · -- auth off (the members serve without a token provider)
    rw [hau] at hch
    iclear Hau
    imod (etcdstart.memberBoot_of_slice c.γ ps ctxs (LogEntry.toEntries boot 0) (c.reg idm)
        c.issued c.cnt c.wn c.fs c.gen c.γk (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog)
        idm γm (c.idx idm) (c.cok idm) (c.rev idm)
        (xsOf d.ids c.idx (idPfxOf (W16 (uint.Z idm))))
        Hx hiss hwn hfs hgen hc0 hch hlog hvs cmp hkc lm Hrun hklg (fun h => hgps idm hidmem h)
        hpo rfl hns) $$ Hmarsh Hcf Hsl with ⟨%ρ, %Hρ, Hmb⟩
    -- the request names' KV names agree with the cluster's view's
    have Hcg : kvCongr ρ.rd.kv c.view.kv := Hρ.2.2.2.2.2
    have hcr : ρ.rd.kv.cret = cret := by
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := Hcg; rw [h]; exact hkr
    ihave #Pes : isPkgInit (PROP := IProp GF)
        pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
    · iPkgInit
    ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
    · iapply context.isClosedchanInit_of_init
      iPkgInit
    (try wp_auto)
    -- `proxyEnvSet()`: return if set
    wp_apply wp_proxyEnvSet as %bp Hnp
    cases bp
    rotate_left
    · (try wp_auto)
      iapply HΦ; itrivial
    try simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hnp with #Hnp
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
    -- `serverConfig(c, lg)`
    wp_apply (wp_serverConfig _ (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd)) $$ []
      as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc⟩
    · iExactEq Hcl; rfl
    obtain ⟨Hcfgeq, Hfgp, Hdom⟩ := Hsc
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
        d.cfg.retention cmp ρ.rd.kv.cret := by
      rw [hcr]
      by_cases h0 : d.cfg.retention = W64 0
      · exact v3compactor.bootCfg_off _ _ _ _ h0
      · simp only [h0, ↓reduceIte]; exact Hbcfg
    iunfold memberBoot at Hmb
    icases Hmb with ⟨%Hρb, %Hnsn, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
      Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
    obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hcmp0, hkcmp, hNx, hslg⟩ := Hρb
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
    letI : MemStorReg GF := ⟨c.reg idm⟩
    have wpNS : NewServer.specG_dist (GF := GF) (hG := hG) false cmp := wp_NewServer_dist false cmp
    simp only [NewServer.specG_dist, kvInvM_false, srvErM_false, srvBuiltG_false, bootKVOf_false] at wpNS
    (try wp_auto)
    wp_apply (wpNS _ ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
        { c.γ with reg := c.reg idm } idm ctxs ρ
        (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd false) cmp) (2 ^ 48 - 1)
        (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog) (dirD d) γd lm (c.au idm) (c.ls idm)
        hraft hrule' (fun h => absurd h Hnsn) hc0' hch' hlog' hkcmp
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default Hcmpcfg (fun _ => trivial) hcmp0 hNx Htb Hrb48 HrbN
        hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdok (peerURLsDir_httpURL _ idm m.peer Hdok Hdir)
        (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcf)
        (raftNode.bootCfg_of _ rfl) Hbc'
        (fun h => absurd h Bool.false_ne_true)
        (lease.bootCfg_of_run hslg (fun h => absurd h Bool.false_ne_true))
        (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩ HwbN)
      $$ [Htok Hnboot Hids Hwtok Hidx Hcok Hrev Hnk Hreg Hsdir Hwa Hls] as %srv %err Hres
    · iunfold bootPremiseDist at Hbp
      iframe
      iframe #
      isplitr
      · iExactEq Hfg; rfl
      isplitr
      · iExactEq Hflc; rfl
      isplitr
      · iapply Hbp
        · ipureintro
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Hurls, hvs, hrule, hboot⟩
        · iunfold bootRTOk
          isplitr
          · iexact Hpeers
          · iexact Hnp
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
        iExactEq Hsls'; rfl
      isplitl [Hreg]
      · iunfold memStorRegAuth; iExactEq Hreg; rfl
      isplitl [Hwa]
      · iapply memberCfg_bootRes
        iExactEq Hwa; rfl
      isplitr
      · ipureintro; exact Hsloc
      isplitr
      · ipureintro; exact Haf
      isplitr
      · ipureintro; exact Hbuq
      isplitr
      · ipureintro; exact Hdbo
      isplitr
      · ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl
      -- `Hγa` at auth off
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γn, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE,
      Hstk, #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, #Httl, -, -, Hkeep⟩)
    · -- `NewServer` failed: return
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ; itrivial
    subst Herr
    obtain ⟨HγnN, Hγndir, HEa, HEon, -, HEl⟩ := HE
    -- `NewServer`'s post as `memberBuilt` (as `etcdstart.newServerMode`)
    ihave Hsb := isServerBuilt_of_gap srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) bootKV
        (2 ^ 48 - 1) $$ [Hbuilt Hgap]
    · iframe
    iunfold srvMonitorCfg at Hmon
    icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
    ihave #Hoff : srvMonitorsOff srv $$ []
    · iunfold srvMonitorsOff
      isplitr
      · iExactEq Hmc; rfl
      isplitr
      · iExactEq Hmd; rfl
      isplitr
      · iexists (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)
        isplitr
        · iExactEq Hmf; rfl
        iexact Hfgc
      iExactEq Hmw; rfl
    ihave #Hlr : srvLeaseRd srv E lm $$ []
    · iapply srvLeaseRd_of_srvInv srv E lm _ $$ Hlsrv
    ihave Hmb : memberBuiltL srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd false) cmp) lg γn idm
        (2 ^ 48 - 1) false lm (c.ls idm) $$ [Hstk Hsb Hserve Hsv Hlgm Hrc Htokp HServeR Hkeep]
    · iunfold memberBuiltL
      iexists γA, ci, TM, E, γrn, b, _, γk, τ
      isplitr
      rotate_left
      isplitl [Hstk]
      · iexact Hstk
      isplitr
      · iexact Hwb
      isplitl [Hsb]
      · iexact Hsb
      isplitl [Hserve]
      · iexact Hserve
      isplitl [Hsv]
      · iexact Hsv
      isplitr
      · iexact Hoff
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
      iexact Hkeep
      ipureintro; exact ⟨HEa, HEon, rfl, rfl, rfl, HEl⟩
    -- the run at the keep mode `K = false` (P4-9): `memberBuiltLK false` (`memberBuiltL_K`), `Start` and `Serve` over
    -- `memberUpLK false`
    imod (memberBuiltL_K srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd false) cmp) lg γn idm (2 ^ 48 - 1) false lm (c.ls idm)) $$ Hmb with Hmb
    -- split before `Start`: the ready channel's receiver share, the peer handler's server's resources
    icases memberBuiltLK_split false srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd false) cmp) lg γn idm
      (2 ^ 48 - 1) lm (c.ls idm) $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
    (try wp_auto)
    -- `s.Start()`
    wp_apply (wp_Start_builtLK wp_Start false srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd false) cmp) lg γn
        idm (2 ^ 48 - 1) true HrbN lm (c.ls idm) Hrb48) $$ [Hmb Htok] as Hup
    · isplitl [Hmb]
      · iexact Hmb
      iexact Htok
    (try wp_auto)
    -- `net.Listen("tcp", c.Peer)`: at the member's own peer address
    ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
    · solve_pkg_init
    wp_apply (wp_ListenProto go!"tcp" m.peer (httpPeerSvc (GF := GF) c.γ.cl idm).1
        (httpPeerSvc (GF := GF) c.γ.cl idm).2) $$ [] as %pl %lerr Hl
    · (try iframe HnetPk)
      isplitr
      · ipureintro; rfl
      iExactEq Hown; rfl
    icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
    rotate_left
    · cases lerr with
      | nil => exact absurd rfl Hle
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ; itrivial
    subst Hle
    (try wp_auto)
    -- `go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))`
    icases memberUpLK_req false srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd false) cmp) lg γn idm lm (c.ls idm)
      $$ Hup with ⟨Hup, %onr, %Er, %ρr, #Hreq⟩
    wp_apply (wp_NewPeerHandler_dist lg srv γn idm τ' onr Er ρr) $$ [] as %h #Hh
    · isplitr
      · iexact Hzlg
      isplitr
      · iexact Hnm'
      iexact Hreq
    (try wp_auto)
    wp_apply wp_fork $$ [Hsr Hlo]
    · (try wp_auto)
      wp_apply (wp_PeerServe_dist pl h m.peer srv γn idm τ' onr Er ρr { c.γ with reg := c.reg idm } HγnN
          (by rw [Hγndir]; exact Hdir)) $$ [Hsr Hlo] as %perr -
      · isplitr
        · iexact Hown
        isplitl [Hlo]
        · iexact Hlo
        isplitr
        · iexact Hh
        isplitr
        · iexact Hnm'
        isplitr
        · iexact Hreq
        iexact Hsr
      ipureintro; exact isPanic_intoVal perr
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
    -- `etcdstart.Serve(s, c.Client)` on a member machine
    wp_apply (wp_Serve_dist srv m.client ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd false) cmp) lg γn
        idm c.view (fun h => absurd h Bool.false_ne_true)) $$ [Hup] as %serr -
    · isplitr
      · iexact Hzlg
      isplitr
      · ipureintro; exact ⟨Hms, Hbuq, Hrf, HLv, Hcg, Or.inl rfl⟩
      isplitl [Hup]
      · -- the auth-off branch, at the view's lessor `c.ls idm` and mode `c.γk.lm = lm` (`ClusterOk`'s)
        simp only [ClusterNames.view, Bool.false_eq_true, ↓reduceIte, hklg]
        iapply memberUpLK_false $$ Hup
      iexact Hat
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
  · -- auth on (#50 F7 S2 step 4): the token provider, no compactor (`ClusterOk`'s last conjunct), the member's
    -- auth names `c.au idm` to `NewServer_dist`, `Start` through the auth-on chain (`memberBuiltOnL`), and
    -- `Serve_dist` at the view `c.view true`
    rw [hau] at hch
    obtain rfl : cmp = false := hlast hau
    -- the member's `memberBootOn`, from its slice (in the revocable mode no lease expiring: the scope)
    imod (etcdstart.memberBootOn_of_slice c.γ ps ctxs (LogEntry.toEntries boot 0) (c.reg idm)
        c.issued c.cnt c.wn c.fs c.gen c.γk (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog)
        idm γm (c.idx idm) (c.cok idm) (c.rev idm)
        (xsOf d.ids c.idx (idPfxOf (W16 (uint.Z idm))))
        Hx hiss hwn hfs hgen hc0 hch hlog hvs hkc lm Hrun (Hauth hau) hklg (fun h => hgps idm hidmem h)
        hpo rfl) $$ Hmarsh Hcf Hsl with ⟨%ρ, %Hρ, Hmb⟩
    -- the request names' KV names agree with the cluster's view's, and so does their history
    have Hcg : kvCongr ρ.rd.kv (c.view true).kv := Hρ.2.2.2.2.2.2.2
    have Hhist : ρ.rd.kv.hist = (c.view true).kv.hist := Hρ.2.2.2.2.1
    have hcr : ρ.rd.kv.cret = cret := by
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := Hcg; rw [h]; exact hkr
    ihave #Pes : isPkgInit (PROP := IProp GF)
        pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
    · iPkgInit
    ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
    · iapply context.isClosedchanInit_of_init
      iPkgInit
    (try wp_auto)
    -- `proxyEnvSet()`: return if set
    wp_apply wp_proxyEnvSet as %bp Hnp
    cases bp
    rotate_left
    · (try wp_auto)
      iapply HΦ; itrivial
    try simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hnp with #Hnp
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
      as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc⟩
    · iExactEq Hcl; rfl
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
        d.cfg.retention false ρ.rd.kv.cret := by
      rw [hcr]
      by_cases h0 : d.cfg.retention = W64 0
      · exact v3compactor.bootCfg_off _ _ _ _ h0
      · simp only [h0, ↓reduceIte]; exact Hbcfg
    iunfold memberBootOn at Hmb
    icases Hmb with ⟨%Hρb, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
      Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
    obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hcmp0, hkcmp, hNx, hslg, hnoexp⟩ := Hρb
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
    letI : MemStorReg GF := ⟨c.reg idm⟩
    have wpNS : NewServer.specG_dist (GF := GF) (hG := hG) true false := wp_NewServer_dist true false
    simp only [NewServer.specG_dist, ↓reduceIte] at wpNS
    (try wp_auto)
    wp_apply (wpNS (memberCfg
          ({ Name' := m.name, Peer' := m.peer, Client' := m.client, Cluster' := cl, Token' := d.token,
             CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention,
             SnapCount' := d.cfg.snapCount, CatchUp' := d.cfg.catchUp, Auth' := true } : server.Config)
          lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
        { c.γ with reg := c.reg idm } idm ctxs ρ
        (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd true) false) (2 ^ 48 - 1)
        (fun _ => srvFloorFacts (GF := GF) (c.idx idm).slog) (dirD d) γd lm (c.au idm) (c.ls idm)
        hraft hrule' (fun h => absurd h hns) hc0' hch' hlog' hkcmp
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default Hcmpcfg (by simp) hcmp0 hNx Htb Hrb48 HrbN
        hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdok (peerURLsDir_httpURL _ idm m.peer Hdok Hdir)
        (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcf)
        (raftNode.bootCfg_of _ rfl) Hbc'
        (fun _ => memberCfg_tokenOk _ _ _ _ _ _ rfl)
        (lease.bootCfg_of_run hslg (fun _ => hnoexp))
        (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩ HwbN)
      $$ [Htok Hnboot Hids Hwtok Hidx Hcok Hrev Hnk Hreg Hsdir Hwa Hls Hγa] as %srv %err Hres
    · iunfold bootPremiseDist at Hbp
      iframe
      iframe #
      isplitr
      · iExactEq Hfg; rfl
      isplitr
      · iExactEq Hflc; rfl
      isplitr
      · iapply Hbp
        · ipureintro
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Hurls, hvs, hrule, hboot⟩
        · iunfold bootRTOk
          isplitr
          · iexact Hpeers
          · iexact Hnp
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
        iExactEq Hsls'; rfl
      isplitl [Hreg]
      · iunfold memStorRegAuth; iExactEq Hreg; rfl
      isplitl [Hwa]
      · iapply memberCfg_bootRes
        iExactEq Hwa; rfl
      isplitr
      · ipureintro; exact Hsloc
      isplitr
      · ipureintro; exact Haf
      isplitr
      · ipureintro; exact Hbuq
      isplitr
      · ipureintro; exact Hdbo
      -- (`Hγa`, the member's fresh auth names, framed above)
      ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl
    icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γn, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE,
      Hstk, #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, #Httl, #Hcca, #HBF,
      Hkeep⟩)
    · -- `NewServer` failed: return
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ; itrivial
    subst Herr
    obtain ⟨HγnN, Hγndir, HEa, HEon, HEam, HEl⟩ := HE
    -- `NewServer`'s post as `memberBuiltOnL`
    ihave Hsb := isServerBuilt_of_gapM true srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0)
        _ (2 ^ 48 - 1) $$ [Hbuilt Hgap]
    · iframe
    iunfold srvMonitorCfg at Hmon
    icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
    ihave #Hoff : srvMonitorsOff srv $$ []
    · iunfold srvMonitorsOff
      isplitr
      · iExactEq Hmc; rfl
      isplitr
      · iExactEq Hmd; rfl
      isplitr
      · iexists (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)
        isplitr
        · iExactEq Hmf; rfl
        iexact Hfgc
      iExactEq Hmw; rfl
    ihave #Hlr : srvLeaseRd srv E lm $$ []
    · iapply srvLeaseRd_of_srvInv srv E lm _ $$ Hlsrv
    -- no TLS identity (`memberCfg` leaves `ClientCertAuthEnabled` false), and the auth store's view
    ihave #Hntls : □ (srvTLSId srv -∗ False) $$ []
    · imodintro
      iintro #Htls
      iapply (srvTLSId_false srv)
      isplitl []
      · iexact Htls
      iExactEq Hcca; rfl
    ihave #Hbon : srvAuthStoreOn srv E.RD $$ []
    · iapply HBF
      ipureintro; trivial
    ihave Hmb : memberBuiltOnL srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd true) false) lg γn idm
        (2 ^ 48 - 1) false (c.au idm) lm (c.ls idm) $$ [Hstk Hsb Hserve Hsv Hlgm Hrc Htokp HServeR Hkeep]
    · iunfold memberBuiltOnL
      iexists γA, ci, TM, E, γrn, b, _, γk, τ
      isplitr
      rotate_left
      isplitl [Hstk]
      · iexact Hstk
      isplitr
      · iexact Hwb
      isplitl [Hsb]
      · iExactEq Hsb; rfl
      isplitl [Hserve]
      · iexact Hserve
      isplitl [Hsv]
      · iexact Hsv
      isplitr
      · iexact Hoff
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
      iexact Hbon
      ipureintro; exact ⟨HEa, HEam trivial, rfl, rfl, rfl, HEl⟩
    -- split before `Start`: the ready channel's receiver share, the peer handler's server's resources
    icases memberBuiltOnL_split srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd true) false) lg γn idm
      (2 ^ 48 - 1) (c.au idm) lm (c.ls idm) $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
    (try wp_auto)
    -- `s.Start()`
    wp_apply (wp_Start_builtOnL wp_Start srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd true) false) lg
        γn idm (2 ^ 48 - 1) true HrbN (c.au idm) lm (c.ls idm) Hrb48) $$ [Hmb Htok] as Hup
    · isplitl [Hmb]
      · iexact Hmb
      iexact Htok
    (try wp_auto)
    -- `net.Listen("tcp", c.Peer)`: at the member's own peer address
    ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
    · solve_pkg_init
    wp_apply (wp_ListenProto go!"tcp" m.peer (httpPeerSvc (GF := GF) c.γ.cl idm).1
        (httpPeerSvc (GF := GF) c.γ.cl idm).2) $$ [] as %pl %lerr Hl
    · (try iframe HnetPk)
      isplitr
      · ipureintro; rfl
      iExactEq Hown; rfl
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
    icases memberUpOnL_req srv ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd true) false) lg γn idm
      (c.au idm) lm (c.ls idm) $$ Hup with ⟨Hup, %onr, %Er, %ρr, #Hreq⟩
    wp_apply (wp_NewPeerHandler_dist lg srv γn idm τ' onr Er ρr) $$ [] as %h #Hh
    · isplitr
      · iexact Hzlg
      isplitr
      · iexact Hnm'
      iexact Hreq
    (try wp_auto)
    wp_apply wp_fork $$ [Hsr Hlo]
    · (try wp_auto)
      wp_apply (wp_PeerServe_dist pl h m.peer srv γn idm τ' onr Er ρr { c.γ with reg := c.reg idm } HγnN
          (by rw [Hγndir]; exact Hdir)) $$ [Hsr Hlo] as %perr -
      · isplitr
        · iexact Hown
        isplitl [Hlo]
        · iexact Hlo
        isplitr
        · iexact Hh
        isplitr
        · iexact Hnm'
        isplitr
        · iexact Hreq
        iexact Hsr
      ipureintro; exact isPanic_intoVal perr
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
    wp_apply (wp_Serve_dist srv m.client ρ (env₀ γm (c.idx idm) (c.rev idm) (srvApi.kvNx ρ.rd true) false) lg γn
        idm (c.view true) (fun _ => Hinj.2)) $$ [Hup] as %serr -
    · isplitr
      · iexact Hzlg
      isplitr
      · ipureintro; exact ⟨Hms, Hbuq, Hrf, HLv, Hcg, Or.inr Hhist⟩
      isplitl [Hup]
      · -- the auth-on branch, at the view's auth names `c.au idm`, lessor `c.ls idm` and mode `c.γk.lm = lm`
        simp only [ClusterNames.view, ↓reduceIte, hklg]
        iexact Hup
      iexact Hat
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
