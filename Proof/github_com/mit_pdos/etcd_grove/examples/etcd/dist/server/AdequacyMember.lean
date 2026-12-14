/- Lean-first (no Rocq counterpart).

# `etcd/dist/server`: member `i`'s machine's boot (N5, `notes/etcd-dist-plan.md` §19)

`member_boot_dist`: member `i`'s boot program (`serverProg d i`: `server.initialize' #()`, then
`server.MainDeployment(d, i)`) of a well-formed deployment `d` is safe at `etcd_safe_nocrash`'s bounds
(`Net.DistBootWpSLT etcdThreads 0 etcdSteps`, what `EtcdBootNC` asks of each machine) from its share of the
cluster's start (`memberShareD`, `MemberDefs.lean`) and its whole start, as putgetK's `member_bootK`
(`dist/putgetk/AdequacyMember.lean`): the file extension's start, the member's WAL area from its machine's files
(`ServerStart`), the package's initialization (its registration rights allocated here, `server_regQsOk`), the
deployment's literal (`wp_deploymentLit`), then `MainDeployment.wp_proof` with every callee plugged in: the
proved ones (`MainDeploymentLogger`, `ConfigOf`, `MainLogger` and its leaves, `deployment`'s `wp_WellFormed`,
`EtcdServer.wp_Start`, `ReadyNotify`, `net.Listen.wp_proofProto` over Net's `Listen`, `holdForever` over
`time.Sleep`, `zap.NewNop`; `NewServer_dist.wp_proof`, a theorem since #84 S4, over `wp_NewServerGAtA`) and the interim
trust-boundary axioms
`NewPeerHandler_dist.wp_proof`, `PeerServe_dist.wp_proof`, `Serve_dist.wp_proof`, `bootstrap.wp_proof_dist`
(and `os.Getenv.wp_proofEnv` until env80; `proto.wp_MarshalBootConfChange`, as putgetK's, is passed too, an
axiom until 2026-12-03 and since a theorem over the protobuf model, #37 S3d). Each interim axiom enters
here only, as its spec is a hypothesis of the proof that uses it.

Its one hypothesis beyond `EtcdBootNC`'s premises: the scope `Hauth : d.cfg.auth = true → lm = .revocable →
lease.leasesNoExpiry` (option (a), `notes/specs-only/ledger.md` 2026-11-26: with auth on, in the revocable lease mode
no lease expires). Go's values at the members' URLs (`BootGoD`) follow from the well-formed deployment at the
pinned `BootFacts` (`BootGoD.of_wf`, at `distPs d`, `distCtxs d`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeployment
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.BootGoD
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ConfigOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.serverConfig
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.inCluster
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.proxyEnvSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.holdForever
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PeerServeDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrapDist
public import Proof.net.ListenProto
public import Proof.os.GetenvLinked
public import Proof.google_golang_org.protobuf.proto.MarshalBootConfChangeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.AdequacyMember
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue etcdNetExtsC_hasReflect etcdNetExtsC_hasClock
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS

set_option maxHeartbeats 3200000 in
/-- **Member `i`'s machine's boot at a no-expiry condition `NX` and cap `cap`** (#90 D1 (a) P3b C2k): `member_boot_dist`
with its two lease premises at `NX`, `NX → lease.noExpiryCondE cap`, and the share at `cap`
(`memberShareD … i cap`). -/
theorem member_boot_distX [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (lm : lease.Mode) (NX : Prop) (cap : Bool) (Hlm : lm = .mono → NX)
    (Hauth : d.cfg.auth = true → lm = .revocable → NX) (HNX : NX → lease.noExpiryCondE cap)
    (i : Nat) (m : Member) (hm : d.members[i]? = some m) (σ : state) (Hσ : ServerStart m σ)
    (HEnv : (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"") (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (serverProg d i) σ
      (iprop(∃ c : ClusterNames, memberShareD (GF := etcdDistGF) c lm d (distPs d) (distCtxs d) boot i cap)) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨by unfold etcdSteps at hrb; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at hrb; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [hT]; unfold etcdThreads; omega⟩
  haveI := etcdFsSemOk
  have HLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [hT]; unfold etcdThreads srvLevelK srvRevokeK; omega
  -- the running server's lease premise at the start's mode (the revocable mode's open case by
  -- `revokeExpiredLeases`' linked result, as leaseexpiry's `MainLinked`)
  have Hrun : lease.runCfg (GF := etcdDistGF) lm lm NX := by
    cases lm with
    | none => exact lease.runCfg_none
    | mono => exact lease.runCfg_mono (Hlm rfl)
    | revocable =>
      exact lease.runCfg_revocable (srvRevokeLevels_of_srvLevels HLv)
        (srvRevokeOpen_intro EtcdServer.wp_revokeExpiredLeases)
  obtain ⟨-, -, -, -, hnames⟩ := Hd.members
  have hnl : m.name.length ≤ 200 := by
    have := hnames m (List.mem_of_getElem? hm); unfold typed.maxNameLen at this; exact this
  -- (#85 fsCtx, 2026-12-10) the interim bootstrap axioms' premise `bootFs.fsCtx.law`, from the closed theorem's `etcdFsNoErr`
  have hCd : bootFs.fsCtx.law (GF := etcdDistGF) := ⟨_, backend.theFs_eq etcdDistGF (ne := etcdFsNoErr)⟩
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, Hls⟩
  -- the machine's registration rights (as `serverBadWp`)
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) server.regQs server_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) server.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (server.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  ihave #Hvoff : ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ $$ []
  · ipureintro; exact etcdVerifyOff_of_env ((congrFun hE _).trans HEnv)
  imod etcdNetFs_start σ Hσ.1 $$ Hls with ⟨#Hos, -, Htree⟩
  imodintro
  -- the member's WAL area, from its machine's files
  iapply (wp_walAreas ⟨etcdDistGF_allG⟩ etcdFsExts_sat etcdFsExts_satL etcdFsExts_satM (extLocal Fs.fsExt σ.world) Hσ.1
    [memberDataDir m.name] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) Hσ.2
    (fun dd hdd => by
      rw [List.mem_singleton.1 hdd]
      exact dirFits_srvWalDirOf_memberDataDir m.name hnl)
    inferInstance (serverProg d i) rfl _) $$ Hos Htree
  iintro Hareas
  icases BigSepL.bigSepL_cons.1 $$ Hareas with ⟨Hwa, -⟩
  -- `server.initialize' #()`
  unfold serverProg
  wp_apply (server.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ server.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  -- the deployment's literal
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `MainDeployment(d, i)`, every callee plugged in
  have hMD : MainDeployment.specX (GF := etcdDistGF) := MainDeployment.wp_proofX (GF := etcdDistGF) zap.NewNop.wp_proof
      (MainDeploymentLogger.wp_proofX wp_WellFormed ConfigOf.wp_proof
        (MainLogger.wp_proofX (proxyEnvSet.wp_proof os.Getenv.wp_linked) inCluster.wp_proof
          (serverConfig.wp_proof etcdstart.features.wp_NewDefaultServerFeatureGate)
          (fun NX on => NewServer_dist.wp_proofX NX (wp_NewServerGAtAX NX) on) EtcdServer.wp_Start
          (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof)
          NewPeerHandler_dist.wp_proof PeerServe_dist.wp_proofG EtcdServer.ReadyNotify.wp_proof
          Serve_dist.wp_proof (holdForever.wp_proof time.Sleep.wp_proof)
          _root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange
          (fun {_} {_} => _root_.Perennial.EtcdGrove.bootstrap.wp_proof_dist) hCd
          mvcc.api.mvccApi_names_nonempty_law_holds))
  wp_apply (@hMD NX cap _ _ _ _ v d i m (distPs d) (distCtxs d) boot lm hm Hauth HNX Hfips Hmux Hbf (BootGoD.of_wf Hd) Hrun HLv
      Henv.underQuota Henv.repliesFit Henv.disk inferInstance)
    $$ [Htok Hwa Hshare]
  · iframe; iframe #
    iintro -
    itrivial
  ipureintro
  rfl

/-- **Member `i`'s machine's boot** (see the file header): the form `EtcdBootNC` asks of each member machine,
from its share `∃ c, memberShareD c d (distPs d) (distCtxs d) boot i`: `member_boot_distX` at the defaults
(`NX := lease.leasesNoExpiry`, `cap := false`). -/
theorem member_boot_dist [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (lm : lease.Mode) (Hlm : lm = .mono → lease.leasesNoExpiry)
    (Hauth : d.cfg.auth = true → lm = .revocable → lease.leasesNoExpiry)
    (i : Nat) (m : Member) (hm : d.members[i]? = some m) (σ : state) (Hσ : ServerStart m σ)
    (HEnv : (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"") (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (serverProg d i) σ
      (iprop(∃ c : ClusterNames, memberShareD (GF := etcdDistGF) c lm d (distPs d) (distCtxs d) boot i)) :=
  member_boot_distX d Hd boot Hbf Henv Hfips Hmux lm lease.leasesNoExpiry false Hlm Hauth (fun h => Or.inl h)
    i m hm σ Hσ HEnv Hbl

end server
end etcd_dist
end EtcdGrove
end Perennial

end
