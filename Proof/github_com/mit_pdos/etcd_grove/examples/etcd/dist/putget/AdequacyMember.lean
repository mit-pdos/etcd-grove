/- Lean-first (no Rocq counterpart).

# `etcd/dist/putget`: the member machine's boot, over the interim cross-machine axioms (`notes/putget-dist-plan.md`, sections 10 and 12)

`member_boot`: the member machine's boot program (`putget.initialize' #()`, then `putget.Member(peer, client)`)
is safe from the member's share of the distributed start (`memberShare` at the cluster's names `c`) and its whole
start (`DistBootWpST`: its files' and listeners' start resources, no package initialized, its main thread's
token, the logic's bounds: at most `2 ^ 48` receipts, the thread bound `putgetThreads`).
Linked: `Member.wp_proof` at its callees' linked results (`etcdstart`'s `Link`, `zap.NewNop`'s,
`time.Sleep`'s, and `etcd_dist.Serve_dist.wp_proof_lit`, a theorem since 2026-12-19, until then a trust-boundary
axiom), `putget`'s `wp_initialize'`.

The steps: the file extension's start (`etcdNetFs_start`); the member's WAL area from its machine's files
(`wp_walAreas`, over `MemberFiles`: `FsInit` and `etcdWalAreasInit` of its data directory); the package's
initialization (`wp_initialize'`, from no package initialized and the registration rights of its packages' metric IDs,
allocated here as the machine's registry ghost state, `PromRegGS`, from `putget_regQsOk`; prom-registry,
2026-11-23); `Member`.

**No named hypotheses** (2026-11-24): the member's data directory needs no token of its own (`bootstrap`'s
slot `wal.bootRes` takes only its fresh areas, `memberAreasFresh`, from its machine's files), and the
metric IDs' registration rights are allocated here (prom-registry).

`ETCD_VERIFY` off (`EtcdVerifyOff`) is the statement's `HEnv`, passed in (`member_boot`'s `HEnv`); no HTTP proxy
variable set (`noProxyEnv`) is its `HProxy`.
That a valid address's peer URL `http://a` is plain (`host:port`) is proved (`etcd_dist.addrOk_plainPeerURL`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Member
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOnNCLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.holdForever
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.AddrOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.decimal
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.PkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Adequacy
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.BootOneLinked
public import Proof.go_uber_org.zap.NewNop
public import Proof.google_golang_org.protobuf.proto.MarshalBootConfChangeLinked
public import Perennial.Proof.time.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Net.Statement.DistBridgeExts
public import Net.Statement.DistCrashAdequacy

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_putget_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue etcdNetExts_hasReflect etcdNetExts_hasClock
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS

/-- The IDs `putget`'s packages register (their metric names' label-free descriptor IDs and `v3rpc`'s
server metrics' IDs, in `regQs`' order; computed with xxhash64, checked by the kernel in `putget_regQsOk`;
prom-registry, 2026-11-23). -/
def putgetRegKeys : List w64 :=
  [0x12ecdedc778f3f77, 0x941bc6987bc67e, 0x7101fccce4402794, 0x7b72a8b4bcbdf935,
   0x956781f001b8dcda, 0x9b9d2940e1817917, 0x87922d5d3e0394ce, 0x86fdf958ebe12cab,
   0xfd1dace7fe08162a, 0xd25d2eea61b81a6e, 0x3c833a61823e1745, 0x280c7454d7415ee8,
   0x5172ebdf56c61e14, 0x9bb43ba7b8461693, 0x92475b9e44836a19, 0xa0677e433bae1dfa,
   0xe6bb177a889ee40f, 0xb5bf9ed8b4996b5, 0xeb51843e9fe7b61f, 0xf293d457bf13af17,
   0x6ac118629bed5903, 0x4aa04489ac2b734b, 0x4ab58b8498228b63, 0x31b044d75943f6dd,
   0x5a080044ea5fdf1a, 0x958bb1c4f0e3d61, 0xd537c2a29197bfe6, 0x38df0bda13eced78,
   0xc5eca1b74fabe814, 0x714bc8e301bc1919, 0x7c09ff7fdc8bd9e2, 0xca706d4e58b535eb,
   0x7eaca73262315545, 0xcfa3e07e6efd0dda, 0x94a3ca5582a08ac8, 0xf4dff1e237623d2,
   0x9a0496b0ef986279, 0x6c3eea8e7dbd9701, 0x1c4edd07e42b3902, 0xa41ef058a0a6b2e,
   0x1ac7b57ed76461ba, 0xe6d60bdb6ca2ca2f, 0xe233596477e3f822, 0xf4109d5f6085f482,
   0x8d957e41d1d11d17, 0x1f7b18004d0507ca, 0x9e66b7f695a88383, 0x606eb6c3266940a1,
   0xccb7c98c879ff20c, 0xdca4bc9464724b6, 0xce41c40aa2166e13, 0xe7cd4a7e1ce001f2,
   0x6c80ca5a0a06a60f, 0xc415d620f8a840b3, 0xc174f386755af284, 0x8e2ca5829b1415ca,
   0xf76aa9ea6954a561, 0x79460c68f240b0ab, 0x50db1f551c79b595, 0x84b7397632eb946f,
   0x2b3902ff335816f9, 0x6a15a11de7b828c4, 0x342d1ac3e8fccf46, 0x8652a92ef6ff21a5,
   0x79b607416929bc6b, 0xb617c6d2d636f8d3, 0x8cdefdfd7fbe0f89, 0x4d5dbff2abdff296,
   0x2f589e3e7676603c, 0x7d293418f489e89, 0x1cf0310f1f3cbc4d, 0xaf13cf18762e0410,
   0xab20cb33e635a4d3, 0x4ea7aecf35604fe8, 0xdfccb0d5dbf98fee, 0x1329a594e50076ed,
   0xe21d9196734675f, 0x4f14727af435217b, 0x93f9374046090575, 0x1f18f72ac56b959b,
   0xb99f16de319e8327, 0x6f040a217f98b36f, 0x6e59011109180671, 0x11c28b1620be2404,
   0x7454d00abfa5eebd, 0x3990ae2951922721, 0xc6dbc11e1f9070ed, 0xee70855f50c035a7,
   0xe022592a562465ef, 0xc59e341e500edbf0, 0x4ff1a721c3c867d0, 0xddb5f8a18722005e,
   0x37b32b97f7de5f, 0x9c06bb0ca40cbda8, 0x23dbdcaf102f1686, 0x1de4f1c3b13fe482,
   0xe4ccc50c7daf4c9c, 0x9b8a677c6e6c1ef8, 0x7133d22463246355, 0xaa607cdd4f5c0a9a,
   0xb0bfadd1258d120e, 0xe5bc0e939f7dd45d, 0x35c8acd42298ce6b]

/-- **The registering packages' IDs can have their rights** (prom-registry, route (b)): decided by the
kernel once, over the IDs as literals (`mvccfull_regQsOk`). -/
theorem putget_regQsOk :
    prometheus.regQsOk github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.regQs :=
  prometheus.regQsOk_of_keys _ putgetRegKeys (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1600000 in
/-- **The member machine's boot** (see the file header). -/
theorem member_boot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Assumptions]
    [_root_.Perennial.errors.Assumptions]
    (peer client : GoString) (hlp : peer.length + 1 < 2 ^ 63) (hlc : client.length + 1 < 2 ^ 63)
    (id : w64) (ctxs : List (List w8)) (boot : List LogEntry) (Hbf : etcdstart.BootFacts id ctxs boot)
    (Hbuq : apply.backendUnderQuota) (Hrf : grpcRepliesFit)
    (Hdbo : storage.diskOk)
    (Hbg : etcdstart.BootGo1 name peer client id ctxs boot) (Hfips : crypto.fips140.GodebugFips140Off)
    (σm : state) (Hm : MemberFiles σm)
    (HEnv : (extLocal Fs.fsExt σm.world).env go!"ETCD_VERIFY" = go!"") (Hbl : (extLocal Fs.fsExt σm.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (HProxy : ∀ k ∈ etcd_dist.proxyEnvKeys, (extLocal Fs.fsExt σm.world).env k = go!"")
    [G : GooseGlobalGS .hasLC putgetGF] [π : NetProtoGS] (c : etcd_dist.ClusterNames) :
    DistBootWpST putgetThreads putgetSteps (bootMember peer client) σm
      (memberShareIf (GF := putgetGF) peer client c ctxs boot id) := by
  intro hG hGG hL hrb hT
  unfold putgetSteps at hrb
  unfold putgetThreads at hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC putgetGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI : ReceiptBoundLe putgetGF (2 ^ 62) := ⟨by omega⟩
  haveI : ReceiptBoundLe putgetGF (2 ^ 48) := ⟨hrb⟩
  haveI : ThreadBoundLe putgetGF (2 ^ 28) := ⟨Nat.le_of_eq hT⟩
  haveI := etcdFsSemOk
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σm.world $$ Hls with ⟨%hE, Hls⟩
  -- (prom-registry) the machine's registration rights: a fresh ghost map of its packages' IDs, the
  -- machine's registry name
  imod (prometheus.regKeys_alloc (GF := putgetGF)
    github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.regQs putget_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS putgetGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := putgetGF)
    github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty
    (github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.getIsPkgInit (GF := putgetGF)) $$ Hgs
  ihave #Hvoff : ⌜EtcdVerifyOff (GF := putgetGF)⌝ $$ []
  · ipureintro; exact etcdVerifyOff_of_env ((congrFun hE _).trans HEnv)
  imod etcdNetFs_start σm Hm.1 $$ Hls with ⟨#Hos, -, Htree⟩
  imodintro
  -- the member's WAL area, from its machine's files
  iapply (wp_walAreas ⟨putgetGF_allG⟩ etcdFsExts_sat etcdFsExts_satL etcdFsExts_satM (extLocal Fs.fsExt σm.world) Hm.1
    [memberDataDir name] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) Hm.2
    (fun d hd => by
      rw [List.mem_singleton.1 hd]
      exact dirFits_srvWalDirOf_memberDataDir name (by decide))
    inferInstance (bootMember peer client) rfl _) $$ Hos Htree
  iintro Hareas
  icases BigSepL.bigSepL_cons.1 $$ Hareas with ⟨Hwa, -⟩
  -- `putget.initialize' #()`
  unfold bootMember
  wp_apply (github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _
    github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.getIsPkgInit_wf) $$ [Hown Hns]
    as ⟨Hown, #Hpkg⟩
  · iframe
  -- the package state given up: the program's start is over (`startOver`)
  ihave Hown := (ownInitializing_lb github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.getIsPkgInit) $$ Hown
  iapply fupd_wp
  imod (startOver_intro ⊤ github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.getIsPkgInit ∅) $$ Hown with #Hover
  imodintro
  -- no HTTP proxy variable set (`http.noProxyEnv`): the statement's `HProxy`; with the start over, `noProxyEnv`
  ihave #Hnp : etcd_dist.noProxyEnv (hG := hG) $$ []
  · iapply etcd_dist.noProxyEnv_intro
    isplitr
    · iunfold http.noProxyEnv; ipureintro; exact Fs.envAll_of (fun k hk => (congrFun hE k).trans (HProxy k hk))
    iexact Hover
  (try wp_auto)
  -- `putget.Member(peer, client)`
  -- (2026-11-24) `bootstrap`'s contract from the interim bootstrap axiom at Go's values (until then the
  -- statement's named Iris premise `Hprem`)
  ihave #Hsrvpkg : isPkgInit (PROP := IProp putgetGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- (#85 fsCtx, 2026-12-10) the interim bootstrap axioms' premise `bootFs.fsCtx.law`, from the closed theorem's `etcdFsNoErr`
  have hCd : bootFs.fsCtx.law (GF := putgetGF) := ⟨_, backend.theFs_eq putgetGF (ne := etcdFsNoErr)⟩
  ihave #Hpr := etcdstart.premises_holds name peer client (2 ^ 48 - 1) id ctxs boot (by decide) hCd Hfips Hbg $$ Hsrvpkg
  wp_apply (Member.wp_proof zap.NewNop.wp_proof etcdstart.wp_StartServerAt
      (holdForever.wp_proof time.Sleep.wp_proof) etcd_dist.Serve_dist.wp_proof_lit
      (AddrOk.wp_proof decimal.wp_proof) mvcc.api.mvccApi_names_nonempty_law_holds
      _root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange
      peer client id ctxs boot c Hbf hlp hlc
      (by unfold srvLevels srvLevelK srvRevokeK; rw [hT]; decide) Hbuq Hrf Hdbo inferInstance)
    $$ [Htok Hwa Hshare]
  · iframe Htok
    iintro %hg
    iunfold memberShareIf at Hshare
    ispecialize Hshare $$ %hg
    iframe; iframe #
  ipureintro
  rfl

end etcd_putget_dist
end EtcdGrove
end Perennial

end
