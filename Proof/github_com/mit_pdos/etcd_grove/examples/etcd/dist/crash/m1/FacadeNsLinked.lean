/- Lean-first (no Rocq counterpart).

**Milestone 1, law (4) at the facade's realization, linked** (etcd-grove-d4 hSC, group "facade", 2026-12-11; rows G1,
G2). `newServer_law_bootOnly_linked` (G2's wrapper, `skel/NewServerFreshLaw4Linked.lean`) at member `i`'s boot-only
realization over `m1Parts c d bl i img` at the network's image predicate `img = (memberNet …).N.img`, with:
* the walk's contract (G1, `bootstrap.specFresh_holds`) over `walkF.hyps`: the Go callees that move no store (the
  etcdserver Link's linked results; `bootstrapCluster` linked here over its one pending callee,
  `config.ServerConfig.advertiseMatchesCluster`), the WAL store's operations (`walU_*_spec` over the walfs Link,
  `walU_create_specL` over the two #92 model gaps), the data store's (`dataU.*_holds` over the walfs `TouchDirAll`, the
  etcdserver `removeBackendDurably`), the maps' laws (`skelK_IF_*`), the masks and the WAL's mark;
* the stores' server rows (`walU_serverRows`), raft's lend (`facadeI_codeRLend`) and the facade's laws (`facadeL_*`,
  `walOf_madeNil`).
What is still owed is `M1Left` (each field names its row and owner). Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeTopLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshLaw4Linked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshMaps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWalkG
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUCreateLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalURows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUTouchS
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnap
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemoveWp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFS
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUServerRows

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section callees
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapCluster`, linked over its one pending callee** (`config.ServerConfig.advertiseMatchesCluster`, pending in
the etcdserver Link: `etc/link-lean-first-server.txt:1113`); the Link's `wp_bootstrapCluster` takes all ten pending
hypotheses of its section. -/
theorem m1_wp_bootstrapCluster [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := GF) (hG := hG)) :
    bootstrapCluster.spec (GF := GF) (hG := hG) :=
  bootstrapCluster.wp_proof
    (bootstrapNewClusterNoWAL.wp_proof
      (config.ServerConfig.VerifyBootstrap.wp_proof config.ServerConfig.wp_hasLocalMember hAdv config.wp_CheckDuplicateURL
        types.URLsMap.wp_String config.ServerConfig.wp_ShouldDiscover fmt.wp_Errorf)
      membership.wp_WithMaxLearners membership.wp_NewClusterFromURLsMap membership.RaftCluster.wp_MemberByName
      config.ServerConfig.wp_BootstrapTimeoutEffective wp_isMemberBootstrapped config.ServerConfig.wp_ShouldDiscover
      types.ID.wp_String fmt.wp_Errorf)
    wp_bootstrapClusterWithWAL

/-- **The fresh walk's Go callees** (`walkF.callees`), linked; `bootstrapCluster` over `advertiseMatchesCluster`. -/
theorem m1_walkCallees [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [MemStorReg GF]
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := GF) (hG := hG)) :
    etcd_dist.Skel.walkF.callees (GF := GF) (hG := hG) :=
  ⟨m1_wp_bootstrapCluster hAdv, wp_bootstrapRaft, config.ServerConfig.wp_MemberDir, config.ServerConfig.wp_WALDir,
    config.ServerConfig.wp_PeerDialTimeout, rafthttp.wp_NewRoundTripper, go_humanize.wp_Bytes, zap.Logger.wp_Warn,
    zap.wp_Error, zap.Logger.wp_Info, zap.wp_Uint, zap.wp_String, zap.wp_Int', fmt.wp_ErrorfWrap, wp_marshalWALMetadata,
    membership.RaftCluster.wp_IDFrac⟩

end callees

namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- The client mask of the WAL store (`WalU.FW`'s `M`) holds the member invariant's namespace. -/
theorem memberUN_sub_walMU : (↑memberUN : CoPset) ⊆ WalFs.walAuMask \ ↑WalU.walStoreUN := by
  have h1 : (↑memberUN : CoPset) ## ↑Fs.osN := by unfold memberUN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑memberUN : CoPset) ## ↑Fs.osShN := by unfold memberUN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 : (↑memberUN : CoPset) ## ↑WalFs.walN := by unfold memberUN WalFs.walN; exact ndot_ne_disjoint nroot (by decide)
  have h4 : (↑memberUN : CoPset) ## ↑WalU.walStoreUN := by
    unfold memberUN WalU.walStoreUN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩,
    fun hn => h3 q ⟨hq, hn⟩⟩, fun hn => h4 q ⟨hq, hn⟩⟩

/-- The WAL store's invariant is openable inside `bootstrapBackend`'s update (`walU.isNone.law`'s mask: the data
store's client mask without the member invariant's namespace). -/
theorem walStoreUN_sub_dataMU : (↑WalU.walStoreUN : CoPset) ⊆ dataMU \ ↑memberUN := by
  have h1 : (↑WalU.walStoreUN : CoPset) ## (↑Fs.osN : CoPset) := by unfold WalU.walStoreUN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑WalU.walStoreUN : CoPset) ## (↑Fs.osShN : CoPset) := by unfold WalU.walStoreUN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 : (↑WalU.walStoreUN : CoPset) ## (↑Robust.dataN : CoPset) := by unfold WalU.walStoreUN Robust.dataN; exact ndot_ne_disjoint nroot (by decide)
  have h4 : (↑WalU.walStoreUN : CoPset) ## (↑(ndot nroot "etcdBackendDb") : CoPset) := by
    unfold WalU.walStoreUN; exact ndot_ne_disjoint nroot (by decide)
  have h5 : (↑WalU.walStoreUN : CoPset) ## (↑memberUN : CoPset) := by
    unfold WalU.walStoreUN memberUN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩,
    fun hn => h3 q ⟨hq, hn⟩⟩, fun hn => h4 q ⟨hq, hn⟩⟩, fun hn => h5 q ⟨hq, hn⟩⟩

section ns

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- The network's image predicate at generation `L` (law (4)'s `dataNamesOk` fixes the store's to it; I-S: the snapshot
directory holds images the network's peers sent, `srvImageM`, read at the generation's heap `⟨G, atCtx L⟩`,
`ImageOn.lean:116`). -/
abbrev m1Img (c : ClusterNames) (d : Deployment) : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF :=
  fun L => letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; (memberNet c.net (dirD d) c.γ).N.img

/-- **The network's image crosses a crash** (I-S; the data store's crash rows' premise): `srvImageM_gen`. -/
theorem m1Img_gen (c : ClusterNames) (d : Deployment) (L L' : GooseLocalGS etcdDistGF) :
    ⊢ (□ (∀ i D, m1Img c d L i D -∗ m1Img c d L' i D) : IProp etcdDistGF) := by
  have h : ∀ i D, m1Img c d L i D ⊢ m1Img c d L' i D := fun i D => srvImageM_gen G L L' _ i D
  iintro !>
  iintro %i %D H
  iapply (h i D)
  iexact H

/-- Member `i`'s boot-only realization at the network's image predicate. -/
abbrev m1R (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : ImgR etcdDistGF :=
  ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i (m1Img c d)) c d bl i)

/-- **What law (4) still owes at member `i`** (milestone 1's explicit leftovers; each field: its row, its owner). -/
structure M1Left (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : Prop where
  /-- pending in the etcdserver Link (`config.go`'s `advertiseMatchesCluster`; `bootstrapCluster`'s one pending callee) -/
  adv : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF)
  /-- pending in the etcdserver Link (`bootstrapBackend`'s metadata-snapshot law, `bootstrapBackendMetaSnap.spec`,
  `etc/link-lean-first-server.txt:1242`; `bootstrapBackend`'s callee) -/
  metaSnap : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    bootstrapBackendMetaSnap.spec (GF := etcdDistGF)
  /-- pending in the etcdserver Link (raft's `ConfState.String`; `recoverSnapshot`'s callee, under `bootstrapBackend`) -/
  csStr : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    raftpb.ConfState.String.spec (GF := etcdDistGF)
  /-- pending in the etcdserver Link (`bootClusterRows`, the cluster rows law; `Finalize`'s callee,
  `etc/link-lean-first-server.txt:1148`) -/
  rows : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    bootClusterRows.spec (GF := etcdDistGF)
  /-- pending in the etcdserver Link (`RaftCluster.Recover`'s folded spec; `Finalize`'s callee,
  `etc/link-lean-first-server.txt:1181`) -/
  recF : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    membership.RaftCluster.Recover.specFolded (GF := etcdDistGF)
  /-- row D5 (`bootCert.law`, the applyOn interim, pending the §5 ruling) -/
  cert : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → bootCert.law ((m1R c d bl i).FD L)
  /-- #92 model gap 7629824180 (`os.File.Write` of no bytes) -/
  wWrite : ∀ (L0 : GooseLocalGS etcdDistGF), letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L0⟩;
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩)
  /-- #92 model gap 7630202916 (`os.RemoveAll` below a directory) -/
  wRemove : ∀ (L0 : GooseLocalGS etcdDistGF), letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L0⟩;
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    os.RemoveAll.specSubSNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩)

/-- **The walk's hypotheses** (`walkF.hyps`, row G1) at member `i`'s realization, from `M1Left`. -/
theorem m1_walkHyps (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (h : M1Left c d bl i)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (h3 : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) : walkF.hyps (m1R c d bl i) L where
  callees := fun reg => by
    letI : MemStorReg etcdDistGF := ⟨reg⟩
    exact m1_walkCallees (hG := ⟨G, atCtx L⟩) (h.adv L)
  ex := fun cfg hcfg => WalU.walU_exist_spec
    (fun L0 => by letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩; intros; exact _root_.Perennial.EtcdGrove.walfs.wal.wp_ExistFree walCodec walSrvMr)
    (memberWalLoc (memberNameD d i)) L hL cfg hcfg.2
  un := fun cfg hcfg => WalU.walU_unsaved_spec
    (fun L0 => by letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩; intros; exact _root_.Perennial.EtcdGrove.walfs.wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply)
    (memberWalLoc (memberNameD d i)) L hL cfg hcfg.2
  dis := fun cfg hcfg => WalU.walU_discard_spec
    (fun L0 => by letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩; intros; exact _root_.Perennial.EtcdGrove.walfs.wal.wp_Discard walSrvMr)
    (memberWalLoc (memberNameD d i)) L hL cfg hcfg.2
  cr := fun cfg hcfg => WalU.walU_create_specL h.wWrite h.wRemove (memberWalLoc (memberNameD d i)) L hL cfg hcfg.2
  rm := fun cfg hcfg => dataU.removeBackendDurably.wp_proof (memberDataNU c d bl i) (m1Img c d) _ 0 L cfg hcfg.1.symm
    (wp_removeBackendDurably (hG := ⟨G, atCtx L⟩))
  bb := fun cfg hcfg => by
   letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
   have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by
     show @ThreadGS.threadBound etcdDistGF L.goose_threadGS ≤ 2 ^ 29
     rw [h3]; unfold etcdThreads; omega⟩
   have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
   exact dataU.bootstrapBackend_holds (memberDataNU c d bl i) (m1Img c d) _ 0 L cfg hcfg.1.symm
    (show (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit by unfold bootWB backend.wbInit; omega) trivial hT hR
    (bootstrapBackend.wp_proof config.ServerConfig.wp_BackendPath wp_bootstrapBackendExistFree wp_NewConsistentIndex
      storage.wp_NewBackendHooks storage.wp_OpenBackend consistentIndex.wp_SetBackend backend.backend.wp_BatchTx
      schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
      storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut
      backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
      mvcc.api.mvccApi_mvccW_alloc_law_holds (h.metaSnap L) wp_bootstrapBackendExistHolds
      (recoverSnapshot.wp_proof config.ServerConfig.wp_WALDir srvWalVSEFilesR_linked wp_newestSnapshotEntry
        go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
        go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof proto.CloneWalCs.wp_proof_linked
        raftpb.SnapshotMetadata.wp_GetIndexCC proto.SizeSnapshot.wp_proof_linked (h.csStr L) zap.wp_Uint64 zap.wp_Int'
        zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackend consistentIndex.wp_SetBackend
        consistentIndex.wp_ConsistentIndex)
      backend.backend.wp_Size backend.backend.wp_SizeInUse go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String
      schema.wp_Validate zap.Logger.wp_Error zap.wp_Error backend.backend.wp_Close wp_syncBackendDir)
    wp_bootstrapBackendExistHalf
  sn := fun cfg hcfg => by
   letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
   exact dataU.bootstrapSnapshot_holdsPre (memberDataNU c d bl i) (m1Img c d) _ 0 L cfg hcfg.1.symm
    _root_.Perennial.EtcdGrove.wp_bootstrapSnapshotPre
  td := fun cfg hcfg => dataU.touchData_holds (memberDataNU c d bl i) (m1Img c d) _ 0 L cfg hcfg.1.symm
    (_root_.Perennial.EtcdGrove.walfs.fileutil.wp_TouchDirAll (hG := ⟨G, atCtx L⟩))
  tm := fun cfg hcfg => dataU.touchMember_holds (memberDataNU c d bl i) (m1Img c d) _ 0 L cfg hcfg.1.symm
    (_root_.Perennial.EtcdGrove.walfs.fileutil.wp_TouchDirAll (hG := ⟨G, atCtx L⟩))
  fin := fun cfg _ => by
   letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
   exact dataU.Finalize_holds (memberDataNU c d bl i) (m1Img c d) _ 0 L cfg
    (bootstrappedCluster.Finalize.wp_proof (hG := ⟨G, atCtx L⟩) membership.RaftCluster.wp_IDO
      membership.RaftCluster.wp_SetID schema.wp_NewMembershipBackend membership.RaftCluster.wp_SetBackendFresh
      membership.RaftCluster.wp_Members membership.wp_ValidateMaxLearnerConfig membership.RaftCluster.wp_IsIDRemoved
      (h.rows L) (h.recF L) membership.RaftCluster.wp_Version bootstrappedCluster.wp_databaseFileMissing)
  close := by
   letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
   exact dataU.backendClose_holds (memberDataNU c d bl i) (m1Img c d) _ 0 L
    (bootstrappedBackend.wp_Close (hG := ⟨G, atCtx L⟩))
  snapIs := fun cfg hcfg => dataU.snapIs_holds (memberDataNU c d bl i) (m1Img c d) _ 0 L cfg hcfg.1.symm
  em := skelK_IF_removed _
  pi := skelK_IF_preImage _
  wn := WalU.walU_isNone (memberWalLoc (memberNameD d i)) L hL _ walStoreUN_sub_dataMU
  di := skelK_IF_discard _
  op := skelK_IF_open _
  cert := h.cert L hL
  cmk := skelK_IF_createMOk _
  mW := memberUN_sub_walMU
  mD := FDU_M (memberDataNU c d bl i) (m1Img c d) _ 0 L
  wh := fun _ => rfl

/-- **`walU.serverRows.law` at member `i`'s realization** (row C, `walU_serverRows` at `memberWalLoc`; I-W,
`wal.go:102-283`): the configuration's directories are the member's (`memberCfgOk`). -/
theorem m1_walRows (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walU.serverRows.law (m1R c d bl i) L := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro cfg id cid γw w hok
  obtain ⟨hdd, hwd⟩ := hok
  simp only [ImgR.bootOnly, ImgR.ofParts, m1Parts, memberParts, WalU.FW]
  exact WalU.walU_serverRows (memberWalLoc (memberNameD d i)) cfg id cid γw w hdd hwd (hdd ▸ hwd)

/-- **Law (4) at member `i`'s realization** (`ImgR.BootHyps.newServer`, rows G1, G2): G2's wrapper
`newServer_law_bootOnly_linked` with the walk's contract (`bootstrap.specFresh_holds` over `m1_walkHyps`), the stores'
server rows (`dataU.serverRows_holds`, `m1_walRows`), raft's lend (`facadeI_codeRLend`) and the facade's laws, from
`M1Left`. -/
theorem m1_ns (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (h : M1Left c d bl i) (hSO : Robust.MemberDiskI.StartOk c d bl) :
    Robust.MemberDiskI.newServer.law (ImgR.IB (m1R c d bl i)) c d bl i :=
  newServer_law_bootOnly_linked (ImgR.ofParts (m1Parts c d bl i (m1Img c d)) c d bl i) c d bl i
    (memberDataNU c d bl i).γsd Hd Hcls hb Henv Hfips hSO
    (fun L hL h3 => bootstrap.specFresh_holds _ L (m1_walkHyps c d bl i h hb L hL h3))
    (fun L hL => dataU.serverRows_holds _ (memberDataNU c d bl i) (m1Img c d) _ 0 L rfl
      (fun _ hcfg => hcfg.1) (fun _ _ _ _ hn => hn))
    (fun L hL => m1_walRows c d bl i L hL)
    (fun L hL => facadeI_codeRLend c d bl i (m1Img c d) _ 0 m1Extra L hL)
    (facadeL_run c d bl i (m1Img c d) _ 0 m1Extra)
    (fun L => facadeL_rowsSnap c d bl i (m1Img c d) _ 0 m1Extra L)
    (facadeL_dataPfx c d bl i (m1Img c d) _ 0 m1Extra)
    (facadeL_clId c d bl i (m1Img c d) _ 0 m1Extra)
    (facadeL_dataCl c d bl i (m1Img c d) _ 0 m1Extra rfl)
    (facadeL_builtC c d bl i (m1Img c d) _ 0 m1Extra)
    (facadeL_clbNil c d bl i (m1Img c d) _ 0 m1Extra)
    (fun md C A => walOf_madeNil md C A)
    (facadeL_cfgOk c d bl i (m1Img c d) _ 0 m1Extra)
    (fun L => facadeL_dataNamesOk c d bl i (m1Img c d) _ 0 m1Extra L)

end ns

section top

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **What milestone 1 still owes, at every member** (`M1Open`'s binders and premises, the image predicate fixed to the
network's, `m1Img`): `M1Left`. -/
def M1LeftOpen : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (boot : List LogEntry),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames) (i : Nat),
      d.WellFormed → (d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0) →
      receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d → crypto.fips140.GodebugFips140Off →
      M1Left c d boot i

theorem m1Open_of_left (h : M1LeftOpen) : M1Open := by
  intro _ _ _ _ _ _ _ _ _ d boot G π c i Hd Hcls Hrb Henv Hfips
  exact ⟨m1Img c d, fun hSO => ⟨m1Img_gen c d, m1_ns c d boot i Hd Hcls Hrb Henv Hfips (h d boot c i Hd Hcls Hrb Henv Hfips) hSO⟩⟩

end top

/-- **Milestone 1's boot-only robustness theorem** (`etcd_bootonly_robust.spec`) from `M1Left` at every member: what
is left is the Go callees still pending in the etcdserver Link (`advertiseMatchesCluster`, `bootstrapSnapshot`), the data
store's backend rows (D3: `bootstrapBackend`, `Finalize`, `Close`), the boot certificate (D5) and the two #92 model gaps
of `os` (`File.Write` of no bytes, `RemoveAll` below a directory). -/
theorem etcd_bootonly_robust_m1 (h : M1LeftOpen) : etcd_bootonly_robust.spec :=
  etcd_bootonly_robust_m1Open (m1Open_of_left h)

#print axioms etcd_bootonly_robust_m1

end Skel
end etcd_dist

end EtcdGrove
end Perennial
