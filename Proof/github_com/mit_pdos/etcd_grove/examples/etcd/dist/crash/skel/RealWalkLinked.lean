/- W02, G1. Link the first bootstrap at the integrated member. Apply the
cluster and backend proofs to their actual dependencies, so the walk
does not depend on the old bootstrap filesystem or torn-WAL laws. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnapPure
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapPre
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemoveWp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFDB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardLent
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardStop
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataBornSnapshotLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTake
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsStoreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpenGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSync
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentStartup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBhLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardVseLone

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 320000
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
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

/-- I-F. Cluster verification needs only the advertised URL check. -/
theorem fresh_callees (L : GooseLocalGS etcdDistGF)
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (reg : GName) :
    letI : MemStorReg etcdDistGF := ⟨reg⟩
    walkF.callees (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) := by
  letI : MemStorReg etcdDistGF := ⟨reg⟩
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  refine ⟨?_, wp_bootstrapRaft, config.ServerConfig.wp_MemberDir, config.ServerConfig.wp_WALDir,
    config.ServerConfig.wp_PeerDialTimeout, rafthttp.wp_NewRoundTripper, go_humanize.wp_Bytes,
    zap.Logger.wp_Warn, zap.wp_Error, zap.Logger.wp_Info, zap.wp_Uint, zap.wp_String,
    zap.wp_Int', fmt.wp_ErrorfWrap, wp_marshalWALMetadata, membership.RaftCluster.wp_IDFrac⟩
  exact bootstrapCluster.wp_proof
    (bootstrapNewClusterNoWAL.wp_proof
      (config.ServerConfig.VerifyBootstrap.wp_proof config.ServerConfig.wp_hasLocalMember hAdv
        config.wp_CheckDuplicateURL types.URLsMap.wp_String config.ServerConfig.wp_ShouldDiscover fmt.wp_Errorf)
      membership.wp_WithMaxLearners membership.wp_NewClusterFromURLsMap membership.RaftCluster.wp_MemberByName
      config.ServerConfig.wp_BootstrapTimeoutEffective wp_isMemberBootstrapped config.ServerConfig.wp_ShouldDiscover
      types.ID.wp_String fmt.wp_Errorf)
    wp_bootstrapClusterWithWAL

/-- I-B, I-F. Link `bootstrapBackend.wp_proofHard` (Case 2 of W02 `bh`, `¬ bkPreImageU D0`, no meta-read law). -/
theorem fresh_backend_hard (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : config.ServerConfig) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (WPre WPost : IProp etcdDistGF),
      ({{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
            zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
        {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
      bootstrapBackend.specHard cfg WPre WPost := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS etcdDistGF := atCtx L1
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L1⟩
  intro WPre WPost hVSE hT hR
  exact bootstrapBackend.wp_proofHard cfg WPre WPost config.ServerConfig.wp_BackendPath wp_NewConsistentIndex
    storage.wp_NewBackendHooks storage.wp_OpenBackend consistentIndex.wp_SetBackend backend.backend.wp_BatchTx
    schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut
    backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket backend.backend.wp_ReadTx backend.readTx.wp_RLock backend.readTx.wp_RUnlock
    backend.readTx.wp_UnsafeRange config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
    proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
    proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Int'
    storage.wp_RecoverSnapshotBackend backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close

/-- I-F. Check the database name on code's fractional claim. -/
theorem fresh_exist_half (L : GooseLocalGS etcdDistGF) :
    EtcdGrove.bootstrapBackend.existHalfIff.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact bootstrapBackendExistHalf.wp_proofIff
    _root_.Perennial.EtcdGrove.walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist

/-- I-W. The member can open inside the WAL store's mask. -/
theorem member_wal_mask : (↑memberUN : CoPset) ⊆ (WalFs.walAuMask \ ↑WalU.walStoreUN) := by
  have h1 : (↑memberUN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑memberUN : CoPset) ## ↑WalU.walStoreUN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  have hs := Iris.Std.LawfulSet.mem_diff.1 (Iris.Std.LawfulSet.mem_diff.1 (memberUN_sub_dataMU q hq)).1
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨hs.1, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

/-- I-W, I-B. The no-WAL check is available during the nested update of the born data store (`FDB`'s mask
`dataMB`). -/
theorem wal_dataB_mask : (↑WalU.walStoreUN : CoPset) ⊆ (dataMB \ ↑memberUN) := by
  have h1 : (↑WalU.walStoreUN : CoPset) ## ↑dataBN := by unfold dataBN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑WalU.walStoreUN : CoPset) ## ↑(ndot nroot "etcdBackendDb") := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑WalU.walStoreUN : CoPset) ## ↑memberUN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  have hs := Iris.Std.LawfulSet.mem_diff.1 (WalU.walStoreUN_sub_walAuMask q hq)
  unfold dataMB
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨hs.1, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hq, hn⟩⟩

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-W, I-R. **W27's WAL rows at a first start, at the member** (`freshSeamW.law`; WAL lead 23, codex-1's caller tie,
its `w18At_after_hide` shape): the fresh code handle `codeWFL` gives `sdAtR`, `allocatedR` and the generation's pin at
its own binding (`walPinF γf (γw, u.γc)` with `storeBindR γw u.γc u.x`, `Qs`'s existential), and the node's rows
`memberRn` at the started node (`γrn.walK`, `γrn.wal.h`) give its binding, the area at its WAL and the handed mark.
`hQ` names the seam's `Qo`/`Qs` (at RealCheck's inputs, `X04.seams`'s by definition). -/
theorem freshSeamW
    (hQ : ∀ L γw γd γf, (a.seams L γw γd γf).Qo = seamQo L γw γf ∧
      (a.seams L γw γd γf).Qs = seamQs d i L γw γd γf)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h) :
    freshSeamW.law (member c d bl i a) a.seams (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) := by
  intro L hL
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd γf wh γrn i0
  obtain ⟨hQo, hQs⟩ := hQ L γw γd γf
  rw [hQo, hQs]
  have hc : (member c d bl i a).CodeWF L γw γf wh =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf wh := by
    show a.codeWF L γw γf wh = _
    exact hcw L γw γf wh
  rw [hc]
  iintro #Hc #HRn
  imodintro
  isplitr
  · iexact Hc
  iunfold codeWFL at Hc
  icases Hc with ⟨-, %u, %g, #Hsd, #Hbu, #Ha, -, #HpK, -, #Hdu⟩
  ihave #Hp := walPinK_F γf γw u.ν.cm u.γc $$ HpK
  iunfold memberRn at HRn
  icases HRn with ⟨#Hfr, #Harea, #Hhd, #Hdn⟩
  icases freshRecU_recs (G := G) L γw (memberDataNU c d bl i).γsd γf γrn.walK $$ Hfr with ⟨-, #Hb, -⟩
  -- (I-W; WAL lead 84, codex-1's caller tie) the two lend records at `γw` name one committed log: the handover's
  -- deposit `u` (the live pin's) is the started node's
  ihave %hcm := WalU.depRecU_agree γw u γrn.walK $$ Hdu Hdn
  isplitr
  · iunfold seamQo; iframe Ha Hb Hhd
    iintro !> %l #Hl %hl
    iunfold Perennial.EtcdGrove.walCommitLb at Hl
    iapply floorNz_handed
    iunfold walPinNz
    iexists γw, u.γc, u.ν.cm, l
    iframe HpK
    isplitr
    · rw [hcm]; iexact Hl
    ipureintro; exact hl
  iunfold seamQs
  isplitr
  · iexists (memberDataNU c d bl i).γsd; iexact Hsd
  iframe Harea
  iexists u.γc, u.x
  iframe Hbu Hp

/-- I-W, I-R, I-S, I-B. **W27's own rows at a first start, at the member** (`freshSeamR.law`; WAL lead 24, ledger
"W02's `freshSeam.law` split by owner"): at `X04.seams` (`hKS`, `rfl` at RealCheck's inputs) they are the restart's:
`seams_tkMono`, `seams_rmOpt`, `seams_cb`; `Mem` from the core's raft names (`freshReturn`'s) and the node's snapshot
location; `Rm` the born store's (`rfl`); `RD` is `True`. -/
theorem freshSeamR (π : NetProtoGS) (hKS : a.seams = seams G π bl c d i) :
    freshSeamR.law (member c d bl i a) a.seams (memberDataNU c d bl i).γsd c.γ := by
  intro L hL
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro srv ρ γw γd γf γrn r hr hsl
  rw [hKS]
  refine ⟨fun s c0 => ⟨seams_tkMono c d bl i π L γw γd γf s c0, seams_rmOpt c d bl i π L γw γd γf s c0⟩,
    ⟨⟨r, hr⟩, ?_⟩, rfl, seams_cb c d bl i π L γw γd γf, seams_hn c d bl i π L γw γd γf, ?_⟩
  · rw [hr] at hsl; exact hsl
  · show ⊢ (iprop(True) : IProp etcdDistGF)
    ipureintro; trivial

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
