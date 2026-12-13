/- W02, G1. Link the first bootstrap at the integrated member. Apply the
cluster and backend proofs to their actual dependencies, so the walk
does not depend on the old bootstrap filesystem or torn-WAL laws. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUCertCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFS
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemoveWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnap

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

/-- I-B. Specialize the existing backend proof at the hook read law. -/
theorem fresh_backend (L : GooseLocalGS etcdDistGF)
    (hMS : bootstrapBackendMetaSnap.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    EtcdGrove.bootstrapBackend.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hT hR
  exact bootstrapBackend.wp_proof config.ServerConfig.wp_BackendPath wp_bootstrapBackendExistFree
    wp_NewConsistentIndex storage.wp_NewBackendHooks storage.wp_OpenBackend consistentIndex.wp_SetBackend
    backend.backend.wp_BatchTx schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex
    zap.Logger.wp_Info zap.wp_Uint64 storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccW_alloc_law_holds hMS
    wp_bootstrapBackendExistHolds wp_recoverSnapshot backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close wp_syncBackendDir

/-- I-W. The member can open inside the WAL store's mask. -/
theorem member_wal_mask : (↑memberUN : CoPset) ⊆ (WalFs.walAuMask \ ↑WalU.walStoreUN) := by
  have h1 : (↑memberUN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑memberUN : CoPset) ## ↑WalU.walStoreUN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  have hs := Iris.Std.LawfulSet.mem_diff.1 (Iris.Std.LawfulSet.mem_diff.1 (memberUN_sub_dataMU q hq)).1
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨hs.1, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

/-- I-W, I-B. The no-WAL check is available during the nested data update. -/
theorem wal_data_mask : (↑WalU.walStoreUN : CoPset) ⊆ (dataMU \ ↑memberUN) := by
  have h1 : (↑WalU.walStoreUN : CoPset) ## ↑Robust.dataN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑WalU.walStoreUN : CoPset) ## ↑(ndot nroot "etcdBackendDb") := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑WalU.walStoreUN : CoPset) ## ↑memberUN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  have hs := Iris.Std.LawfulSet.mem_diff.1 (WalU.walStoreUN_sub_walAuMask q hq)
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨hs.1, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hq, hn⟩⟩

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-F, I-W, I-B. The complete G1 walk at this generation. Its open
dependencies are the advertised URL check, the backend hook read and
open certificate, and the WAL creation call. -/
theorem fresh_walk [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hMS : bootstrapBackendMetaSnap.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCreate : ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg) :
    bootstrap.specFresh (member c d bl i a) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by
    change @ThreadGS.threadBound etcdDistGF L.goose_threadGS ≤ _
    rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  let ℓ := memberWalLoc (memberNameD d i)
  let u := memberDataNU c d bl i
  let im := image c d bl
  let cl := (memberClD c d bl).γ.cl
  let p : BackendPU etcdDistGF := ⟨cl, 2^48 - 1⟩
  let z := W64 0
  have hTouch := touch c d bl i a L
  apply bootstrap.specFresh_holds
  refine {
    callees := fresh_callees L hAdv
    ex := fun cfg hc => WalU.walU_exist_spec ?_ ℓ L hL cfg hc.2
    un := fun cfg hc => WalU.walU_unsaved_spec ?_ ℓ L hL cfg hc.2
    dis := fun cfg hc => WalU.walU_discard_spec ?_ ℓ L hL cfg hc.2
    cr := hCreate
    bh := fun cfg _ => WalU.walU_backendHard_spec ℓ L _ cfg
    dwh := fun cfg _ => WalU.walU_dirWHard_spec ℓ L cfg
    oh := fun cfg _ => WalU.walU_openHard_spec ℓ L cfg
    rm := fun cfg hc => dataU.removeBackendDurably.wp_proof u im p z L cfg hc.1.symm wp_removeBackendDurably
    bb := fun cfg hc => dataU.bootstrapBackend_holds u im p z L cfg hc.1.symm
      (by change 2 ^ 48 - 1 + 7 + bootWB ≤ backend.wbInit; decide) trivial hT hR (fresh_backend L hMS) wp_bootstrapBackendExistHalf
    sn := fun cfg hc => dataU.bootstrapSnapshot_holdsPre u im p z L cfg hc.1.symm wp_bootstrapSnapshotPre
    td := fun cfg hc => (hTouch cfg hc).1
    tm := fun cfg hc => (hTouch cfg hc).2
    fin := fun cfg _ => dataU.Finalize_holds u im p z L cfg bootstrappedCluster.wp_Finalize
    close := dataU.backendClose_holds u im p z L bootstrappedBackend.wp_Close
    snapIs := fun cfg hc => dataU.snapIs_holds u im p z L cfg hc.1.symm
    em := skelK_IF_removed cl
    di := skelK_IF_discard cl
    op := skelK_IF_open cl
    pi := skelK_IF_preImage cl
    wn := WalU.walU_isNone ℓ L hL _ wal_data_mask
    cert := hCert
    cmk := skelK_IF_createMOk cl
    mW := member_wal_mask
    mD := memberUN_sub_dataMU
    wh := fun _ => rfl }
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _ _
    exact walfs.wal.wp_ExistFree walCodec walSrvMr
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _ _
    exact walfs.wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _ _
    exact walfs.wal.wp_Discard walSrvMr

/-- I-F, I-B, I-W. The actual first-start constructor through the handover inputs. At the open, the
certificate comes from the generation named by the pre-open handle. It
must preserve both resources of that handle. -/
theorem fresh_linked [π : NetProtoGS]
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hAdv : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hMS : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      bootstrapBackendMetaSnap.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCert : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      let u := memberDataNU c d bl i
      let im := image c d bl L
      ∀ (γd : GName) (g : DataGU), gnAt g γd →
        dataStoreInvU u im g γd ∗ dataCodePreUS u im g ⊢
        (dataStoreInvU u im g γd ∗ dataCodePreUS u im g) ∗
        □ ∀ lim : w64, openCertDefU (memberClD c d bl).γ.cl lim g)
    (hCreate : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ cfg, (member c d bl i a).cfgOk cfg →
        walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg) :
    newServerFresh.toHandover (member c d bl i a) a.seams (memberDataNU c d bl i).γsd c d bl i := by
  apply fresh_of_bootstrap c d bl i a Hd Hcls hb he hfips hs
  intro L hl ht
  apply fresh_walk c d bl i a L hl ht hb (hAdv L hl ht) (hMS L hl ht) _ (hCreate L hl ht)
  exact (bootCert_FDU_iff (memberDataNU c d bl i) (image c d bl)
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) L).2 (hCert L hl ht)

/-- I-F, I-B, I-W. Use the advertised-URL proof and the two linked OS
operations at the same member. The backend snapshot law and the guarded
open certificate are the two remaining inputs to this constructor. -/
theorem fresh_linked_ops [π : NetProtoGS]
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hMS : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      bootstrapBackendMetaSnap.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCert : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      let u := memberDataNU c d bl i
      let im := image c d bl L
      ∀ (γd : GName) (g : DataGU), gnAt g γd →
        dataStoreInvU u im g γd ∗ dataCodePreUS u im g ⊢
        (dataStoreInvU u im g γd ∗ dataCodePreUS u im g) ∗
        □ ∀ lim : w64, openCertDefU (memberClD c d bl).γ.cl lim g) :
    newServerFresh.toHandover (member c d bl i a) a.seams (memberDataNU c d bl i).γsd c d bl i := by
  exact fresh_linked c d bl i a Hd Hcls hb he hfips hs
    (fun L _ _ => config.ServerConfig.wp_advertiseMatchesCluster (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    hMS hCert (fun L hl _ => create c d bl i a L hl)

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
