/- Run the ordinary bootstrap walk with the guarded writer's fresh backend. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootHardPreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshWalkFinLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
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

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)


def memberFreshWriter (lw γl gr : GName) (γs : srvApi.KVSNames) : ImgR etcdDistGF :=
  { member c d bl i a with
    FD := fun L => freshWalkData (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L lw γl gr γs (seamLbStar c d i L) }

/-- The torn-WAL case needs only the original link, so the extra two shares may be discarded there. -/
theorem fresh_bhWriter [π : NetProtoGS] (lw γl gr : GName) (γs : srvApi.KVSNames)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : (member c d bl i a).cfgOk cfg) :
    walU.backendHard.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L)
      ((memberFreshWriter c d bl i a lw γl gr γs).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro _ _ γw γd ss Q Lk γr k0 Ir
  have h := fresh_bhPre c d bl i a L hL (fun _ => iprop(True)) cfg hc
  simp only [member, ImgR.ofParts, parts, memberFreshWriter, freshWalkData, FDB] at h ⊢
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, ⟨%hpin, #Hlog, #Hlb⟩, H14, H15⟩ HΦ
  obtain ⟨rfl, hraft, hkv⟩ := hpin
  isimp only [freshWalkLink] at H14
  icases H14 with ⟨H14, -⟩
  iapply (h γw γd ss Q (crLink γr lw k0 γl) γr k0 Ir) $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15]
  · iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15
    iunfold openLinkB
    iframe Hlog Hlb
    isplitr
    · ipureintro; rw [hraft]; exact ⟨rfl, rfl, rfl, hkv.1⟩
    ihave Hcert := bootLinkCert_writer (writeLink (revisionLink γr lw)) γr k0 γl $$ Hlog
    iExactEq Hcert; rfl
  iexact HΦ

theorem fresh_walkWriter [π : NetProtoGS] (lw γl gr : GName) (γs : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) :
    bootstrap.specFresh (memberFreshWriter c d bl i a lw γl gr γs) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let ℓ := memberWalLoc (memberNameD d i)
  let u := memberDataNU c d bl i
  let im := image c d bl
  let cl := (memberClD c d bl).γ.cl
  let p : BackendPU etcdDistGF := ⟨cl, 2^48 - 1⟩
  have hne : Fs.FsNoErrOn (backendPathsOf u.dd) :=
    let ⟨Sio, hi, hp, h1, h2⟩ := etcdFsNoErr.ok
    ⟨Sio, hi, h1, h2, fun p _ => hp p⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  apply bootstrap.specFresh_holds
  refine {
    callees := fresh_callees L (by
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      exact config.ServerConfig.wp_advertiseMatchesCluster)
    ex := fun cfg hc => WalU.walU_exist_spec ?_ ℓ L hL cfg hc.2
    un := fun cfg hc => WalU.walU_unsaved_spec ?_ ℓ L hL cfg hc.2
    dis := fun cfg hc => WalU.walU_discard_spec ?_ ℓ L hL cfg hc.2
    cr := X04.create c d bl i a L hL
    bh := fun cfg hc => fresh_bhWriter c d bl i a lw γl gr γs L hL cfg hc
    dwh := fun cfg hc => WalU.walU_dirWHard_spec ?_ ℓ L hL cfg hc.2
    oh := fun cfg hc hU γw bkl =>
      WalU.walU_openHard config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
        raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
        srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked srvWalDrop_linked
        wp_unmarshalWALMetadata (memberWalLoc (memberNameD d i)) cfg hc.2 hU
        (WalU.walU_openHardStop config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
          raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
          srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked
          (memberWalLoc (memberNameD d i)) cfg) γw bkl
    rm := fun cfg hc => dataU.removeBackendDurably_holdsB u im sameImage p L cfg hc.1.symm
      hne wp_removeBackendDurably (seamLbStar c d i L)
    bb := fun cfg hc => dataU.bootstrapBackend_freshWalk u im sameImage p L lw γl gr γs (seamLbStar c d i L)
      cfg hc.1.symm rfl (fun _ _ _ h1 h2 => Eq.trans h1 h2)
      (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide) (by trivial) hT hR
    sn := fresh_snapshot_fdb c d bl i a L
    td := fun cfg hc => dataU.touchData_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    tm := fun cfg hc => dataU.touchMember_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    fin := fun cfg _ => dataU.Finalize_freshWalk u im sameImage p L lw γl gr γs (seamLbStar c d i L) cfg
    close := dataU.backendClose_freshWalk u im sameImage p L lw γl gr γs (seamLbStar c d i L)
    snapIs := fun cfg hc => dataU.snapIs_holdsB u im sameImage p L cfg hc.1.symm (seamLbStar c d i L)
    em := skelK_IF_removed cl
    di := skelK_IF_discard cl
    op := skelK_IF_open cl
    pi := skelK_IF_preImage cl
    wn := WalU.walU_isNone ℓ L hL _ wal_dataB_mask
    cert := by
      intro γd
      simp only [memberFreshWriter, freshWalkData, FDB]
      iintro H
      isplitl [H]; · iexact H
      itrivial
    cmk := skelK_IF_createMOk cl
    mW := member_wal_mask
    mD := memberUN_sub_dataMB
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
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _
    exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable


end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
