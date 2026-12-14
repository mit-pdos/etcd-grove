/- Lean-first (no Rocq counterpart).

W02, G1/G2, I-B, I-F, I-L. **The fresh bootstrap walk through the selected server rows** (#92 7695358265). The actual
`hBoot` of `NewServer.wp_specFreshK` at the member, at read mode `true`, the apply share `some ¼` and the handover
evidence `backendHoBSel` indexed by the open's apply names `γA` (`X04.bootFreshK_sel`):
* the walk (`bootstrap.specFresh_holds`) runs at `memberSel`, the member with the born store's selected facade `FDBSel`
  (`m1/DataBornFreshUISel`), so that `bootstrapBackend(cfg, false)` is the guarded opener (`wp_dataU_bootstrapBackend_holdsB_SelG`),
  the error paths' `Close` the guarded or the released one, and `Finalize` releases the guard
  (`wp_dataBorn_finalize_wp_selG`), all of `m1/FreshBackendSelLinked`, at the same `γA` and the actual writer link;
* its post goes through `dataBorn.serverRows_alarm_sel` (in place of `dataU.serverRows.law`) and the WAL's rows
  (`fresh_walRows`) into `bootOkKP` (`bootOkKP_of_partsF`).
Inputs left: `hCert` (`bootCert.law` at `FDB`, as `fresh_linked_fdb`), `hCertSel` (the guarded opener's certificate
`openCertBSelG`, its stages `1 ≤ n`: zeldovich-codex-1's) and `hCreate` (as `fresh_linked_fdb`). Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshSeam
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshCoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshBackendSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUISel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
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

/-- I-B, I-F, I-L. **The member at the born store's selected facade** (`FDBSel`; every other part the member's). -/
def memberSel : ImgR etcdDistGF :=
  { member c d bl i a with
    FD := fun L => FDBSel (memberDataNU c d bl i) (image c d bl) sameImage ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L
      (seamLbStar c d i L) }

/-- I-B, I-F, I-L. **`bootstrapBackend(cfg, false)` at `FDBSel`**: the guarded selected opener at the writer link the
open link names. -/
theorem fresh_bbSel (L : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) :
    ∀ cfg, (memberSel c d bl i a).cfgOk cfg →
      dataU.bootstrapBackend.spec (hG := ⟨G, atCtx L⟩) ((memberSel c d bl i a).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  intro cfg hc γd ss Q Lk γr k0 Ir
  simp only [memberSel, FDBSel, FDB, backendUSel, openLinkSel]
  iintro %Φ ⟨Hpkg, Hzap, Hcfg, Hfg, Hev, #Htp, Hlc, HUS, Hsn, ⟨-, #HcS⟩, ⟨#Hol, %hLk⟩, HLB, HIr, HAU⟩ HΦ
  obtain ⟨lw, γl, rfl⟩ := hLk
  iapply (wp_dataU_bootstrapBackend_holdsB_SelG (memberDataNU c d bl i) (image c d bl) sameImage
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L cfg hc.1.symm rfl (fun _ _ _ h1 h2 => Eq.trans h1 h2)
    (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide) (by trivial) hT hR (fresh_exist_half L)
    (seamLbStar c d i L) γd ss Q lw γl γr k0 Ir) $$ [Hpkg Hzap Hcfg Hfg Hev Hlc HUS Hsn HLB HIr HAU]
  · iframe Hpkg Hzap Hcfg Hfg Hev Htp Hlc HUS Hsn HcS Hol HLB HIr HAU
  inext
  iintro %bkl %err Hpost
  iapply HΦ
  icases Hpost with (⟨%He, HQ, HO, Hsn, HB⟩ | %He)
  · ileft
    iframe HQ HO Hsn
    isplitr
    · ipureintro; exact He
    iexists lw, γl
    iframe HB
    ipureintro; rfl
  · iright; ipureintro; exact He

/-- I-B, I-F. **`Finalize` at `FDBSel`**: the guard ends here (`backendBSelG` → `backendBSel … true` with `finB`). -/
theorem fresh_finSel (L : GooseLocalGS etcdDistGF) :
    ∀ cfg, (memberSel c d bl i a).cfgOk cfg →
      dataU.Finalize.spec (hG := ⟨G, atCtx L⟩) ((memberSel c d bl i a).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg hc U c' s bc sto bw γd bkl Lk γr k0 Ir hsto hhw hmem hinit hid
  simp only [memberSel, FDBSel, FDB, backendUSel]
  iintro %Φ ⟨Hpkg, Hzap, Hc, Hs, Hw, Hcl, HO, ⟨%lw, %γl, %hLk, HB⟩, Hpre⟩ HΦ
  subst hLk
  iapply (wp_dataBorn_finalize_wp_selG (memberDataNU c d bl i) (image c d bl) sameImage
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L cfg (seamLbStar c d i L) U c' s bc sto bw γd bkl lw γl γr k0 Ir
    hsto hhw hmem hinit hid) $$ [Hpkg Hzap Hc Hs Hw Hcl HO HB Hpre]
  · iframe Hpkg Hzap Hc Hs Hw Hcl HO HB Hpre
  iexact HΦ

/-- I-B, I-F. **`Close` on the error paths at `FDBSel`**: the guarded handle before `Finalize`, the released one after. -/
theorem fresh_closeSel (L : GooseLocalGS etcdDistGF) :
    dataU.backendClose.spec (hG := ⟨G, atCtx L⟩) ((memberSel c d bl i a).FD L) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γd bk Lk γr k0 Ir cfg fin
  cases fin
  · simp only [memberSel, FDBSel, FDB, backendUSel]
    iintro %Φ ⟨Hpkg, HO, ⟨%lw, %γl, %hLk, HB⟩⟩ HΦ
    subst hLk
    iapply (wp_dataBorn_backendClose_wp_selG (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (seamLbStar c d i L) γd bk lw γl γr k0 Ir cfg) $$ [Hpkg HO HB]
    · iframe Hpkg HO HB
    iexact HΦ
  · simp only [memberSel, FDBSel, FDB, backendUSel]
    exact dataBorn.backendClose_wp_sel (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (bootstrappedBackend.wp_Close (hG := ⟨G, atCtx L⟩))
      (seamLbStar c d i L) γd bk Lk γr k0 Ir cfg true

/-- I-F, I-B. **The torn first `Save`'s open at `FDBSel`** projects `FDB`'s certificate and link out of `FDBSel`'s. -/
theorem fresh_bhSel (W : WalUI etcdDistGF) (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : walU.backendHard.spec (hG := ⟨G, atCtx L⟩) W ((member c d bl i a).FD L) cfg) :
    walU.backendHard.spec (hG := ⟨G, atCtx L⟩) W ((memberSel c d bl i a).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro _ _ γw γd ss Q Lk γr k0 Ir
  simp only [member, ImgR.ofParts, parts, memberSel, FDBSel, FDB, openLinkSel] at h ⊢
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, ⟨H11, -⟩, H12, ⟨H13, -⟩, H14, H15⟩ HΦ
  iapply (h γw γd ss Q Lk γr k0 Ir) $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15]
  · iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  iexact HΦ

/-- I-B, I-L. **The open's certificate at `FDBSel`**: `FDB`'s (`hCert`) with the guarded opener's (`hCertSel`). -/
theorem fresh_certSel (L : GooseLocalGS etcdDistGF)
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCertSel : ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
      ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelG (memberDataNU c d bl i) L γd) :
    bootCert.law ((memberSel c d bl i a).FD L) := by
  intro γd
  simp only [member, ImgR.ofParts, parts, memberSel, FDBSel, FDB] at hCert hCertSel ⊢
  iintro H
  icases hCert γd $$ H with ⟨H, #Hc⟩
  icases hCertSel γd $$ H with ⟨H, #Hs⟩
  iframe H Hc Hs

/-- I-F, I-W, I-B. **The G1 walk at `memberSel`** (`fresh_walk`'s, with the selected opener, `Finalize`, `Close`,
the certificate and the torn path's open at `FDBSel`). -/
theorem fresh_walkSel [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCertSel : ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
      ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelG (memberDataNU c d bl i) L γd)
    (hCreate : ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg) :
    bootstrap.specFresh (memberSel c d bl i a) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let ℓ := memberWalLoc (memberNameD d i)
  let u := memberDataNU c d bl i
  let im := image c d bl
  let cl := (memberClD c d bl).γ.cl
  let p : BackendPU etcdDistGF := ⟨cl, 2^48 - 1⟩
  have hne : Fs.FsNoErrOn (backendPathsOf u.dd) :=
    let ⟨Sio, hi, hp, h1, h2⟩ := etcdFsNoErr.ok
    ⟨Sio, hi, h1, h2, fun p _ => hp p⟩
  apply bootstrap.specFresh_holds
  refine {
    callees := fresh_callees L (by
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      exact config.ServerConfig.wp_advertiseMatchesCluster)
    ex := fun cfg hc => WalU.walU_exist_spec ?_ ℓ L hL cfg hc.2
    un := fun cfg hc => WalU.walU_unsaved_spec ?_ ℓ L hL cfg hc.2
    dis := fun cfg hc => WalU.walU_discard_spec ?_ ℓ L hL cfg hc.2
    cr := hCreate
    bh := fun cfg hc => fresh_bhSel c d bl i a ((member c d bl i a).FW L) L cfg
      (walU_backendHard_FDB (memberWalLoc (memberNameD d i)) u im sameImage p L hL cfg
        hc.1.symm hc.2 rfl (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide)
        srvWalVSE_linked (WalU.walHardU_vse_torn_law_holds srvWalVSE_linked _) (fresh_exist_half L)
        (fun WPre WPost hVSE => fresh_backend_vse L hL cfg WPre WPost hVSE)
        (fun WPre WPost hVSE => fresh_backend_hard L hL cfg WPre WPost hVSE) (seamLbStar c d i L))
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
    bb := fresh_bbSel c d bl i a L ht hb
    sn := fresh_snapshot_fdb c d bl i a L
    td := fun cfg hc => dataU.touchData_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    tm := fun cfg hc => dataU.touchMember_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    fin := fresh_finSel c d bl i a L
    close := fresh_closeSel c d bl i a L
    snapIs := fun cfg hc => dataU.snapIs_holdsB u im sameImage p L cfg hc.1.symm (seamLbStar c d i L)
    em := skelK_IF_removed cl
    di := skelK_IF_discard cl
    op := skelK_IF_open cl
    pi := skelK_IF_preImage cl
    wn := WalU.walU_isNone ℓ L hL _ wal_dataB_mask
    cert := fresh_certSel c d bl i a L hCert hCertSel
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

/-- W02, I-B, I-F, I-L. **The actual `hBoot` of `NewServer.wp_specFreshK` at the member, through the selected rows**
(see the file header): `bootFreshK.law` at read mode `true`, the apply share `¼` and the handover evidence
`backendHoBSel` at the open's apply names, from the walk at `memberSel`, `dataBorn.serverRows_alarm_sel` and the WAL's
rows. -/
theorem bootFreshK_sel [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCertSel : ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
      ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelG (memberDataNU c d bl i) L γd)
    (hCreate : ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    bootFreshK.law (member c d bl i a) L true (some (1 : Qp).half.half)
      (fun γA L0 γd bkl Lk Ir cfg γB i0 => backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L0 γd bkl
        Lk Ir cfg γA γB i0 (seamLbStar c d i L0)) := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : GooseLocalGS etcdDistGF := atCtx L
  have hW : bootstrap.specFresh (memberSel c d bl i a) L := fresh_walkSel c d bl i a L hL ht hb hCert hCertSel hCreate
  have hWl := fresh_walRows c d bl i a L hL
  intro _ _ cfg U γ id ctxs N dir Lk γr k0 Ir img γsd γw γd γc γt γa γp γs d0 hcfg hdn hRcl hF hid hctx hdir hmem lw γl hLk
  subst hid hctx hdir
  obtain ⟨hcl0, hN, himg, hsd⟩ := hdn
  subst hN himg hsd
  obtain ⟨cl, vs, rule, boot, reg, snapLoc, log, fresh, props, fired, rdFresh, pend, authOn, mt⟩ := γ
  simp only at hcl0
  subst hcl0
  letI : MemStorReg etcdDistGF := ⟨reg⟩
  have hFD : (member c d bl i a).FD L = FDB (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (seamLbStar c d i L) := rfl
  simp only [bootstrap.specFresh, memberSel, FDBSel, FDB, openLinkSel, RHf, backendUSel] at hW
  simp only [hFD, FDB, RHf]
  iintro %Φ ⟨#Hpkg, Htok, #Hnet, Hws, Hds, #Hmi, Hbp, %Hpure, #Hzlg, Hfg, %Hvoff, #Hro, Hrauth, #Htp, #Hol, HLB, HIr⟩ HΦ
  ihave %hf : ⌜{ γr.raft.raft with reg := (memberDataNU c d bl i).γ.reg } = (memberDataNU c d bl i).γ ∧
      γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0⌝ $$ []
  · iunfold openLinkB at Hol
    icases Hol with ⟨%h, -⟩
    ipureintro; exact h
  obtain ⟨hraft, hpre, hai0, -⟩ := hf
  iapply wp_fupd
  iapply (hW cfg U _ (2 ^ 48 - 1) Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hRcl hF) $$ [Htok Hws Hds Hbp Hfg Hrauth HLB HIr]
  · iframe Hpkg Htok Hnet Hws Hds Hmi Hbp Hzlg Hfg Hro Hrauth Htp Hol HLB HIr
    ipureintro; exact ⟨Hpure, Hvoff, ⟨lw, γl, hLk⟩⟩
  inext
  iintro %b %err ⟨Htok, Hpost⟩
  icases Hpost with (%Herr | ⟨%Herr, %bs, %sto, %bw, %bc, %bv, %bkl, %h, %ss, %be, Hb, Hsto, Hbw, Hbc, Hbv,
    %Hrec, #Hprt, Hrr, Hcr, HclBe, Hfin, Hds, Hbk, Hsn, #Hss, Hwh, HwA, #H0⟩)
  · imodintro
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact Herr
  obtain ⟨Hbkl, Hwrec, Hssq, hok⟩ := Hrec
  let γlt := { γr.kv.lt with mt := (memberDataNU c d bl i).γ.mt }
  let γk : KVNames := { γr.kv with c0 := W64 0, ch0 := (apply.alarmChain true false false), log0 := ([[], []] : mvcc.Log), lt := γlt }
  have hpin : kvPin (memberDataNU c d bl i).γ γk := ⟨rfl, rfl, rfl, rfl⟩
  ihave Hres := dataBorn.serverRows_alarm_sel (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L γd bkl be Lk γr k0 Ir cfg rfl hraft hpre hai0
      (mvcc.api.mvccApi_mvccImage_fresh_law_holds (hG := ⟨G, Robust.atCtxD L⟩))
      γk hpin (seamLbStar c d i L) $$ [Hds Hbk Hfin]
  · iframe Hds Hbk Hfin
  icases Hres with
    ⟨%bk, %γA, %cil, %dk, %D, %i0, %γf, %Hk, %Hdd, #Hbkpt, Hrows, Hnew, #HkR, HaK, Hck, HrDirs, #Hbd, #Hsi, Hds⟩
  obtain ⟨Hbe, HbD⟩ := Hdd
  subst Hbe
  iunfold bootRaftRows at Hrr
  icases Hrr with ⟨Hrb, %Hvs, %hlog⟩
  iunfold bootClusterRows at Hcr
  iNamed Hcr
  obtain ⟨Hnid, Hrm⟩ := Hbc
  ihave #Hpin : iprop(∃ γf' : GName, bornPinD γd γf' ∗
      □ snapDirInvH (config.snapDirOf cfg.DataDir') (memberDataNU c d bl i).γsd (image c d bl L)
        (rmTB γf' (seamLbStar c d i L γf'))) $$ []
  · iexists γf
    have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hcfg.1.symm
    rw [← hdd]
    isplitr
    · iexact Hbd
    imodintro; iexact Hsi
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; exact Herr
  iintro Hnc
  imod (hWl cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') γw h hcfg) $$ Hnc Hwh HwA with
    ⟨Hnc, %hw, HwL, Harea, Hlend, Hho, HwA⟩
  imodintro
  iframe Hnc
  iexists i0, hw, bootGo.cid U cfg.InitialClusterToken', dk.γB
  iframe Hlend Hds HwA H0 Hpin
  isplitr [Hho]
  rotate_left
  · iexists h; iframe Hho
  obtain ⟨-, -, Hw', -⟩ := Hwrec
  rw [← Hbkl, ← Hssq] at *
  simp only [Option.getD_some]
  iapply (bootOkKP_of_partsF cfg U _ (2 ^ 48 - 1) b bs sto bk bw bc bv γA cil dk D i0 hw Hvs hlog hmem hok Hnid Hrm HbD Lk Ir
    (rd := true) (q := (1 : Qp).half.half)
    (fun γA => srvPr γr k0 γA.ph.ls)
    (fun γA dd Hk => iprop(srvHkRow γA dd.P γr k0 Hk ∗ ∃ bkl : Loc,
      srvAlarmK γA dd (batchLockInv γA (metaTMR (memberClD c d bl).γ.cl γA.ph dd.γB dd.P (Ir dd.γB) (fun _ => iprop(True))))
        γr k0 (backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L γd bkl Lk Ir cfg γA dd.γB i0
          (seamLbStar c d i L)))))
  rw [Hw']
  iframe Hb Hsto Hbkpt Hbw Hbc Hbv Hprt HwL Harea Hss Hrb Hck HrDirs
  isplitr [Hrows Hnew HaK]
  · iunfold bootClusterDone
    iframe Hcl Hrc Hrcd Hcid Hclg Hvcn Hmembers HclBe Hmem
    ipureintro; exact Hclnn
  isplitl [Hrows]
  · iExactEq Hrows; rfl
  iexists Hk
  iframe Hnew HkR
  iexists sto.backend'
  iexact HaK

/-! ### Fresh boot producer at `ciSavedFresh` + `bootSeal gBoot 0` + `freshRtMeta` → `NewServer.wp_specFreshKFreshRt` -/

/-- `bootOkKP_of_partsF` parameterized by CI predicate `CIP`, lock-data family `TM`, and meta-snapshot option `MSo`. -/
private theorem bootOkKP_of_partsFTM (L : GooseLocalGS etcdDistGF)
    [MemStorReg etcdDistGF]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (N : Nat) (b : Loc) (bs : bootstrappedServer) (sto : bootstrappedStorage)
    (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
    (h : WalH etcdDistGF)
    (hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot)
    (hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken')
    (hok : bootGo.membersOk cfg U) (hid : bc.nodeID' = bootGo.id cfg U)
    (hrm : bc.remotes' = slice.nil) (hD : bootBackendData γA d D) (Lk : TLink etcdDistGF)
    (Ir : backend.BNames → IProp etcdDistGF) {rd : Bool}
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp etcdDistGF)
    (X : ApplyNames → mvcc.KBReal → (backend.Data → IProp etcdDistGF) → IProp etcdDistGF)
    (q : Qp)
    (CP : GName → GName → w64 → w64 → w64 → IProp etcdDistGF)
    (CIP : ApplyNames → GName → GName → w64 → w64 → w64 → IProp etcdDistGF)
    (hCIP : CIP γA γA.reg γA.dn = CP γA.reg γA.dn)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI → IProp etcdDistGF)
    (MS : ApplyNames → IProp etcdDistGF)
    (hMS : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      □ (∀ TM' : ApplyPhys → backend.BNames → backend.BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI → IProp etcdDistGF,
        srvMetaSnap γ.cl γA TM') ⊢ □ MS γA) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (b ↦ bs : IProp etcdDistGF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦□ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.bootOkL cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' h ∗
      walAreaHeld h.toWalA 1 ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuilt cfg U bv ∗ bootClusterDone U cfg bc.cl' d.be ∗
      bootBackendRowsQTM cfg bk γA q cil d γ.cl CP (Lk := Lk) (rd := rd)
        (Hp := iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
      (∃ Hk : backend.Data → IProp etcdDistGF, backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (fun _ => iprop(True)))) (bootLeft N) d.be
        (bootGo.withMemBkts D) (some i0) (fun _ => Pr γA) (fun _ => Hk) ∗ X γA d Hk) ∗
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
      dataHalfKA cfg.DataDir' ⊢
    bootOkKP cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
      (bootGo.dir U cfg.InitialClusterToken') b (some i0) d.γB (Lk := Lk) (Ir := Ir) (hw := some h) (rd := rd)
      (Pr := Pr) (X := X) (q := q) (CIP := CIP) (TM := TM) (MSo := some MS) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  obtain ⟨hm0, hrk0, hkv, hdr, hme⟩ := bootBackendData_withMemBkts γA d D hD
  obtain ⟨-, hnd, hnz, hin⟩ := hok
  iintro ⟨Hb, Hsto, #Hbk, Hbw, Hbc, Hbv, #Hprt, HwL, Harea, #Hss, Hr, Hcl, Hbe, Hnew, Hck, HrDirs⟩
  iunfold bootRaftBuilt at Hr
  iNamed Hr
  iunfold bootClusterDone at Hcl
  iNamed Hcl
  iunfold bootBackendRowsQTM at Hbe
  iNamed Hbe
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  ihave Hwal : iprop(∃ h' : WalH etcdDistGF, ⌜(some h : Option (WalH etcdDistGF)) = none ∨ some h = some h'⌝ ∗
      wal.bootOkL cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' h' ∗
      (∃ qp, walAreaHeld h'.toWalA qp)) $$ [HwL Harea]
  · iexists h; iframe HwL; isplitr
    · ipureintro; exact Or.inr rfl
    · iexists 1; iexact Harea
  ihave #HmsOut : iprop(□ MS γA) $$ []
  · iapply hMS; iintro !>; iexact HmetaSnap
  ihave #HisCI' : isCI cil γA.ci (CIP γA γA.reg γA.dn) $$ []
  · rw [hCIP]; iexact HisCI
  iunfold bootOkKP
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, pv, bootGo.ps U cfg.InitialClusterToken', [],
    bootGo.cid U cfg.InitialClusterToken', cil, γA, d, bootGo.withMemBkts D
  isplitr
  · ipureintro; rfl
  rw [hmem]
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hwal Hss Hc Hlok Hreg Hrauth Hmlock Hlog0 Hend Hsnone
    Hfresh Hpeers Hctx Hcl Hrc Hrcd Hcid Hclg Hvcn Hrms Hmembers HclBe Hmem HisCI' HbtEnd
    Hcons Hbh Hthr Happ Hown Hrt HmetaB HmsOut HhkAt Hnew Hck Hlate Hpath Hbfile Hsmeta HrDirs
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr
  · iexact Hprt
  isplitr
  · ipureintro
    exact ⟨hcfg, hhb, hlg, hcid, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr
  · ipureintro; exact Hγsz
  isplitr
  · ipureintro; exact hid
  isplitr
  · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact Hclnn
  isplitr
  · ipureintro; exact Hci
  isplitr
  · ipureintro; exact HγB
  isplitr
  · ipureintro; exact Hbe
  isplitr
  · ipureintro; exact ⟨hm0, hrk0⟩
  isplitr
  · ipureintro; exact hkv
  isplitr
  · ipureintro; exact hdr
  ipureintro; exact hme

/-- Member at the born store's `ciSavedFresh` + `bootSeal gBoot 0` + `freshRtMeta` selected facade (`FDBSelFreshRt lw`). -/
def memberSelFreshRt (lw : GName) : ImgR etcdDistGF :=
  { member c d bl i a with
    FD := fun L => FDBSelFreshRt lw (memberDataNU c d bl i) (image c d bl) sameImage ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L
      (seamLbStar c d i L) }

theorem fresh_bbSelFreshRt (lw : GName) (L : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) :
    ∀ cfg, (memberSelFreshRt c d bl i a lw).cfgOk cfg →
      dataU.bootstrapBackend.spec (hG := ⟨G, atCtx L⟩) ((memberSelFreshRt c d bl i a lw).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  intro cfg hc γd ss Q Lk γr k0 Ir
  simp only [memberSelFreshRt, FDBSelFreshRt, FDB, backendUSelFreshRt, openLinkSelAt]
  iintro %Φ ⟨Hpkg, Hzap, Hcfg, Hfg, Hev, #Htp, Hlc, HUS, Hsn, ⟨-, #HcS⟩, ⟨#Hol, %hLk⟩, HLB, _, HAU⟩ HΦ
  obtain ⟨γl, rfl⟩ := hLk
  iapply (wp_dataU_bootstrapBackend_holdsB_SelGFreshRt (memberDataNU c d bl i) (image c d bl) sameImage
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L cfg hc.1.symm rfl (fun _ _ _ h1 h2 => Eq.trans h1 h2)
    (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide) (by trivial) hT hR (fresh_exist_half L)
    (seamLbStar c d i L) γd ss Q lw γl γr k0 (fun _ => iprop(True)))
    $$ [Hpkg Hzap Hcfg Hfg Hev Hlc HUS Hsn HLB HAU]
  · iframe Hpkg Hzap Hcfg Hfg Hev Htp Hlc HUS Hsn HcS Hol HLB HAU
    iintro %_; itrivial
  inext
  iintro %bkl %err Hpost
  iapply HΦ
  icases Hpost with (⟨%He, HQ, HO, Hsn, HB⟩ | %He)
  · ileft
    iframe HQ HO Hsn
    isplitr
    · ipureintro; exact He
    iexists γl
    iframe HB
    ipureintro; rfl
  · iright; ipureintro; exact He

theorem fresh_finSelFreshRt (lw : GName) (L : GooseLocalGS etcdDistGF) :
    ∀ cfg, (memberSelFreshRt c d bl i a lw).cfgOk cfg →
      dataU.Finalize.spec (hG := ⟨G, atCtx L⟩) ((memberSelFreshRt c d bl i a lw).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg hc U c' s bc sto bw γd bkl Lk γr k0 Ir hsto hhw hmem hinit hid
  simp only [memberSelFreshRt, FDBSelFreshRt, FDB, backendUSelFreshRt]
  iintro %Φ ⟨Hpkg, Hzap, Hc, Hs, Hw, Hcl, HO, ⟨%γl, %hLk, HB⟩, Hpre⟩ HΦ
  subst hLk
  iapply (wp_dataBorn_finalize_wp_selGFreshRt (memberDataNU c d bl i) (image c d bl) sameImage
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L cfg (seamLbStar c d i L) U c' s bc sto bw γd bkl lw γl γr k0
    (fun _ => iprop(True)) hsto hhw hmem hinit hid) $$ [Hpkg Hzap Hc Hs Hw Hcl HO HB Hpre]
  · iframe Hpkg Hzap Hc Hs Hw Hcl HO HB Hpre
  inext
  iintro %err ⟨Hc, Hs, Hw, HO, HS, Hr⟩
  iapply HΦ
  iframe Hc Hs Hw HO HS
  icases Hr with (⟨%He, HB⟩ | ⟨%He, HB, %be, Hdone, Hfin⟩)
  · ileft
    iframe HB
    ipureintro; exact He
  · iright
    iframe HB
    isplitr; · ipureintro; exact He
    iexists be; iframe Hdone; iExactEq Hfin; rfl

theorem fresh_closeSelFreshRt (lw : GName) (L : GooseLocalGS etcdDistGF) :
    dataU.backendClose.spec (hG := ⟨G, atCtx L⟩) ((memberSelFreshRt c d bl i a lw).FD L) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γd bk Lk γr k0 Ir cfg fin
  cases fin
  · simp only [memberSelFreshRt, FDBSelFreshRt, FDB, backendUSelFreshRt]
    iintro %Φ ⟨Hpkg, HO, ⟨%γl, %hLk, HB⟩⟩ HΦ
    subst hLk
    iapply (wp_dataBorn_backendClose_wp_selGFreshRt (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (seamLbStar c d i L) γd bk lw γl γr k0
      (fun _ => iprop(True)) cfg) $$ [Hpkg HO HB]
    · iframe Hpkg HO HB
    iexact HΦ
  · simp only [memberSelFreshRt, FDBSelFreshRt, FDB, backendUSelFreshRt]
    exact dataBorn.backendClose_wp_selFreshRt (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (bootstrappedBackend.wp_Close (hG := ⟨G, atCtx L⟩))
      (seamLbStar c d i L) γd bk lw Lk γr k0 (fun _ => iprop(True)) cfg true

theorem fresh_bhSelFreshRt (lw : GName) (W : WalUI etcdDistGF) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : walU.backendHard.spec (hG := ⟨G, atCtx L⟩) W ((member c d bl i a).FD L) cfg) :
    walU.backendHard.spec (hG := ⟨G, atCtx L⟩) W ((memberSelFreshRt c d bl i a lw).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro _ _ γw γd ss Q Lk γr k0 Ir
  simp only [member, ImgR.ofParts, parts, memberSelFreshRt, FDBSelFreshRt, FDB, openLinkSelAt] at h ⊢
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, ⟨H11, -⟩, H12, ⟨H13, -⟩, H14, H15⟩ HΦ
  iapply (h γw γd ss Q Lk γr k0 Ir) $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15]
  · iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  iexact HΦ

theorem fresh_certSelFreshRt (lw : GName) (L : GooseLocalGS etcdDistGF)
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCertSel : ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
      ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelGFreshRt (memberDataNU c d bl i) L γd) :
    bootCert.law ((memberSelFreshRt c d bl i a lw).FD L) := by
  intro γd
  simp only [member, ImgR.ofParts, parts, memberSelFreshRt, FDBSelFreshRt, FDB] at hCert hCertSel ⊢
  iintro H
  icases hCert γd $$ H with ⟨H, #Hc⟩
  icases hCertSel γd $$ H with ⟨H, #Hs⟩
  iframe H Hc Hs

theorem fresh_walkSelFreshRt [π : NetProtoGS] (lw : GName) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCertSel : ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
      ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelGFreshRt (memberDataNU c d bl i) L γd)
    (hCreate : ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg) :
    bootstrap.specFresh (memberSelFreshRt c d bl i a lw) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let ℓ := memberWalLoc (memberNameD d i)
  let u := memberDataNU c d bl i
  let im := image c d bl
  let cl := (memberClD c d bl).γ.cl
  let p : BackendPU etcdDistGF := ⟨cl, 2^48 - 1⟩
  have hne : Fs.FsNoErrOn (backendPathsOf u.dd) :=
    let ⟨Sio, hi, hp, h1, h2⟩ := etcdFsNoErr.ok
    ⟨Sio, hi, h1, h2, fun p _ => hp p⟩
  apply bootstrap.specFresh_holds
  refine {
    callees := fresh_callees L (by
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      exact config.ServerConfig.wp_advertiseMatchesCluster)
    ex := fun cfg hc => WalU.walU_exist_spec ?_ ℓ L hL cfg hc.2
    un := fun cfg hc => WalU.walU_unsaved_spec ?_ ℓ L hL cfg hc.2
    dis := fun cfg hc => WalU.walU_discard_spec ?_ ℓ L hL cfg hc.2
    cr := hCreate
    bh := fun cfg hc => fresh_bhSelFreshRt c d bl i a lw ((member c d bl i a).FW L) L cfg
      (walU_backendHard_FDB (memberWalLoc (memberNameD d i)) u im sameImage p L hL cfg
        hc.1.symm hc.2 rfl (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide)
        srvWalVSE_linked (WalU.walHardU_vse_torn_law_holds srvWalVSE_linked _) (fresh_exist_half L)
        (fun WPre WPost hVSE => fresh_backend_vse L hL cfg WPre WPost hVSE)
        (fun WPre WPost hVSE => fresh_backend_hard L hL cfg WPre WPost hVSE) (seamLbStar c d i L))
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
    bb := fresh_bbSelFreshRt c d bl i a lw L ht hb
    sn := fresh_snapshot_fdb c d bl i a L
    td := fun cfg hc => dataU.touchData_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    tm := fun cfg hc => dataU.touchMember_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    fin := fresh_finSelFreshRt c d bl i a lw L
    close := fresh_closeSelFreshRt c d bl i a lw L
    snapIs := fun cfg hc => dataU.snapIs_holdsB u im sameImage p L cfg hc.1.symm (seamLbStar c d i L)
    em := skelK_IF_removed cl
    di := skelK_IF_discard cl
    op := skelK_IF_open cl
    pi := skelK_IF_preImage cl
    wn := WalU.walU_isNone ℓ L hL _ wal_dataB_mask
    cert := fresh_certSelFreshRt c d bl i a lw L hCert hCertSel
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

/-- I-B, I-F, I-L. **Concrete fresh boot producer `bootFreshK.law` at `ciSavedFresh` + `bootSeal gBoot 0` +
`freshRtMeta` + `MSo := ∀ tag, srvMetaSnap cl γA (rtMeta cl tag)`**, matching `NewServer.wp_specFreshKFreshRt`'s
exact `hBoot` premise with the same `lw`, `gBoot`, and initial backend. -/
theorem bootFreshK_selFreshRt [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCertSel : ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
      ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelGFreshRt (memberDataNU c d bl i) L γd)
    (hCreate : ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    bootFreshK.law (member c d bl i a) L true (some (1 : Qp).half.half)
      (fun γA L0 γd bkl Lk Ir cfg γB i0 => backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L0 γd bkl
        Lk Ir cfg γA γB i0 (seamLbStar c d i L0))
      (TMs := fun cl lw π γB P _ _ => freshRtMeta cl none lw π γB P iprop(True) (fun _ => iprop(True)))
      (CIP := fun cl g lw γA _ _ => ciSavedFresh g lw cl γA)
      (MSo := some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (rtMeta cl tag))))
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)) := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : GooseLocalGS etcdDistGF := atCtx L
  have hWl := fresh_walRows c d bl i a L hL
  intro _ _ cfg U γ id ctxs N dir Lk γr k0 Ir img γsd γw γd γc γt γa γp γs d0 hcfg hdn hRcl hF hid hctx hdir hmem lw γl hLk
  have hW : bootstrap.specFresh (memberSelFreshRt c d bl i a lw) L :=
    fresh_walkSelFreshRt c d bl i a lw L hL ht hb hCert hCertSel hCreate
  subst hid hctx hdir
  obtain ⟨hcl0, hN, himg, hsd⟩ := hdn
  subst hN himg hsd
  obtain ⟨cl, vs, rule, boot, reg, snapLoc, log, fresh, props, fired, rdFresh, pend, authOn, mt⟩ := γ
  simp only at hcl0
  subst hcl0
  letI : MemStorReg etcdDistGF := ⟨reg⟩
  have hFD : (member c d bl i a).FD L = FDB (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (seamLbStar c d i L) := rfl
  simp only [bootstrap.specFresh, memberSelFreshRt, FDBSelFreshRt, FDB, openLinkSelAt, RHf, backendUSelFreshRt] at hW
  simp only [hFD, FDB, RHf]
  iintro %Φ ⟨#Hpkg, Htok, #Hnet, Hws, Hds, #Hmi, Hbp, %Hpure, #Hzlg, Hfg, %Hvoff, #Hro, Hrauth, #Htp, #Hol, HLB, HIr⟩ HΦ
  ihave %hf : ⌜{ γr.raft.raft with reg := (memberDataNU c d bl i).γ.reg } = (memberDataNU c d bl i).γ ∧
      γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0⌝ $$ []
  · iunfold openLinkB at Hol
    icases Hol with ⟨%h, -⟩
    ipureintro; exact h
  obtain ⟨hraft, hpre, hai0, -⟩ := hf
  iapply wp_fupd
  iapply (hW cfg U _ (2 ^ 48 - 1) Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hRcl hF) $$ [Htok Hws Hds Hbp Hfg Hrauth HLB HIr]
  · iframe Hpkg Htok Hnet Hws Hds Hmi Hbp Hzlg Hfg Hro Hrauth Htp Hol HLB HIr
    ipureintro; exact ⟨Hpure, Hvoff, ⟨γl, hLk⟩⟩
  inext
  iintro %b %err ⟨Htok, Hpost⟩
  icases Hpost with (%Herr | ⟨%Herr, %bs, %sto, %bw, %bc, %bv, %bkl, %h, %ss, %be, Hb, Hsto, Hbw, Hbc, Hbv,
    %Hrec, #Hprt, Hrr, Hcr, HclBe, Hfin, Hds, Hbk, Hsn, #Hss, Hwh, HwA, #H0⟩)
  · imodintro
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact Herr
  obtain ⟨Hbkl, Hwrec, Hssq, hok⟩ := Hrec
  let γlt := { γr.kv.lt with mt := (memberDataNU c d bl i).γ.mt }
  let γk : KVNames := { γr.kv with c0 := W64 0, ch0 := (apply.alarmChain true false false), log0 := ([[], []] : mvcc.Log), lt := γlt }
  have hpin : kvPin (memberDataNU c d bl i).γ γk := ⟨rfl, rfl, rfl, rfl⟩
  ihave Hres := dataBorn.serverRows_alarm_selFreshRt (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L γd bkl be lw Lk γr k0 (fun _ => iprop(True)) cfg rfl hraft hpre hai0
      (mvcc.api.mvccApi_mvccImage_fresh_law_holds (hG := ⟨G, Robust.atCtxD L⟩))
      γk hpin (seamLbStar c d i L) $$ [Hds Hbk Hfin]
  · iframe Hds Hbk; iExactEq Hfin; rfl
  icases Hres with
    ⟨%gBoot, %bk, %γA, %cil, %dk, %D, %i0, %γf, %Hk, #Hseal, %Hdd, #Hbkpt, Hrows, Hnew, #HkR, HaK, Hck, HrDirs, #Hbd, #Hsi, Hds⟩
  obtain ⟨Hbe, HbD⟩ := Hdd
  subst Hbe
  iunfold bootRaftRows at Hrr
  icases Hrr with ⟨Hrb, %Hvs, %hlog⟩
  iunfold bootClusterRows at Hcr
  iNamed Hcr
  obtain ⟨Hnid, Hrm⟩ := Hbc
  ihave #Hpin : iprop(∃ γf' : GName, bornPinD γd γf' ∗
      □ snapDirInvH (config.snapDirOf cfg.DataDir') (memberDataNU c d bl i).γsd (image c d bl L)
        (rmTB γf' (seamLbStar c d i L γf'))) $$ []
  · iexists γf
    have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hcfg.1.symm
    rw [← hdd]
    isplitr
    · iexact Hbd
    imodintro; iexact Hsi
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; exact Herr
  iintro Hnc
  imod (hWl cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') γw h hcfg) $$ Hnc Hwh HwA with
    ⟨Hnc, %hw, HwL, Harea, Hlend, Hho, HwA⟩
  imodintro
  iframe Hnc
  iexists i0, hw, bootGo.cid U cfg.InitialClusterToken', dk.γB
  iframe Hlend Hds HwA H0 Hpin
  isplitr [Hho]
  rotate_left
  · iexists h; iframe Hho
  obtain ⟨-, -, Hw', -⟩ := Hwrec
  rw [← Hbkl, ← Hssq] at *
  simp only [Option.getD_some]
  iexists gBoot
  iframe Hseal
  iapply (bootOkKP_of_partsFTM L cfg U _ (2 ^ 48 - 1) b bs sto bk bw bc bv γA cil dk D i0 hw Hvs hlog hmem hok Hnid Hrm HbD Lk Ir
    (rd := true) (q := (1 : Qp).half.half)
    (fun γA => srvPr γr k0 γA.ph.ls)
    (fun γA dd Hk => iprop(srvHkRow γA dd.P γr k0 Hk ∗ ∃ bkl : Loc,
      srvAlarmK γA dd (batchLockInv γA (freshRtMeta (memberClD c d bl).γ.cl none lw γA.ph dd.γB dd.P iprop(True) (fun _ => iprop(True))))
        γr k0 (backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L γd bkl Lk Ir cfg γA dd.γB i0
          (seamLbStar c d i L))))
    (ciSavedFreshAt gBoot lw (memberClD c d bl).γ.cl)
    (fun γA _ _ => ciSavedFresh gBoot lw (memberClD c d bl).γ.cl γA) rfl
    (fun π γB P _ _ => freshRtMeta (memberClD c d bl).γ.cl none lw π γB P iprop(True) (fun _ => iprop(True)))
    (fun γA => iprop(∀ tag : Option Nat, srvMetaSnap (memberClD c d bl).γ.cl γA (rtMeta (memberClD c d bl).γ.cl tag)))
    (by
      iintro #H !> %tag
      iapply H $$ %(rtMeta (memberClD c d bl).γ.cl tag)))
  rw [Hw']
  iframe Hb Hsto Hbkpt Hbw Hbc Hbv Hprt HwL Harea Hss Hrb Hck HrDirs
  isplitr [Hrows Hnew HaK]
  · iunfold bootClusterDone
    iframe Hcl Hrc Hrcd Hcid Hclg Hvcn Hmembers HclBe Hmem
    ipureintro; exact Hclnn
  isplitl [Hrows]
  · iExactEq Hrows; rfl
  iexists Hk
  iframe Hnew HkR
  iexists sto.backend'
  iExactEq HaK; rfl

/-- I-B, I-F, I-L. **End-to-end handoff into `NewServer.wp_specFreshKFreshRt`**: plugs `bootFreshK_selFreshRt`
directly into `NewServer.wp_specFreshKFreshRt` with the exact same `lw`, `gBoot`, `bootSeal gBoot 0`,
`ciSavedFresh`, `freshRtMeta`, `MSo`, and initial backend. -/
theorem newServer_fresh_selFreshRt [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hCertSel : ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
      ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelGFreshRt (memberDataNU c d bl i) L γd)
    (hCreate : ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg)
    (SdL : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF)
    (Rc : GooseLocalGS etcdDistGF → GName → GName → IProp etcdDistGF)
    (Rn : GooseLocalGS etcdDistGF → GName → GName → WalNamesK etcdDistGF → WalH etcdDistGF → IProp etcdDistGF)
    (hLend : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      codeR_lend.law (member c d bl i a) SdL Rc Rn L) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    NewServer.specFreshK (member c d bl i a) SdL Rc Rn L (some (1 : Qp).half.half)
      (fun γA L0 γd bkl Lk Ir cfg γB i0 => backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L0 γd bkl
        Lk Ir cfg γA γB i0 (seamLbStar c d i L0))
      (TMs := fun cl lw π γB P _ _ => freshRtMeta cl none lw π γB P iprop(True) (fun _ => iprop(True)))
      (HkS := savedHookQ (1 : Qp).half.half)
      (CIP := fun cl g lw γA _ _ => ciSavedFresh g lw cl γA)
      (MSo := some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (rtMeta cl tag))))
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)) :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  NewServer.wp_specFreshKFreshRt L (member c d bl i a) (1 : Qp).half.half
    (IrB := fun _ => iprop(True)) (QB := fun _ _ => iprop(True))
    (qo := some (1 : Qp).half.half)
    (Ho := fun γA L0 γd bkl Lk Ir cfg γB i0 => backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L0 γd bkl
      Lk Ir cfg γA γB i0 (seamLbStar c d i L0))
    (MSo := some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (rtMeta cl tag))))
    (bootFreshK_selFreshRt c d bl i a L hL ht hb hCert hCertSel hCreate)
    SdL Rc Rn hLend

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
