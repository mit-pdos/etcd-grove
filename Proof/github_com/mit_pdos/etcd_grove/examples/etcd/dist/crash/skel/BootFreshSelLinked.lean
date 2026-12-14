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
  intro _ _ cfg U γ id ctxs N dir Lk γr k0 Ir img γsd γw γd γc γt γa γp γs d0 hcfg hdn hRcl hF hid hctx hdir hmem hLk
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
    ipureintro; first | exact ⟨Hpure, Hvoff, hLk⟩ | exact ⟨Hpure, hLk, Hvoff⟩ | exact ⟨hLk, Hpure, Hvoff⟩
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

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
