/- Carry the released restart writer through WAL recovery, cluster initialization
   and the read of the stored Raft configuration. The MVCC opener retains its
   shares throughout these operations. -/
module
public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBootPoolLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.BootRestartWalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvPrI
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
section restartPreH
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.server.v3.etcdserver.cindex
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

abbrev bootWalPreH (TM : TMFam GF) (Pkh : backend.BNames → IProp GF) (N : Nat)
    (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF) : IProp GF :=
  bootRestPreH d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (TM γA.ph γB d.P iprop(True) (fun _ => iprop(True))))
    Pkh (bootLeft N) d.be D tg (fun _ => Pr) (fun _ => Hk)

theorem borrowBR_realAtQSPreH (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (cl : Cluster) (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γd : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (q : Qp) (cil : Loc)
    (d : mvcc.KBReal) (Dn : backend.Data) (tg : Option Fs.Ino) (Hp : IProp GF) (Lk : TLink GF) {rd : Bool}
    (Pkh : backend.BNames → IProp GF)
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = Skel.metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendRowsRXQS (GF := GF) cfg bk gBoot TM γA q cil d cl Hp Lk rd ∗
        bootWalPreH TM Pkh N γA d Dn tg Pr Hk ⊢
      ∃ k : w64,
        realBRAtQ γA q d (mvcc.api.mvccW d.gx)
          (batchLockInv γA (TM γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) k Lk γd bk.be' Dn Pr ∗
        (realBRAtQ γA q d (mvcc.api.mvccW d.gx)
            (batchLockInv γA (TM γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) k Lk γd bk.be' Dn Pr -∗
          bootBackendRowsRXQS cfg bk gBoot TM γA q cil d cl Hp Lk rd ∗
          bootWalPreH TM Pkh N γA d Dn tg Pr Hk) := by
  iintro ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRXQS at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  iunfold bootWalPreH at Hnew
  iunfold bootRestPreH at Hnew
  icases Hnew with ⟨#HB, #HSC, HK, HH, HRB, HRd, HDl, HSr, HC, HOk⟩
  have ht : (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n) = (fun _ => True) :=
    funext fun _ => propext ⟨fun _ => trivial, fun _ => Classical.em _⟩
  have hSplit := backend.rbClaimToks_split (GF := GF) d.γB d.P membership.memberBkts
    (fun n => ¬ membership.memberBkts n) (fun _ h1 h2 => h2 h1)
  rw [ht] at hSplit
  icases hSplit.1 $$ HC with ⟨Hcm, HClo⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hrd1⟩
  icases (backend.bOpen_one_shares d.γB).1 $$ HO with ⟨HOh, HOs⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HOs with ⟨HOs, HO1⟩
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).1 $$ HRB
    with ⟨HRBm, HRBo⟩
  have Hbe1 := Hbe.1
  have HbeM := Hbe.2.2.2.2.2.2.2.2.2.2.2.1
  have HbeR := Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1
  ihave #HBp := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be Pr $$ HB
  iexists k
  isplitl [Hrd1 HO1 HRBm Hcm Hat Hrt]
  · iunfold realBRAtQ
    iframe Hcons HBp HRBm Hcm Hat Hrt
    isplitr
    · ipureintro; exact ⟨Hbe1, hbd, hm0, hk, hdec, HbeM, HbeR⟩
    · iunfold metaSlot; iframe Hrd1 HO1
  · iintro HBR
    iunfold realBRAtQ at HBR
    icases HBR with ⟨-, -, -, Hslot, HRBm, Hcm, Hat, Hrt⟩
    iunfold metaSlot at Hslot
    icases Hslot with ⟨Hrd1, HO1⟩
    ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hrd1]
    · iframe HRd Hrd1
    ihave HOs := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HOs HO1]
    · iframe HOs HO1
    ihave HO := (backend.bOpen_one_shares d.γB).2 $$ [HOh HOs]
    · iframe HOh HOs
    ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).2 $$ [HRBm HRBo]
    · iframe HRBm HRBo
    isplitl [Hat Happ Hown Hrt HmetaB Hlate Hpath]
    · iunfold bootBackendRowsRXQS
      iframe Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hseal Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
      isplitr; · ipureintro; exact Hci
      isplitl [Hat]
      · iexists k; iframe Hat Hsup; ipureintro; exact hk
      ipureintro; exact ⟨HγB, Hbe⟩
    · ihave HC := hSplit.2 $$ [Hcm HClo]
      · iframe Hcm HClo
      iunfold bootWalPreH
      iunfold bootRestPreH
      iframe HB HSC HH HRB HRd HDl HSr HC HOk
      iunfold bootLeft
      iframe Hwb HO

theorem etcdserver.bootstrapWALFromSnapshot.wp_proofWalFromSnapRQSPreH [go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (R : ImgR GF) (W : RestartWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γ : SrvRaft)
    (hOpen : walR.open.spec R W cfg) (hToC : walR.toC.law R W WOc γ.cl cfg id)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (hRows : walR.rows.law W WOc CU cfg id γ.cl)
    (hBCS : bcsSlotCallees (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (hf : cfg.ForceNewCluster' = false) (hns : cfg.UnsafeNoFsync' = false)
    (N : Nat) (bkl : Loc) (bk : bootstrappedBackend) (so : Option SnapC) (γw γd γf : GName) (r : Option Nat)
    (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data) (i0 : Fs.Ino) (Hp : IProp GF) (Lk : TLink GF)
    (Pkh : backend.BNames → IProp GF) {rd : Bool}
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (hshape : recoveredSnapShape so) (hso : uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bkl ↦ bk ∗ snapOptCC bk.snapshot' (DFrac.own 1) so ∗
        □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
        R.CodeW hG.goose_localGS γw γf ∗ □ W.sdAt γw γd γf ∗
        bootBackendRowsRXQS cfg bk gBoot TM γA q cil d γ.cl Hp Lk rd ∗
        bootWalPreH TM Pkh N γA d Dn (some i0) Pr Hk ∗
        bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗ □ RestartTmp.dbCert γ r Dn ∗
        (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw : Loc), RET (PairV #bw #(GoInterface.nil));
        ∃ (v : bootstrappedWAL) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (cid : w64),
          bw ↦ v ∗ ⌜v.lg' = cfg.Logger' ∧ v.haveWAL' = true⌝ ∗ bkl ↦ bk ∗
          bootBackendRowsRAtXQS cfg bk gBoot TM γA q cil d γ.cl σ.hs.Term' Hp Lk rd ∗
          bootWalPreH TM Pkh N γA d Dn (some i0) Pr Hk ∗
          wal.restartOkL cfg id cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗ walRecRows id cid σ v ∗
          ⌜walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat (metaIdx Dn) ∧
            uint.nat (metaIdx Dn) ≤ σ.commit ∧ (uint.nat (metaIdx Dn) = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
            γ.cl.bootLen ≤ σ.commit⌝ ∗
          W.WOh γw v.w' h σ Hs (metaIdx Dn) ∗ srvRtCert γ.cl (metaIdx Dn) σ.hs.Term' }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hcert, Hcw, #Hsdw, Hrows, Hnew, #HMR, #Hdb, #Hprov, #Hsrl, HSD⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hclu : isCluster γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨#H, -⟩
    iexact H
  wp_auto_lc 2
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  ihave Hnr : iprop(∃ nr : Bool, (if nr then ImgR.NRB R hG.goose_localGS γf else True) ∗
      □ (⌜nr = false⌝ → □ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j)) $$ []
  · rcases r with _ | j
    · iexists false
      isplitr
      · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iintro !> - !> %j %hj
        cases hj
    · icases Hprov $$ %j %rfl with (#Hw | #Hn)
      · iexists false
        isplitr
        · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
        · iintro !> - !> %j' %hj'
          cases hj'
          iexact Hw
      · iexists true
        isplitl
        · simp only [↓reduceIte]; iexact Hn
        · iintro !> %h
          cases h
  icases Hnr with ⟨%nr, Hnrw, #Hnri⟩
  wp_apply (hOpen γw γf bk.snapshot' (DFrac.own 1) so nr hns) $$ [Hsnap Hcw Hcert Hnrw]
    as %w %hp %esl %sp' %mp ⟨%Hsp, %Hnrf, Hsnap, %md, HWO, HrdR⟩
  · iframe Hlg Hsnap Hcw Hcert Hnrw
  subst Hsp
  ihave #Hprov' := Hnri $$ %Hnrf
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  have hhist : (↑walHistKN : CoPset) ⊆ ⊤ ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hd p ⟨hp, hn⟩⟩
  imod (hToC ⊤ γw γd γf w hp esl bk.snapshot' mp so r md CoPset.subseteq_top CoPset.subseteq_top hhist hshape)
      $$ [HWO HrdR Hsnap Hnc Hlc1] with ⟨Hnc, %wa, %S, %cid0, HWc, #Hmp, %hmd, %hboot, %hG3, #HcI, #HrO, %Hbase⟩
  · iframe Hsdw HWO HrdR Hsnap Hnc Hlc1 Hclu Hprov'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`: borrow `realBRAtQ` from `Hrows ∗ Hnew`, get it back intact
  icases borrowBR_realAtQSPreH cfg γ.cl gBoot TM N γd bk γA q cil d Dn (some i0) Hp Lk Pkh hbd hm0 hdec Pr Hk $$ [Hrows Hnew]
    with ⟨%k0, HBR, HretBR⟩
  · iframe Hrows Hnew
  wp_apply (hCU (fun γd be D => realBRAtQ γA q d (mvcc.api.mvccW d.gx)
        (batchLockInv γA (TM γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) k0 Lk γd be D Pr) (realMRAtQ γA d)
      (mrReadTx_realAtQ γA q d _ _ k0 Lk Pr) (bcsBuild_realAtQ hBCS γA q d _ _ k0 Lk Pr)
      «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) γw γd γf wa S bk.be'
      Dn r id cid0) $$ [«$r0» HWc HcI HrO Hsrl HBR HSD]
    as %err ⟨%Herr, HBR, %v', %w', Hbw, HWc, #Hmp', %hmd', %Hcu, -⟩
  · iframe «$r0» HWc HcI HrO Hsrl HBR Hlg Hdb HSD Hsdw
    isplitr
    · iexact Hmp
    isplitr
    · ipureintro; exact hmd
    isplitr
    · ipureintro; exact Nat.le_trans Hbase hso
    isplitl
    · iunfold realMRAtQ; iexact HMR
    isplitr
    · ipureintro; exact hns
    isplitr
    · ipureintro; exact hG3
    ipureintro; exact hboot
  subst Herr
  obtain ⟨Hcu, Hvlg, Hvhw⟩ := Hcu
  simp only at Hvlg Hvhw
  icases HretBR $$ HBR with ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRXQS at Hrows
  iNamed Hrows
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod (hRows ⊤ γw v' w' S (metaIdx Dn) cid0 CoPset.subseteq_top CoPset.subseteq_top Hcu)
    $$ [HWc Hnc Hlc2] with ⟨Hnc, %h, %σ, %Hs, %cid, HrOk, Harea, HRR, %Hσ, HWOh, #HrtC⟩
  · iframe HWc Hmp' Hnc Hlc2 Hclu
    ipureintro; exact hmd'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  rw [hf]
  (try wp_auto)
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  iunfold walRecRows at HRR
  icases HRR with ⟨Hsn, #Hmeta, #Hst, #Hez⟩
  (try wp_auto)
  wp_apply (hIDStrP cid0) as %s1 -
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP id) as %s2 -
  wp_apply hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (walkR.getCommit_hsOpt hGCh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  wp_apply hU64 as %f3 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  -- Actual restart boot `be.ci.SetRaftTerm(bwal.st.GetTerm())`, consuming `HrtC` and `Hseal` via `wp_boot_setRaftTerm`
  wp_apply (walkR.getTerm_hsOpt hGTh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [Hci]
  try wp_auto
  wp_apply (wp_boot_setRaftTerm gBoot hSRT γ.cl γA cil (metaIdx Dn) σ.hs.Term') $$ [Hrt] as Hrt
  · iframe HisCI Hrt HrtC
    rw [← hm0]; iexact Hseal
  try wp_auto
  ihave Hbw : («$r0_ptr» ↦ v' : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbp : (bkl ↦ bk : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
  · iapply typedPointsto_combine _ _ _ Hbpnn
    simp only [TypedPointsto.typedPointstoDef, Hci]
    iframe
  iapply HΦ
  iexists v', h, σ, Hs, cid
  iframe Hbw Hbp Hnew HrOk Harea HWOh HrtC
  isplitr
  · ipureintro; exact ⟨Hvlg, Hvhw⟩
  isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRAtXQS
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hseal Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  isplitl [Hsn]
  · iunfold walRecRows
    iframe Hsn Hmeta Hst Hez
  ipureintro; exact Hσ

abbrev finalizePreHSpec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk Pkh : backend.BNames → IProp GF) (N : Nat)
    (D : backend.Data) (dq dqs dqb dqw : DFrac) (id cid : w64) (mem' : GMap w64 apply.MemberM)
    (Ur : w64 → Option (List GoString)) (tg : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF) (Hk : backend.BNames → backend.Data → IProp GF),
  bw.haveWAL' = true →
  (bk.beExist' = true ∧
    membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P D)) mem' ∧
    membership.memUrlsOk Ur mem' ∧ Ur id ≠ none ∧ GMap.size mem' ≤ 2 ^ 62 ∧ membership.allVoters mem') →
  bk.be' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be →
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗
      clusterBuiltR bc.cl' cfg id cid ∗
      bootRestPreH d.γB d.P W Pk Pkh (bootLeft N) d.be D tg Pr Hk ∗ backend.wbTok d.γB ∗
      backend.rbUpdS (Pr d.γB) (fun _ => True) (backend.rbData d.P D)
        (schema.withMemBkts (backend.rbData d.P D)) }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      bootRestPostPreH d.γB d.P W Pk Pkh (bootLeft N) d.be (bootGo.withMemBkts D) tg Pr Hk ∗
      backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDoneR bc.cl' d.be cid mem' Ur
        (schema.withMemBkts (backend.rbData d.P D))) }}

/-- `finalizePreHSpec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err). -/
abbrev finalizePreHSpecErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk Pkh : backend.BNames → IProp GF) (N : Nat)
    (D : backend.Data) (dq dqs dqb dqw : DFrac) (id cid : w64) (mem' : GMap w64 apply.MemberM)
    (Ur : w64 → Option (List GoString)) (tg : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF) (Hk : backend.BNames → backend.Data → IProp GF),
  bw.haveWAL' = true →
  (bk.beExist' = true ∧
    membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P D)) mem' ∧
    membership.memUrlsOk Ur mem' ∧ Ur id ≠ none ∧ GMap.size mem' ≤ 2 ^ 62 ∧ membership.allVoters mem') →
  bk.be' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be →
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗
      clusterBuiltR bc.cl' cfg id cid ∗
      bootRestPreH d.γB d.P W Pk Pkh (bootLeft N) d.be D tg Pr Hk ∗ backend.wbTok d.γB ∗
      backend.rbUpdS (Pr d.γB) (fun _ => True) (backend.rbData d.P D)
        (schema.withMemBkts (backend.rbData d.P D)) }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      bootRestPostPreH d.γB d.P W Pk Pkh (bootLeft N) d.be (bootGo.withMemBkts D) tg Pr Hk ∗
      backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDoneR bc.cl' d.be cid mem' Ur
        (schema.withMemBkts (backend.rbData d.P D))) }}

/-- `etcdserver.bootstrappedCluster.Finalize.wp_proofPreH` for any predicate of the error (p2-su-err). -/
theorem etcdserver.bootstrappedCluster.Finalize.wp_proofPreHErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hSB : membership.RaftCluster.SetBackend.specFresh (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.specErr Er (GF := GF) (hG := hG))
    (hIIR : membership.RaftCluster.IsIDRemoved.spec (GF := GF) (hG := hG))
    (hRec : membership.RaftCluster.Recover.specFolded (GF := GF) (hG := hG))
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hDFM : bootstrappedCluster.databaseFileMissing.spec (GF := GF) (hG := hG)) :
    finalizePreHSpecErr Er (GF := GF) (hG := hG) := by
  intro cfg c s bc sto bk bw d W Pk Pkh N D dq dqs dqb dqw id cid mem' Ur tg Pr Hk Hhw Hr Hbe Hm Hmr Hcl
  obtain ⟨Hbx, Himg, HUr, HUid, Hloc, Hvot⟩ := Hr
  have hRecO := hRec false
  simp only [Bool.false_eq_true, ↓reduceIte] at hRecO
  wp_start as ⟨#Hzlg, Hc, Hs, Hbk, Hbw, Hcb, Hnew, Hwbt, Hupd⟩
  ihave %Hlgnn := zapLoggerOk_ne_null $$ Hzlg
  iunfold clusterBuiltR at Hcb
  icases Hcb with ⟨%ms, %lgc, %rp, %dp, %Hclnn0, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
    Hrmm, Hdg, -, -, Hvc⟩
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hapkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ipersist Hlid
  ipersist Hcid
  ipersist Hclg
  ihave #Hcc : membership.clusterCid (GF := GF) bc.cl' cid $$ []
  · iunfold membership.clusterCid; iexact Hcid
  -- the records' fields (read below), and the configuration's
  icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, %Hcnn⟩
  iStructNamedPrefix Hc "C"
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hsnn⟩
  iStructNamedPrefix Hs "S"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbk with ⟨Hbk, %Hbknn⟩
  iStructNamedPrefix Hbk "K"
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  -- `if !s.wal.haveWAL { ... }`: skipped
  try rw [Hhw]
  try wp_auto
  -- `c.cl.SetBackend(schema.NewMembershipBackend(cfg.Logger, s.backend.be))`
  wp_apply (hNMB cfg.Logger' bk.be') $$ [$Hspkg] as %mbl ⟨#Hmblg, #Hmblb⟩
  ihave #Hmblb' : (structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"be"
      mbl ↦□ (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #d.be : GoInterface) : IProp GF) $$ []
  · rw [← Hbe]; iexact Hmblb
  iunfold bootRestPreH at Hnew
  icases Hnew with ⟨#HBS, #HSC, HK, HH, HRB, HRd, HDl, HSr, HTok, HOk⟩
  ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ _ $$ HBS
  iunfold bootLeft at HK
  icases HK with ⟨Htoks, Ho⟩
  ihave HRB := backend.rbOwnIn_part d.γB (fun _ => True) (backend.rbData d.P D) $$ HRB
  (try wp_auto)
  wp_apply (hSB bc.cl' GoInterface.nil mbl cfg.Logger' d (W d.γB) (Pk d.γB) 1 (fun _ => True)
      (backend.rbData d.P D) (Pr d.γB) (fun _ _ => trivial) Hm Hmr Hcl)
    $$ [$Hmpkg $Hspkg $Hcbe $Hmblb' $Hmblg $HB $Ho $Hwbt $HRB $Hupd] as ⟨HclBe, Ho, HRB⟩
  · ipureintro; exact Hlgnn
  (try wp_auto)
  -- `if s.wal.haveWAL { c.cl.Recover(api.UpdateCapability); ... }`
  try rw [Hhw]
  try wp_auto
  icases (backend.rbOwnIn_split_compl d.γB membership.clusterBkts _).1 $$ HRB with ⟨HRBc, HRBo⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hslot⟩
  -- (recover-b5 B5, 2026-12-04) the cluster's buckets' claim tokens, for `Recover`, rejoined after;
  -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the members buckets' made permanent (`rbNoClaim`),
  -- for `Recover`'s read and the restart's `buildConfStateFromV3store`, the `cluster` bucket's lent
  ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun _ => True)
    (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HTok
  icases (backend.rbClaimToks_split d.γB d.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ HTok with ⟨HTokM, HTok⟩
  imod backend.rbClaimToks_noClaim d.γB d.P membership.memberBkts _ $$ HTokM with #HnNC
  have hcl : ∀ n, n = go!"cluster" → ¬ membership.memberBkts n := by
    intro n h; subst h; unfold membership.memberBkts; decide
  ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun n => ¬ membership.memberBkts n)
    (fun n => n = go!"cluster" ∨ (¬ membership.memberBkts n ∧ n ≠ go!"cluster"))
    (fun n => ⟨fun h => (Classical.em (n = go!"cluster")).elim Or.inl (fun h' => Or.inr ⟨h, h'⟩),
      fun h => h.elim (hcl n) (fun h' => h'.1)⟩)).1 $$ HTok
  icases (backend.rbClaimToks_split d.γB d.P (· = go!"cluster")
    (fun n => ¬ membership.memberBkts n ∧ n ≠ go!"cluster") (fun _ h1 h2 => h2.2 h1)).1 $$ HTok
    with ⟨HTokC, HTokO⟩
  ihave Hcnn0 : (⌜bc.cl' ≠ null⌝ : IProp GF) $$ []
  · ipureintro; exact Hclnn0
  wp_apply (hRecO bc.cl' d (W d.γB) (Pk d.γB) (Pr d.γB) _ ∅ mem' 1 id cid lgc ms rp ∅ null dp Ur Himg Hloc Hcl Hm Hmr)
    $$ [$Hmpkg $Hapkg $Hcnn0 $Hmu $Hlid $Hcc $Hclg $Hlgok $Hmem0 $Hrm $Hrmm $Hver $Hdg $HclBe $HB $Hslot $Ho
      $HRBc $HTokC $HnNC]
    as ⟨HclBe, HRBc, HTokC, %Hclnn, Hmu, Hslot, Ho, %ms', %rp', %vp', Hmem, %Hms', Hrm, Hrmm, Hver, Hvx, %Hvk,
      Hdg⟩
  ihave HTok := (backend.rbClaimToks_split d.γB d.P (· = go!"cluster")
    (fun n => ¬ membership.memberBkts n ∧ n ≠ go!"cluster") (fun _ h1 h2 => h2.2 h1)).2 $$ [HTokC HTokO]
  · iframe HTokC HTokO
  ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun n => ¬ membership.memberBkts n)
    (fun n => n = go!"cluster" ∨ (¬ membership.memberBkts n ∧ n ≠ go!"cluster"))
    (fun n => ⟨fun h => (Classical.em (n = go!"cluster")).elim Or.inl (fun h' => Or.inr ⟨h, h'⟩),
      fun h => h.elim (hcl n) (fun h' => h'.1)⟩)).2 $$ HTok
  ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hslot]
  · iframe HRd Hslot
  ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.clusterBkts _).2 $$ [HRBc HRBo]
  · iframe HRBc HRBo
  -- the cluster's lock, from its loaded fields (it is not shared before)
  icases membership.memAt_halve bc.cl' ms' _ $$ Hmem with ⟨HmemL, HmemA⟩
  imod membership.rcVerSlot_recovered bc.cl' vp' $$ [Hver Hvx] with ⟨%γcv, %nv, Hslot, Hhalf, Hvf⟩
  · iframe Hver Hvx
  imod sync.init_Mutex (membership.rcLockInv (GF := GF) bc.cl' γcv Ur) ⊤
      (membership.rcMutexAddr bc.cl')
    $$ Hmu [HmemL Hrm Hrmm Hslot Hdg] with #Hmtx
  · inext
    iunfold membership.rcLockInv
    iexists ms', mem'
    isplitl [HmemL]
    · iexact HmemL
    isplitr
    · ipureintro; exact ⟨Hms', HUr⟩
    isplitr
    · ipureintro; exact Hvot
    isplitr
    · iunfold membership.rcLocalIn
      iexists id
      isplitr
      · iexact Hlid
      ipureintro; exact Or.inr ⟨HUid, by simp⟩
    iexists rp'
    iframe Hrm Hrmm Hslot
    iapply membership.rcDgSlot_null
    iexact Hdg
  ihave #HrcV : membership.isRaftClusterV (GF := GF) bc.cl' γcv Ur $$ []
  · iunfold membership.isRaftClusterV
    iexact Hmtx
  -- (AR-8) the apply thread's half of the version slot
  ihave Hva : membership.rcVerAppAt (GF := GF) bc.cl' γcv nv $$ [Hhalf]
  · iunfold membership.rcVerAppAt
    iframe Hhalf
    iexists _
    iexact HrcV
  ihave #Hrc : membership.isRaftCluster (GF := GF) bc.cl' $$ []
  · iunfold membership.isRaftCluster
    iunfold membership.isRaftClusterU
    iexists _, γcv
    iexact HrcV
  ihave #Hcvm := clusterVersionMono_of hV bc.cl' Hclnn $$ [$Hmpkg $Hrc]
  -- `if c.databaseFileMissing(s) { ... }`: false, the backend's file existed
  ihave Hc : (c ↦{dq} bc : IProp GF) $$ [Cremotes Ccl CnodeID]
  · iapply typedPointsto_combine _ _ _ Hcnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (s ↦{dqs} sto : IProp GF) $$ [Sbackend Swal]
  · iapply typedPointsto_combine _ _ _ Hsnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbk : (sto.backend' ↦{dqb} bk : IProp GF) $$ [KbeHooks Kbe Kci KbeExist Ksnapshot]
  · iapply typedPointsto_combine _ _ _ Hbknn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_apply (hDFM c s bc sto bk dq dqs dqb γcv nv) $$ [Hc Hs Hbk Hva] as %b ⟨Hc, Hs, Hbk, Hva, %Hb⟩
  · iframe Hc Hs Hbk Hva; iframe #
  -- (AR-8) the cluster's `be` field with the apply thread's half of the version slot
  -- (k0, ledger 2026-12-12, (a′)) at the lock's own URL map `Ur` (`clusterBeOnU`)
  ihave HclBe : clusterBeOnU (GF := GF) bc.cl' d.be Ur $$ [HclBe Hva]
  · iunfold clusterBeOnU
    iframe HclBe
    iunfold membership.rcVerAppAt at Hva
    icases Hva with ⟨-, Hhalf⟩
    iexists γcv, nv
    iframe Hhalf HrcV
  rw [Hb Hbx]
  (try wp_auto)
  -- `membership.ValidateMaxLearnerConfig(cfg.MaxLearners, c.cl.Members(), false)`
  icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, -⟩
  iStructNamedPrefix Hc "C"
  (try wp_auto)
  wp_apply (membership.RaftCluster.Members.spec_static hMembers bc.cl') $$ [$Hmpkg $Hrc]
    as %sl ⟨%mls, Hmls⟩
  (try wp_auto)
  wp_apply (hVMLC _ sl mls _) $$ [$Hmpkg $Hmls] as %err ⟨-, Hev⟩
  (try wp_auto)
  ihave Hc : (c ↦{dq} bc : IProp GF) $$ [Cremotes Ccl CnodeID]
  · iapply typedPointsto_combine _ _ _ Hcnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbw : (sto.wal' ↦{dqw} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef, Hhw]
    iframe
  iapply HΦ
  isplitl [Hc]
  · iexact Hc
  isplitl [Hs]
  · iexact Hs
  isplitl [Hbk]
  · iexact Hbk
  isplitl [Hbw]
  · iexact Hbw
  isplitl [Htoks Ho HH HRB HRd HDl HSr HTok HOk]
  · iunfold bootRestPostPreH
    isplitr
    · iexact HBS
    isplitr
    · iexact HSC
    isplitl [Htoks Ho]
    · iunfold bootLeft
      isplitl [Htoks]
      · iexact Htoks
      iexact Ho
    isplitl [HH]
    · iexact HH
    isplitl [HRB]
    · iapply (backend.rbOwnIn_congr d.γB (fun _ => True)
        (backend.rbData d.P (bootGo.withMemBkts D)) (schema.withMemBkts (backend.rbData d.P D))
        (fun n _ => bootGo.rbData_withMemBkts d D n)).2
      iexact HRB
    isplitl [HRd]
    · iexact HRd
    isplitl [HDl]
    · iexact HDl
    isplitl [HSr]
    · iexact HSr
    isplitl [HTok]
    · iexact HTok
    rw [bootGo.okCl_withMemBkts]; iexact HOk
  isplitr
  · iexact HnNC
  by_cases herr : err = GoInterface.nil
  · iright
    isplitr
    · ipureintro; exact herr
    iunfold bootClusterDoneR
    isplitr
    · iunfold rnClusterOk
      try imodintro
      iintro %id' %Φ'
      try imodintro
      iintro - HΦ'
      wp_apply (membership.RaftCluster.IsIDRemoved.spec_static hIIR bc.cl' id') $$ [$Hmpkg $Hrc]
      iapply HΦ'
      itrivial
    isplitr
    · iexact Hrc
    isplitr
    · iunfold membership.isRaftClusterU
      iexists γcv
      iexact HrcV
    isplitr
    · iexact Hcc
    isplitr
    · iexists lgc
      isplitr
      · iexact Hclg
      iexact Hlgok
    isplitl [Hvc]
    · iexists null; iexact Hvc
    isplitl [HclBe]
    · iexact HclBe
    isplitl [HmemA Hvf]
    · isplitl [HmemA]
      · iunfold membership.clusterMem; iexists ms'; iexact HmemA
      iunfold membership.clusterVerTie
      iexists vp'
      iframe Hvf
      ipureintro; exact Hvk
    ipureintro; exact Hclnn0
  · ileft
    iapply errOrNil_ne Er _ herr $$ Hev

theorem etcdserver.bootstrappedCluster.Finalize.wp_proofPreH
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hSB : membership.RaftCluster.SetBackend.specFresh (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.spec (GF := GF) (hG := hG))
    (hIIR : membership.RaftCluster.IsIDRemoved.spec (GF := GF) (hG := hG))
    (hRec : membership.RaftCluster.Recover.specFolded (GF := GF) (hG := hG))
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hDFM : bootstrappedCluster.databaseFileMissing.spec (GF := GF) (hG := hG)) :
    finalizePreHSpec (GF := GF) (hG := hG) :=
  etcdserver.bootstrappedCluster.Finalize.wp_proofPreHErr errNe hNMB hSB hMembers (membership.ValidateMaxLearnerConfig.specErr_errNe hVMLC) hIIR hRec hV hDFM

theorem finalizePreH_linked [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    finalizePreHSpec (GF := GF) (hG := hG) :=
  etcdserver.bootstrappedCluster.Finalize.wp_proofPreH schema.wp_NewMembershipBackend membership.RaftCluster.wp_SetBackendFresh
    membership.RaftCluster.wp_Members membership.wp_ValidateMaxLearnerConfig membership.RaftCluster.wp_IsIDRemoved
    membership.RaftCluster.wp_RecoverFolded membership.RaftCluster.wp_Version bootstrappedCluster.wp_databaseFileMissing

theorem confState_wpPreH [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hT : threadBound GF ≤ backend.rdPoolN) (lg : Loc) (d : mvcc.KBReal) (W Pk Pkh : backend.BNames → IProp GF)
    (N : Nat) (D : backend.Data) (tg : Option Fs.Ino) (hdec : membership.membersDecode (backend.rbData d.P D))
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜lg ≠ null⌝ ∗ threadTok ∗
        bootRestPostPreH d.γB d.P W Pk Pkh (bootLeft N) d.be D tg Pr Hk ∗ backend.rbNoClaim d.γB d.P membership.memberBkts }}
      (App (App (Val (@! buildConfStateFromV3store)) (Val #lg))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface)))
    {{ (cs : raftpb.ConfState), RET #cs; threadTok ∗ bootPoolPreH d.γB d.P W Pk Pkh (bootLeft N) d.be D tg (Pr d.γB) (Hk d.γB) ∗
        ∃ keys : List w64,
          ⌜(∀ k, k ∈ keys ↔ ((membership.membersOfBk (backend.rbData d.P D)).1 !! k).isSome) ∧ keys.Nodup ∧
            cs = { (zero_val raftpb.ConfState) with Voters' := cs.Voters', Learners' := cs.Learners' }⌝ ∗
          cs.Voters' ↦* (keys.filter (fun k => !(membership.learnerOfBk (backend.rbData d.P D) k))) ∗
          cs.Learners' ↦* (keys.filter (membership.learnerOfBk (backend.rbData d.P D))) }} := by
  iintro %Φ ⟨#Hpkg, %Hlg, Htok, Hn, #HnNC⟩ HΦ
  iunfold bootRestPostPreH at Hn
  icases Hn with ⟨#HBS, HSC, HK, HH, HRB, HRd, HDl, HSr, HCl, HOk⟩
  ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr d.γB) $$ HBS
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P D)).1 $$ HRB
    with ⟨HRm, HRo⟩
  iapply wp_fupd
  imod bootRdToks_split hT ⊤ d.γB d.P d.be $$ HRd with ⟨#HPool, HrT, HrA, HrS⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bOpen_one_pool d.γB).1 $$ HO with ⟨HOh, HOp, HOs⟩
  icases backend.bkRPool_intro d.γB d.P d.be $$ [HPool HOp] with ⟨HkP, HO1, HO2⟩
  · iframe HOp; iexact HPool
  wp_apply (hBCS lg d (W d.γB) (Pk d.γB) (Pr d.γB) (backend.rbData d.P D) hdec hm hmr) $$ [Htok HkP HRm]
    as %cs ⟨HkP, Htok, HRm, Hcs⟩
  · iframe HkP Htok HRm HB HnNC
    ipureintro; exact Hlg
  icases backend.bkRPool_shares d.γB d.P d.be $$ [HkP HO1 HO2] with ⟨-, HOp⟩
  · iframe HkP HO1 HO2
  ihave HO : backend.bOpen d.γB 1 $$ [HOh HOp HOs]
  · iapply (backend.bOpen_one_pool d.γB).2
    iframe HOh HOp HOs
  ihave HRB : backend.rbOwn d.γB (backend.rbData d.P D) $$ [HRm HRo]
  · iapply (backend.rbOwn_split d.γB membership.memberBkts (backend.rbData d.P D)).2
    isplitl [HRm]
    · iapply backend.rbOwnIn_part $$ HRm
    · iapply backend.rbOwnIn_part $$ HRo
  imodintro
  iapply HΦ
  iframe Htok
  isplitr [Hcs]
  rotate_left
  · iExactEq Hcs
    rfl
  iunfold bootPoolPreH
  iframe HBS HSC HH HRB HPool HrT HrA HrS HDl HSr HCl HnNC HOk
  iunfold bootLeft
  iframe Hwb HO

end restartPreH

end Perennial.EtcdGrove.etcd_dist.Skel
