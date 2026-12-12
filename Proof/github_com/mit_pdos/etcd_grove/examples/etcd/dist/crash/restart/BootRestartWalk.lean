/- Lean-first (no Rocq counterpart).

**`bootstrap`'s restart branch at an image, over the restart walk's hypotheses** (theorem A M2, restart walk G3
pieces 2-4, zeldovich-proving-3, 2026-12-11; branch `restartwalk/2026-12-11`). The port of
`bootstrap.wp_restartKeptG` (`robust/BootRestartG.lean`) onto `RestartHyps` (`Ops.lean`, re-cut of 2026-12-11), with
no lens, slot, keep or overlay:
* the WAL's probes are `walR.Exist`/`walR.Unsaved`/`walR.dirW` over the code's handle `CodeW`;
* `bootstrapBackend(cfg, true)` is one call, D1 (`dataR.bootstrapBackend.spec`, kveq), which hides the `.snap.db`
  recovery (so one case, not the kept/recover pair);
* `bootstrapWALFromSnapshot(cfg, backend)` is walked here (`walFromSnapR_wp`): `walR.open.spec`, the open WAL into
  C12's form (`walR.toC.law`), C12 with its catch-up fact (`walCatchUpCU.spec`, walcu), the open WAL's rows after it
  (`walR.rows.law`, raftcrash), the log line and `SetRaftTerm`; the error path's `Close` is not reached (C12 returns
  `nil`);
* the rest (`bootstrapCluster`, `bootstrapStorage`, `Finalize`, the conf state from the backend's members,
  `bootstrapRaft`) over their plain specs, as `wp_restartKeptG`, and `bootRestartG.okRK` for the record.

Defs tier: every callee spec is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootRestartG

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section walk
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **C12 with its catch-up fact** (I-CU, I-W, I-R; walcu's; the instance `RestartText.catchUp` is to be):
`walCatchUp.spec` (`Ops.lean`) with the catch-up fact `CU w' (metaIdx D)` (the backend's index within the records'
base and commit once the open WAL's rows are read, `walR.rows.law`) and the record's logger and flag unchanged (the
catch-up moves only the handle, hard state, entries, snapshot and metadata, `bootstrap.go:782-846`) in its post. -/
abbrev walCatchUpCU.spec (R : ImgR GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (BR : GName → GoInterface → backend.Data → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (MR : GName → GoInterface → backend.Data → IProp GF) (CU : Robust.WalAbs → w64 → Prop) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bw : Loc) (v : bootstrappedWAL) (γ : SrvRaft)
    (γw γd γf : GName) (w : Robust.WalAbs) (S : RaftState) (be : GoInterface) (D : backend.Data) (r : Option Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bw ↦ v ∗ WOc γw v w S ∗ BR γd be D ∗ MR γd be D ∗ RestartTmp.dbCert γ r D ∗
      R.SD hG.goose_localGS γd γf (uint.nat (metaIdx D)) }}
    (App (App (Val (bw @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
      (Val #be))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ BR γd be D ∗
      ∃ (v' : bootstrappedWAL) (w' : Robust.WalAbs), bw ↦ v' ∗ WOc γw v' w' S ∗
        ⌜CU w' (metaIdx D) ∧ v'.lg' = v.lg' ∧ v'.haveWAL' = v.haveWAL'⌝ ∗
        (⌜w' = w⌝ ∨ ∃ σ0 σ' : StorContents, ⌜CR σ0 σ' w w'⌝ ∗ Robust.bootFixOf γ.cl S σ' ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ0 ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ') }}

/-- `p.GetCommit()` of a hard state that may be `nil` (copy of `WalRestartBoot.lean`'s private lemma). -/
theorem walkR.getCommit_hsOpt (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetCommit")) (Val #()))
    {{ RET #hs.Commit'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGC.2 $$ Hpkg HΦ
  · iapply (hGC.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- `p.GetTerm()` of a hard state that may be `nil` (copy of `WalRestartBoot.lean`'s private lemma). -/
theorem walkR.getTerm_hsOpt (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetTerm")) (Val #()))
    {{ RET #hs.Term'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGT.2 $$ Hpkg HΦ
  · iapply (hGT.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **`bootstrapWALFromSnapshot(cfg, backend)` at a restart** (I-W, I-R, I-CU; `bootstrap.go:695-737`): from D1's
record (the snapshot argument certified, the backend's rows, C12's inputs) and the code's WAL handle, the open WAL
(`walR.open.spec`), into C12's form (`walR.toC.law`), caught up (`walCatchUpCU.spec`), its rows read
(`walR.rows.law`); not forcing a new cluster (R8), the log line, the raft term set (`SetRaftTerm`). Post: the record at
the caught-up value `v`, the backend's rows at the hard state's term, the open WAL's rows (`wal.restartOkL`, the
area's share, `walRecRows`, the read's facts at the backend index) and the hand-off form `WOh`. -/
theorem walFromSnapR_wp [inj : go.BasicIntoValInj] (R : ImgR GF) (W : RestartWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (BR MR : GName → GoInterface → backend.Data → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (hOpen : walR.open.spec R W cfg) (hToC : walR.toC.law W WOc cfg id)
    (hCU : walCatchUpCU.spec R WOc BR CR MR CU) (hRows : walR.rows.law W WOc CU cfg id)
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (hf : cfg.ForceNewCluster' = false) (hns : cfg.UnsafeNoFsync' = false)
    (bkl : Loc) (bk : bootstrappedBackend) (so : Option SnapC) (γ : SrvRaft) (γw γd γf : GName) (r : Option Nat)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data) (Hp : IProp GF) (Lk : TLink GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bkl ↦ bk ∗ snapOptCC bk.snapshot' (DFrac.own 1) so ∗
        (⌜snapPairOf (so.map SnapC.model) = (W64 0, W64 0)⌝ ∨
          ∃ p : Loc, W.recR γw p (snapPairOf (so.map SnapC.model)).1 (snapPairOf (so.map SnapC.model)).2) ∗
        R.CodeW hG.goose_localGS γw γf ∗
        bootBackendRowsRX cfg bk γA cil d γ.cl Hp Lk ∗
        BR γd bk.be' Dn ∗ MR γd bk.be' Dn ∗ □ RestartTmp.dbCert γ r Dn ∗
        R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw : Loc), RET (PairV #bw #(GoInterface.nil));
        ∃ (v : bootstrappedWAL) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (cid : w64),
          bw ↦ v ∗ ⌜v.lg' = cfg.Logger' ∧ v.haveWAL' = true⌝ ∗ bkl ↦ bk ∗
          bootBackendRowsRAtX cfg bk γA cil d γ.cl σ.hs.Term' Hp Lk ∗ BR γd bk.be' Dn ∗
          wal.restartOkL cfg id cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗ walRecRows id cid σ v ∗
          ⌜walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat (metaIdx Dn) ∧
            uint.nat (metaIdx Dn) ≤ σ.commit ∧ (uint.nat (metaIdx Dn) = 0 ∨ σ.hs.Term' ≠ W64 0)⌝ ∗
          W.WOh γw v.w' }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hcert, Hcw, Hrows, HBR, HMR, #Hdb, HSD⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold bootBackendRowsRX at Hrows
  iNamed Hrows
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  -- `openWALFromSnapshot(cfg, be.snapshot)`
  wp_apply (hOpen γw γf bk.snapshot' (DFrac.own 1) so hns) $$ [Hsnap Hcw Hcert]
    as %w %hp %esl %sp' %mp ⟨%Hsp, Hsnap, HWO, HrdR⟩
  · iframe Hlg Hsnap Hcw Hcert
  subst Hsp
  iapply wp_fupd
  imod (hToC γw w hp esl bk.snapshot' mp so) $$ [HWO HrdR Hsnap] with ⟨%wa, %S, %cid0, HWc, #Hmp⟩
  · iframe HWO HrdR Hsnap
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`
  wp_apply (hCU cfg «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) γ γw γd γf wa S bk.be'
      Dn r) $$ [«$r0» HWc HBR HMR HSD]
    as %err ⟨%Herr, HBR, %v', %w', Hbw, HWc, %Hcu, -⟩
  · iframe «$r0» HWc HBR HMR Hlg Hdb HSD
  subst Herr
  obtain ⟨Hcu, Hvlg, Hvhw⟩ := Hcu
  simp only at Hvlg Hvhw
  imod (hRows γw v' w' S (metaIdx Dn) Hcu) $$ HWc with ⟨%h, %σ, %Hs, %cid, HrOk, Harea, HRR, %Hσ, HWOh⟩
  (try wp_auto)
  -- not forcing a new cluster: the log line
  rw [hf]
  (try wp_auto)
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  iunfold walRecRows at HRR
  icases HRR with ⟨Hsn, #Hmeta, #Hst, #Hez⟩
  (try wp_auto)
  wp_apply (hIDStrP _ DFrac.discard cid0) as %s1 -
  · iframe MclusterID
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP _ DFrac.discard id) as %s2 -
  · iframe MnodeID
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
  -- `be.ci.SetRaftTerm(bwal.st.GetTerm())`
  wp_apply (walkR.getTerm_hsOpt hGTh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [Hci]
  try wp_auto
  ihave #Hmono : iprop(□ (∀ k : w64, ∀ t : w64, srvCIP (GF := GF) γ.cl γA.reg γA.dn k t (W64 0) -∗
      srvCIP γ.cl γA.reg γA.dn k t (rtMax (W64 0) σ.hs.Term'))) $$ []
  · iintro !> %k' %t Hp
    iapply srvCIP_rt0_mono $$ Hp
  wp_apply (hSRT cil γA.ci (srvCIP γ.cl γA.reg γA.dn) (W64 0) σ.hs.Term') $$ [Hrt] as Hrt
  · iframe HisCI Hrt Hmono
  try wp_auto
  ihave Hrt : ciRaftTerm γA.ci σ.hs.Term' $$ [Hrt]
  · rw [rtMax_zero_left]; iexact Hrt
  -- the records back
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
  iframe Hbw Hbp HBR HrOk Harea HWOh
  isplitr
  · ipureintro; exact ⟨Hvlg, Hvhw⟩
  isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRAtX
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  isplitl [Hsn]
  · iunfold walRecRows
    iframe Hsn Hmeta Hst Hez
  ipureintro; exact Hσ

end walk

end Skel
end etcd_dist
end EtcdGrove
end Perennial
