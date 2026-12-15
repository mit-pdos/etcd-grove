/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L, I-S. **Selected-owner fresh `Finalize`, `Close`, and `serverRows` on `DataBorn`**
(`DataBornFinalizeSel.lean`, selected-owner twin of `DataBornFinalize.lean` and `DataBornClose.lean`):
* `dataBorn.backendClose_wp_sel`: `bootstrappedBackend.Close` over `backendBSel` (consumes `bkCloseB`).
* `dataBorn.finalize_wp_sel`: `bootstrappedCluster.Finalize` over `backendBSel`, running
  `FreshShareSel.dataBorn_finalize_stage_sel` (`< 2 → 2` at the actual live owner `some ρ`, 0 credits) and
  preserving the exact same `selectedRunCode` (`γA`, `ρ`, `x`, `selectedWriterB`, `bootBackendRowsQ ... (1/4)`)
  through `Finalize`.
* `dataBorn.serverRows_sel`: splits `isDataStoreOB ∗ backendBSel ... true ∗ finB` into `bootBackendRowsQ ... (1/4)`,
  `newPostKM`, `cmtInvKc` at `pendingKB ... (1/4)`, `dghostVar γA.ph.ck (1/2) 0`, `dataHalfKA`, `□ snapDirInvH`,
  `isDataStoreOB`, and the stage-2 pre-narrow handover bundle carrying `selectedWriterB` + `BornPh.running ... (some ρ)`.
* `dataBorn.serverRows_alarm_sel`: bundles `dataBorn.serverRows_sel` with `dataBorn_alarm_obs_sel` into a single
  `srvAlarmK`-shaped observation callback producing `backendHoBSel ... γA d.γB x.2.1` (which feeds directly into
  `dataBorn_handoverAt_sel` for `selectedActive` + `∃ g, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb`).
* Pre-open `DataBornFDB` operations (`dataU.touchData_holdsB`, `dataU.touchMember_holdsB`,
  `dataU.removeBackendDurably_holdsB`, `dataU.snapIs_holdsB`) already operate on `isDataStoreUB`/`snapUB`/`memberMadeUB`,
  matching `dataU.bootstrapBackend_holdsB_Sel` verbatim with zero duplication.

Proof tier: theorems over callee specs only (no `wp_proof`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandoverSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFDB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FreezeLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section helpersFinSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

private theorem newPostKM_bootLeft_joinSel (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → backend.Data → IProp GF) :
    newPostKM γ P W Pk (bootLeftW N) b D t Pr Hk ∗ bOpen γ 1 ⊢ newPostKM γ P W Pk (bootLeft N) b D t Pr Hk := by
  unfold newPostKM
  iintro ⟨⟨H1, H2, HK, Hr⟩, Ho⟩
  iframe H1 H2 Hr
  iunfold bootLeft
  iunfold bootLeftW at HK
  iframe HK Ho

private theorem bootNewPostIn_bootLeft_splitSel (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → backend.Data → IProp GF) :
    bootNewPostIn γ P W Pk (bootLeft N) b D t Pr Hk ⊢ bootNewPostIn γ P W Pk (bootLeftW N) b D t Pr Hk ∗ bOpen γ 1 := by
  unfold bootNewPostIn
  iintro ⟨H1, H2, HK, Hr⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hw, Ho⟩
  iframe H1 H2 Hr Ho
  iunfold bootLeftW
  iexact Hw

private theorem bootBackendRowsQ_beSel (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF) (Hp : IProp GF)
    (rd : Bool := false) :
    bootBackendRowsQ cfg bk γA q cil d cl (Lk := Lk) (Hp := Hp) (rd := rd) ⊢
      ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
      bootBackendRowsQ cfg bk γA q cil d cl (Lk := Lk) (Hp := Hp) (rd := rd) := by
  unfold bootBackendRowsQ
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %H13, H14, H15, H16, H17⟩
  isplitr
  · ipureintro
    obtain ⟨a, _, _, _, _, _, _, _, _, _, _, m, mr, c⟩ := H13
    exact ⟨a, m, mr, c⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H16 H17
  ipureintro; exact H13

end helpersFinSel

section finalizeSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F. **Selected-owner `bootstrappedBackend.Close` over `backendBSel`** (twin of `dataBorn.backendClose_wp`). -/
theorem dataBorn.backendClose_wp_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hClose : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedBackend.Close.spec (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg fin WLb }}
      (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
    {{ RET #(); isDataStoreOB c img eqD L γd WLb }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd bkl Lk γr k0 Ir cfg fin
  iintro %Φ ⟨#Hpkg, HO, HU⟩ HΦ
  iunfold backendBSel at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #Hs, Hv, #Hci, HC, Hr⟩
  iunfold bkCloseB at HC
  icases HC with ⟨%bk, %P, %W, %Pk, %Pr, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  wp_apply (hClose bkl bk γB P W Pk Pr be t) $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  iexact HO

/-- I-B, I-F, I-L. **Selected-owner `bootstrappedCluster.Finalize` over `backendBSel`**:
runs `FreshShareSel.dataBorn_finalize_stage_sel` (`< 2 → 2` at the actual live owner `some ρ`, 0 credits),
calls `bootstrappedCluster.Finalize.specPr` at `Pr := srvPr γr k0 γA.ph.ls`, and preserves the exact same
`selectedRunCode` (`γA`, `ρ`, `x`, `selectedWriterB`, `bootBackendRowsQ ... (1/4)`) inside `backendBSel ... true`. -/
theorem dataBorn.finalize_wp_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hFin : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedCluster.Finalize.specPr (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
      (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
    bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg false WLb ∗ preFinB_U γd }}
      (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗
        isDataStoreOB c img eqD L γd WLb ∗ finShotB_U γd ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb) ∨
         ⌜err = GoInterface.nil⌝ ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb ∗
           ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ finB c p L γd bkl be Lk Ir cfg) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro U c' s bc sto bw γd bkl Lk γr k0 Ir hsb hhw hmok hinit hid
  iintro %Φ ⟨#Hpkg, #Hzlg, Hc, Hs, Hw, Hcb, HO, HU, Hpf⟩ HΦ
  iunfold backendBSel at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #HDS, Hv, #Hci, HC, Hr⟩
  iunfold preFinB_U at Hpf
  icases Hpf with ⟨%γf0, %g0, #Hbd0, %hgn0, Hpf0⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseB at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  -- Bump `DataBorn`'s stage (< 2 → 2) using the actual live owner `some ρ`, framing `pendingGuard γA γA.ph (1/4)`
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  rcases x with ⟨γt0, i0, r0, γc0⟩
  imod dataBorn_finalize_stage_sel c img eqD L γd γf γc0 ρ g 0 γA γA.ph (1 : Qp).half.half (WLb γf)
      γB P0 W0 Pk0 i0 r0 gic0 gout0 γt0 Hk0 Pr0 1
      $$ HDS Hv Hci Hopen Hpf0 Hnc with ⟨Hv, Hopen, Hnc, #Hlb2⟩
  imodintro
  iframe Hnc
  ihave #HS : finShotB_U γd $$ []
  · iunfold finShotB_U; iexists γf, g; iframe Hbd Hlb2; ipureintro; exact hgn
  iunfold backendRowsBSel at Hr
  icases Hr with ⟨%bk, %cil, %d, %D, %gic1, %gout1, %γt1, %Hk1, #Hbk, %hp, Hrows, Hck, Hhalf, #HhkR, Hnw⟩
  isimp only [Bool.false_eq_true, ite_false, ↓reduceIte] at Hnw
  icases Hnw with ⟨Hnk, Hwb⟩
  obtain ⟨hγB, hbe0, hsnap, hdat⟩ := hp
  subst hγB
  icases bootBackendRowsQ_beSel _ _ _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  obtain ⟨hbe, hm, hmr, hcl⟩ := hf
  ihave Hnk := newPostKM_bootLeft_joinSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  subst hsb
  have h' := hFin cfg U c' s bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) p.N D (DFrac.own 1) (DFrac.own 1)
      DFrac.discard (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) (some i0)
      (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1)
      (fun _ => ⟨hmok, hinit, hid⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true) hbe hm hmr hcl
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [Hc Hs Hw Hcb Hnk Hwb] as %err ⟨Hc, Hs, Hbk2, Hw, Hnew, Htoks, Herr⟩
  · iframe Hc Hs Hw Hcb Hnk Hwb
    iframe #
    iapply srvPr_rbUpdS_memBkts γr k0 γA.ph.ls (backend.rbData d.P D)
  icases bootNewPostIn_bootLeft_splitSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ Hnew
    with ⟨Hnew, Hopen⟩
  -- Rebuild `backendBSel ... true` with the EXACT SAME `(γA, ρ, (γt0, i0, r0, γc0), selectedWriterB, selectedRunCode)`
  ihave HbB : backendBSel c img eqD p L γd sto.backend' Lk γr k0 Ir cfg true WLb $$ [Hv Hopen Hrows Hck Hhalf Hnew Htoks]
  · iunfold backendBSel
    iexists γf, g, (γt0, i0, r0, γc0), ρ, γA, d.γB, d.be, P0, W0, Pk0, gic0, gout0, Hk0, Pr0
    iframe Hbd HDS Hv Hci
    isplitr; · ipureintro; exact hgn
    isplitl [Hopen]
    · iunfold bkCloseB
      iexists bk', P', W', Pk', Pr', be', t'
      iframe Hbk' HB' HSC' Hopen
      ipureintro; exact Hbe'
    iunfold backendRowsBSel
    iexists bk, cil, d, D, gic1, gout1, γt1, Hk1
    iframe Hbk Hrows Hck Hhalf HhkR
    isplitr; · ipureintro; exact ⟨rfl, rfl, hsnap, hdat⟩
    isimp only [ite_true, ↓reduceIte]
    iframe Hnew Htoks
  iapply HΦ
  iframe Hc Hs Hw HO HS
  icases Herr with (%Herr | ⟨%Herr, Hdone⟩)
  · ileft
    iframe HbB
    ipureintro; exact Herr
  iright
  isplitr; · ipureintro; exact Herr
  iframe HbB
  iexists d.be
  iframe Hdone
  iunfold finB
  iframe HS
  iexists bk
  iframe Hbk
  ipureintro; exact hbe

/-- I-B, I-F, I-L, I-S. **Split the post-`Finalize` selected backend before the server's boot commits**
(selected-owner twin of `DataBornFinalize.dataBorn.serverRows`): yields `bootBackendRowsQ ... (1/4)`,
`newPostKM`, `cmtInvKc` at `pendingKB ... (1/4)`, `dghostVar γA.ph.ck (1/2) 0`, `dataHalfKA`, `□ snapDirInvH`,
`isDataStoreOB`, and the stage-2 pre-narrow handover bundle carrying `BornPh.running none none 0 x false (some ρ)`,
`bkHandleHoU`, `monoNatLbOwn g.γb 2`, and `selectedWriterB c g.γb x d.γB ρ γA`. -/
theorem dataBorn.serverRows_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl be : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isDataStoreOB c img eqD L γd WLb ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb ∗
      finB c p L γd bkl be Lk Ir cfg ⊢
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
        (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (ρ : GName)
        (Hk : backend.Data → IProp GF) (gic gout γt : GName),
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := Lk) (rd := true)
          (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeft p.N) d.be
          (bootGo.withMemBkts D) (some x.2.1) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        srvHkRow γA d.P γr k0 Hk ∗
        cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) x.2.1
          (pendingKB c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ x.2.2.2) gic gout γt Hk (srvPr γr k0 γA.ph.ls) ∗
        dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
        □ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb γf)) ∗
        isDataStoreOB c img eqD L γd WLb ∗ bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗
        bkHandleHoU bkl d.γB ∗ monoNatLbOwn g.γb 2 ∗ selectedWriterB c g.γb x d.γB ρ γA := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨HO, HU, HF⟩
  iunfold backendBSel at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P, %W, %Pk, %gic, %gout, %Hk, %Pr,
    #Hbd, %hgn, #HDS, Hv, #Hci, HC, Hr⟩
  iunfold finB at HF
  icases HF with ⟨HS, %bk0, #Hbk0, %hbe⟩
  iunfold finShotB_U at HS
  icases HS with ⟨%γf0, %g0, #Hbd0, %hgn0, #Hlb⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseB at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  iunfold backendRowsBSel at Hr
  icases Hr with ⟨%bk, %cil, %d, %D, %gic1, %gout1, %γt1, %Hk1, #Hbk, %hp, Hrows, Hck, Hhalf, #HhkR, Hnw⟩
  icombine Hbk Hbk0 gives %hbk
  have heq : bk = bk0 := hbk
  subst bk0
  icases bootBackendRowsQ_beSel _ _ _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  have hptr : d.be = be := go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 (hf.1.symm.trans hbe)).2
  obtain ⟨hγB, -, -, hdat⟩ := hp
  subst hγB
  iunfold isDataStoreOB at HO
  icases HO with ⟨%γf2, %g2, #Hbd2, %hgn2, -, #Hsi⟩
  ihave %heqf2 := bornPinD_agree γd γf γf2 $$ Hbd Hbd2
  subst heqf2
  isimp only [↓reduceIte] at Hnw
  icases Hnw with ⟨Hnew, Htoks⟩
  ihave Hnk := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnew Htoks]
  · iframe Hnew Htoks
  ihave Hnk := newPostKM_bootLeft_joinSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  iunfold bootBackendRowsQ at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, ⟨#Hcmt, Hp⟩, H17⟩
  iexists bk, γA, cil, d, D, γf, g, x, ρ, Hk1, gic1, gout1, γt1
  isplitr; · ipureintro; exact ⟨hptr.symm, hdat⟩
  iframe Hbk Hnk HhkR Hcmt Hck Hhalf Hbd HDS Hv Hlb
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hp H17]
  · iunfold bootBackendRowsQ
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hp H17
  isplitr; · iexact Hsi
  isplitr
  · iunfold isDataStoreOB
    iexists γf, g
    iframe Hbd HDS Hsi
    ipureintro; exact hgn
  isplitr; · ipureintro; exact hgn
  isplitr
  · iunfold bkHandleHoU
    iexists bk', P', W', Pk', Pr', be', t'
    iframe Hbk' HB' HSC'
    ipureintro; exact Hbe'
  iunfold selectedWriterB
  iexists P, W, Pk, Pk, Pr, kbStageIC c g.γb, Hk, gic, gout
  iExactEq Hci; rfl

/-- I-B, I-F, I-L, I-S. **Selected-owner fresh `serverRows` packaged with `srvAlarmK` yielding `backendHoBSel`**:
connects `dataBorn.serverRows_sel` and `dataBorn_alarm_obs_sel` so `restoreAlarms` narrows stage `2 → 3`
at the actual live owner `some ρ` and returns `backendHoBSel ... γA d.γB i0` (ready for `dataBorn_handoverAt_sel`). -/
theorem dataBorn.serverRows_alarm_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl be : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hcl : p.cl = c.cl) (hraft : { γr.raft.raft with reg := c.γ.reg } = c.γ)
    (hpre : γr.raft.pre = []) (hai0 : γr.raft.ai0 = W64 0)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (γk : KVNames) (hpin : kvPin c.γ γk)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isDataStoreOB c img eqD L γd WLb ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb ∗
      finB c p L γd bkl be Lk Ir cfg ⊢
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
        (i0 : Ino) (γf : GName) (Hk : backend.Data → IProp GF),
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := Lk) (rd := true)
          (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeft p.N) d.be
          (bootGo.withMemBkts D) (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        srvHkRow γA d.P γr k0 Hk ∗
        srvAlarmK γA d (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) γr k0
          (backendHoBSel c img eqD L γd bkl Lk Ir cfg γA d.γB i0 WLb) ∗
        dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
        bornPinD γd γf ∗
        □ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb γf)) ∗
        isDataStoreOB c img eqD L γd WLb := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  icases dataBorn.serverRows_sel c img eqD p L γd bkl be Lk γr k0 Ir cfg WLb $$ H with
    ⟨%bk, %γA, %cil, %d, %D, %γf, %g, %x, %ρ, %Hk, %gic, %gout, %γt, %hdat, #Hbk, Hrows, Hnk,
      #HhkR, #Hcmt, Hck, Hhalf, #Hsi, HO, #Hbd, %hgn, #HDS, Hv, Hbh, #Hlb, #Hsw⟩
  -- Extract `ciKeys d.P` and `d.P.RB` for `dataBorn_alarm_obs_sel`
  ihave ⟨%hci, Hrows⟩ : iprop(⌜ciKeys d.P ∧ ∀ n ∈ mvcc.restBuckets, d.P.RB n = true⌝ ∗
      bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := Lk) (rd := true)
        (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J))) $$ [Hrows]
  · iunfold bootBackendRowsQ at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %H13, H14, H15, H16, H17⟩
    isplitr
    · ipureintro
      refine ⟨H13.2.2.1, ?_⟩
      exact schema.kb_RB d
    iunfold bootBackendRowsQ
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H16 H17
    ipureintro; exact H13
  iexists bk, γA, cil, d, D, x.2.1, γf, Hk
  isplitr; · ipureintro; exact hdat
  iframe Hbk Hrows Hnk HhkR Hck Hhalf Hbd Hsi HO
  iunfold srvAlarmK
  iintro %γa %stl %RD %q #HL Hauth
  ihave #HLc : srvRLogLb (GF := GF) ⟨c.γ, [], W64 0⟩ [] $$ []
  · rw [← hraft, ← hpre, ← hai0]
    iExactEq HL; cases γr.raft; simp only [srvRLogLb, srvLE]
  ihave Hobs := dataBorn_alarm_obs_sel c img eqD L γd γf g x ρ (WLb γf) d p.cl γA (Ir d.γB)
    gic gout γt Hk (srvPr γr k0 γA.ph.ls) q γk γa stl RD hfresh hpin hci.1 hci.2
    $$ HDS Hv Hlb Hcmt HLc Hauth
  iunfold alarmSyncObs at Hobs
  iunfold alarmSyncObs
  iintro Hrb
  ihave Hobs := Hobs $$ Hrb
  iunfold batchSyncObs at Hobs
  iunfold batchSyncObs
  iintro %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc
  imod Hobs $$ %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc with ⟨Hph, Hg, HW, HPk, HPr, Ho, Hnc, Hrb, Hauth, Hv, #Hcl⟩
  imodintro
  iframe Hph Hg HW HPk HPr Ho Hnc Hrb Hauth
  iunfold backendHoBSel
  iexists γf, g, x, ρ
  iframe Hbd HDS Hv Hbh Hcl Hsw
  ipureintro; exact ⟨hgn, rfl⟩

/-- I-B, I-F, I-L, I-S. **Direct consumer test matching `NewServerFreshCore`'s `HkR` and `srvAlarmK`
destructuring** (`NewServerFreshCore.lean:947, 1423-1424, 1572-1588, 2758`):
destructures `dataBorn.serverRows_alarm_sel` at `Lk := writerLink L0 γr k0 γl`, `Ir := fun _ => True`,
and `WLb := walLbN NR L` to:
1. derive `#HfzC : srvFreezeCert γA d.P (srvPr γr k0 γA.ph.ls) Hk` via `srvFreezeCert_of` + `lkCertW_writer`
   + `#HkR` (`srvHkRow`) for the **same `Hk`** carried in `newPostKM`,
2. derive `srvHookLock_cert` (used by `srvBeHooked`) from `newPostKM`'s `isBackendS ... Hk` + `#HfzC`,
3. instantiate `srvAlarmK` at `(γa, astl, RD, q)` and compose the resulting `backendHoBSel ... γA d.γB i0`
   with `dataBorn_handoverAt_sel` to emit `DS`/`tokD` (`dataStoreR_crashN.spec` keeping `floorNz γf` separate),
   `selectedActive ... d.γB i0 (W64 0) γA`, and `∃ g, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb`. -/
theorem dataBorn.serverRows_alarm_sel_core_consumer [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hcore : crashCoreF.law (GF := GF))
    (NR : Robust.WalAbs → IProp GF) (NR' : GooseLocalGS GF → Robust.WalAbs → IProp GF)
    [∀ w, Persistent (NR w)] [∀ w, Timeless (NR w)] [∀ L' w', Persistent (NR' L' w')]
    (γd : GName) (bkl be : Loc) (L0 : TLink GF) (γr : ReadNames) (k0 : Nat) (γl : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hcl : p.cl = c.cl) (hraft : { γr.raft.raft with reg := c.γ.reg } = c.γ)
    (hpre : γr.raft.pre = []) (hai0 : γr.raft.ai0 = W64 0)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (γk : KVNames) (hpin : kvPin c.γ γk)
    (SD : GName → Nat → IProp GF)
    (hSD : ∀ γf j, SD γf j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (hNR : ∀ (γf : GName) (L' : GooseLocalGS GF) (w w' : Robust.WalAbs),
      Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (nrBOf NR L γf -∗ NR w ∗ NR' L' w'))
    (γa : auth.AuthNames) (astl : Loc) (RD : IProp GF) (q : Qp) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let Lk := writerLink L0 γr k0 γl
    let Ir : backend.BNames → IProp GF := fun _ => iprop(True)
    isDataStoreOB c img eqD L γd (walLbN NR L) ∗
      backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true (walLbN NR L) ∗
      finB c p L γd bkl be Lk Ir cfg ∗
      srvRaftLogInv (GF := GF) γr.raft ∗
      srvRLogLb (GF := GF) γr.raft [] ∗
      bornMember c L γd ∗ PreDB L γd ⊢
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
        (i0 : Ino) (γf : GName) (Hk : backend.Data → IProp GF),
        bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := Lk) (rd := true)
          (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeft p.N) d.be
          (bootGo.withMemBkts D) (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        srvFreezeCert γA d.P (srvPr γr k0 γA.ph.ls) Hk ∗
        (backend.isBackendS d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB)))
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB)))
          iprop(True) d.be (srvPr γr k0 γA.ph.ls) Hk -∗
          srvHookLock γA d.γB d.P (mvcc.api.mvccW d.gx)
            (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) d.be
            (srvPr γr k0 γA.ph.ls)) ∗
        (authApplyResPre (.on γa) astl (auth.bump auth.bootState) d RD -∗
          backend.alarmSyncObs d.γB d.P (mvcc.api.mvccW d.gx)
            (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB)))
            (srvPr γr k0 γA.ph.ls) d.be q (kitSet (.on γa)) restBootBk
            iprop(authApplyResPre (.on γa) astl (auth.bump auth.bootState) d RD ∗
              backendHoBSel c img eqD L γd bkl Lk Ir cfg γA d.γB i0 (walLbN NR L))) ∗
        (backendHoBSel c img eqD L γd bkl Lk Ir cfg γA d.γB i0 (walLbN NR L) ={⊤}=∗
          ∃ (DS tokD : IProp GF),
            ⌜Persistent DS ∧
              ∀ (L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
                (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
                dataStoreR_crashN.spec (skelK (GF := GF) c.γ.cl) γd (SD γf) (walLbF (P := skelP) walOf γf) NR
                  (floorNz γf) DS tokD
                  iprop((∃ R, dataInU L L' Q R c.dd V') ∗
                    idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
                  (fun w' d' => RestDBwFN c img eqD (NR' L') w' L' d')⌝ ∗
            DS ∗ tokD ∗
            selectedActive c img eqD L γd γf (walLbN NR L γf) d.γB i0 (W64 0) γA ∗
            (∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨HO, HB, HF, #Hsrl, #Hrlb0, #Hmem, Hpre⟩
  ihave Hres := dataBorn.serverRows_alarm_sel c img eqD p L γd bkl be (writerLink L0 γr k0 γl)
    γr k0 (fun _ => iprop(True)) cfg hcl hraft hpre hai0 hfresh γk hpin (walLbN NR L) $$ [HO HB HF]
  · iframe HO HB HF
  icases Hres with ⟨%bk, %γA, %cil, %d, %D, %i0, %γf, %Hk, -, -, Hrows, Hnew, #HkR, HaK, -, -, #Hbd, -, HO⟩
  -- Extract `#Hcons` from `bootBackendRowsQ` without consuming `Hrows`
  ihave ⟨#Hcons, Hrows⟩ : iprop(inv applyN (consInv γA TRow.triv (writerLink L0 γr k0 γl)) ∗
      bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := writerLink L0 γr k0 γl) (rd := true)
        (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J))) $$ [Hrows]
  · iunfold bootBackendRowsQ at Hrows
    icases Hrows with ⟨H1, H2, H3, #Hc, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17⟩
    iframe Hc
    iunfold bootBackendRowsQ
    iframe H1 H2 H3 Hc H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  -- Exact `NewServerFreshCore.lean:1572-1588` destructuring of `#HkR : srvHkRow` into `#HfzC : srvFreezeCert`
  ihave #HfzC : srvFreezeCert γA d.P (srvPr γr k0 γA.ph.ls) Hk $$ []
  · iunfold srvHkRow at HkR
    icases HkR with ⟨#HkS, #HkL⟩
    iapply (srvFreezeCert_of (Rw := TRow.triv) γA (writerLink L0 γr k0 γl) d.P _
      (ilCert γr k0 (uint.nat γA.ph.m0.1)) Hk)
    iframe Hcons HkS HkL
    iapply lkCertW_writer γA L0 γr k0 γl $$ Hsrl
  iexists bk, γA, cil, d, D, i0, γf, Hk
  iframe Hrows Hnew HfzC
  isplitr
  · -- Exact `NewServerFreshCore.lean:2758` `srvHookLock_cert` consumer at the same `Hk`
    iintro #HBS
    iapply (srvHookLock_cert γA d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P iprop(True))) d.be (srvPr γr k0 γA.ph.ls) Hk)
    iframe HBS HfzC
  isplitl [HaK]
  · -- Exact `NewServerFreshCore.lean:1423-1424` `srvAlarmK` instantiation
    iintro HAresO
    iunfold srvAlarmK at HaK
    iapply HaK $$ %γa %astl %RD %q Hrlb0 HAresO
  · -- Selected handover targeting `selectedActive` + `bootClosed`, keeping `floorNz γf` separate
    iintro Hho
    imod dataBorn_handoverAt_sel c img eqD L ⊤ hcore NR NR' γd γf bkl (writerLink L0 γr k0 γl)
      (fun _ => iprop(True)) cfg γA d.γB i0 SD hSD hImg hDet (hNR γf) $$ Hbd Hmem HO Hho Hpre
      with ⟨%DS, %tokD, %hDS, HDS, Htok, Hact, #Hcl, -, -⟩
    imodintro
    iexists DS, tokD
    iframe HDS Htok Hact Hcl
    ipureintro; exact hDS

/-! ### Guarded pre-`Finalize` `Close` and `Finalize` release (`threshold := 2`) -/

/-- I-B, I-F. **Pre-`Finalize` error-path `bootstrappedBackend.Close` over `backendBSelG`**
using `bootstrappedBackend.Close.specG` (no `Finalize` release required). -/
theorem dataBorn.backendClose_wp_selG (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hClose : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedBackend.Close.specG (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb }}
      (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
    {{ RET #(); isDataStoreOB c img eqD L γd WLb }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd bkl lw γl γr k0 Ir cfg
  iintro %Φ ⟨#Hpkg, HO, HU⟩ HΦ
  iunfold backendBSelG at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #Hs, Hv, #Hci, HC, Hr⟩
  iunfold bkCloseBG at HC
  icases HC with ⟨%bk, %P, %W, %Pk, %Pr, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  wp_apply (hClose (openingGate 2 g.γb γA) bkl bk γB P W Pk Pr be t) $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  iexact HO

/-- I-B, I-F, I-L. **Guarded fresh `bootstrappedCluster.Finalize` releasing `threshold := 2` to ungated `backendBSel`**:
1. Runs `FreshShareSel.dataBorn_finalize_stage_sel` (`< 2 → 2` at the actual live owner `some ρ`, 0 credits) to obtain
   the actual stage-2 receipt `#Hlb2 : monoNatLbOwn g.γb 2`.
2. Releases ALL FOUR guarded objects with `#Hlb2`:
   - `gatedLink 2` -> ungated `writerLink (srvLink γr.raft.raft lw) γr k0 γl` (`OpenGate.gatedLink_release 2`),
   - `storage.isBackendHooksG` -> ordinary `storage.isBackendHooks` (`bootBackendRowsQG_release`),
   - `newPostKMG` & `bkCloseBG` -> ordinary `newPostKM` & `bkCloseB` (`OpenGate.openingGate_release 2`, `newPostKMG_release`, `bkCloseBG_release`),
   - `openedHk 2` -> `srvHkRow γA d.P γr k0 Hk` (`OpenGate.openedHk_release 2`).
3. Calls ordinary `bootstrappedCluster.Finalize.specPr` and returns the **exact existing ungated**
   `backendBSel ... (Lk := writerLink (srvLink γr.raft.raft lw) γr k0 γl) ... true WLb` consumed by
   `dataBorn.serverRows_alarm_sel` and `dataBorn.serverRows_alarm_sel_core_consumer`. -/
theorem dataBorn.finalize_wp_selG (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hFin : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedCluster.Finalize.specPr (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
      (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    let Lk := writerLink (srvLink γr.raft.raft lw) γr k0 γl;
    sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
    bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb ∗ preFinB_U γd }}
      (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗
        isDataStoreOB c img eqD L γd WLb ∗ finShotB_U γd ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb) ∨
         ⌜err = GoInterface.nil⌝ ∗ backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb ∗
           ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ finB c p L γd bkl be Lk Ir cfg) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro U c' s bc sto bw γd bkl lw γl γr k0 Ir Lk hsb hhw hmok hinit hid
  iintro %Φ ⟨#Hpkg, #Hzlg, Hc, Hs, Hw, Hcb, HO, HU, Hpf⟩ HΦ
  iunfold backendBSelG at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #HDS, Hv, #Hci, HC, Hr⟩
  iunfold preFinB_U at Hpf
  icases Hpf with ⟨%γf0, %g0, #Hbd0, %hgn0, Hpf0⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseBG at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  -- 1. Bump `DataBorn` stage (< 2 → 2) at actual live owner `some ρ`, yielding `#Hlb2 : monoNatLbOwn g.γb 2`
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  rcases x with ⟨γt0, i0, r0, γc0⟩
  imod dataBorn_finalize_stage_sel c img eqD L γd γf γc0 ρ g 0 γA γA.ph (1 : Qp).half.half (WLb γf)
      γB P0 W0 Pk0 i0 r0 gic0 gout0 γt0 Hk0 Pr0 1
      $$ HDS Hv Hci Hopen Hpf0 Hnc with ⟨Hv, Hopen, Hnc, #Hlb2⟩
  imodintro
  iframe Hnc
  ihave #HS : finShotB_U γd $$ []
  · iunfold finShotB_U; iexists γf, g; iframe Hbd Hlb2; ipureintro; exact hgn
  -- 2. Release all four guarded objects at `#Hlb2 : monoNatLbOwn g.γb 2`
  ihave #HGall : □ (∀ S, openingGate 2 g.γb γA S) $$ []
  · iapply openingGate_release 2 g.γb γA $$ Hlb2
  ihave #HB'u : backend.isBackend γB P' W' Pk' be' Pr' $$ []
  · iapply backend.isBackendG_release (openingGate 2 g.γb γA) γB P' W' Pk' be' Pr' $$ HB' HGall
  ihave #HSC'u : backend.isStopChansM γB P' W' Pk' be' t' Pr' $$ []
  · iapply backend.isStopChansMG_release (openingGate 2 g.γb γA) γB P' W' Pk' be' t' Pr' $$ HSC' HGall
  iunfold backendRowsBSelG at Hr
  icases Hr with ⟨%bk, %cil, %d, %D, %gic1, %gout1, %γt1, %Hk1, #Hbk, %hp, HrowsG, Hck, Hhalf, %hHkRel, HnkG, Hwb⟩
  obtain ⟨hγB, hbe0, hsnap, hdat⟩ := hp
  subst hγB
  ihave #HhkR : srvHkRow γA d.P γr k0 Hk1 $$ []
  · iapply hHkRel $$ Hlb2
  ihave Hrows : bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := Lk) (rd := true)
      (Hp := iprop(cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) i0
          (pendingKB c γc0 g.γb ρ r0 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ γc0) gic1 gout1 γt1 Hk1 (srvPr γr k0 γA.ph.ls) ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) $$ [HrowsG]
  · iapply (bootBackendRowsQG_release cfg bk γA (1 : Qp).half.half cil d p.cl (monoNatLbOwn g.γb 2)
      TRow.triv (writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl) Lk _ true)
    iframe HrowsG
    isplitr; · iintro !>; iexact Hlb2
    iintro #Hc
    iapply gatedLink_release 2 γA TRow.triv (srvLink γr.raft.raft lw) γr k0 γl g.γb $$ Hc Hlb2
  ihave Hnk : backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D
      (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [HnkG]
  · iapply (backend.newPostKMG_release (fun _ => openingGate 2 g.γb γA) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D
      (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1)) $$ [HnkG]
    iframe HnkG
    iintro !>; iexact HGall
  -- 3. Run ordinary `bootstrappedCluster.Finalize.specPr` and emit the exact existing ungated `backendBSel ... true`
  icases bootBackendRowsQ_beSel _ _ _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  obtain ⟨hbe, hm, hmr, hcl⟩ := hf
  ihave Hnk := newPostKM_bootLeft_joinSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  subst hsb
  have h' := hFin cfg U c' s bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) p.N D (DFrac.own 1) (DFrac.own 1)
      DFrac.discard (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) (some i0)
      (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1)
      (fun _ => ⟨hmok, hinit, hid⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true) hbe hm hmr hcl
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [Hc Hs Hw Hcb Hnk Hwb] as %err ⟨Hc, Hs, Hbk2, Hw, Hnew, Htoks, Herr⟩
  · iframe Hc Hs Hw Hcb Hnk Hwb
    iframe #
    iapply srvPr_rbUpdS_memBkts γr k0 γA.ph.ls (backend.rbData d.P D)
  icases bootNewPostIn_bootLeft_splitSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ Hnew
    with ⟨Hnew, Hopen⟩
  ihave HbB : backendBSel c img eqD p L γd sto.backend' Lk γr k0 Ir cfg true WLb $$ [Hv Hopen Hrows Hck Hhalf Hnew Htoks]
  · iunfold backendBSel
    iexists γf, g, (γt0, i0, r0, γc0), ρ, γA, d.γB, d.be, P0, W0, Pk0, gic0, gout0, Hk0, Pr0
    iframe Hbd HDS Hv Hci
    isplitr; · ipureintro; exact hgn
    isplitl [Hopen]
    · iunfold bkCloseB
      iexists bk', P', W', Pk', Pr', be', t'
      iframe Hbk' HB'u HSC'u Hopen
      ipureintro; exact Hbe'
    iunfold backendRowsBSel
    iexists bk, cil, d, D, gic1, gout1, γt1, Hk1
    iframe Hbk Hrows Hck Hhalf HhkR
    isplitr; · ipureintro; exact ⟨rfl, rfl, hsnap, hdat⟩
    isimp only [ite_true, ↓reduceIte]
    iframe Hnew Htoks
  iapply HΦ
  iframe Hc Hs Hw HO HS
  icases Herr with (%Herr | ⟨%Herr, Hdone⟩)
  · ileft
    iframe HbB
    ipureintro; exact Herr
  iright
  isplitr; · ipureintro; exact Herr
  iframe HbB
  iexists d.be
  iframe Hdone
  iunfold finB
  iframe HS
  iexists bk
  iframe Hbk
  ipureintro; exact hbe

/-- I-B, I-F, I-L, I-S. **End-to-end composed Slice A check**:
`dataU.bootstrapBackend_holdsB_SelG` → `dataBorn.finalize_wp_selG` → `dataBorn.serverRows_alarm_sel_core_consumer`,
showing `backendBSelG` releases cleanly at `Finalize` into the exact ungated `backendBSel ... true` consumed by
`NewServerFreshCore` with zero `gatedLink` or guarded types escaping `Finalize`. -/
theorem dataBorn.guarded_fresh_to_core_consumer [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hFin : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedCluster.Finalize.specPr (GF := GF))
    (hcore : crashCoreF.law (GF := GF))
    (NR : Robust.WalAbs → IProp GF) (NR' : GooseLocalGS GF → Robust.WalAbs → IProp GF)
    [∀ w, Persistent (NR w)] [∀ w, Timeless (NR w)] [∀ L' w', Persistent (NR' L' w')]
    (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
    (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat)
    (hsb : sto.backend' = bkl) (hhw : bw.haveWAL' = false)
    (hmok : bootGo.membersOk cfg U) (hinit : bootGo.initMapOk U cfg.InitialClusterToken')
    (hid : bc.nodeID' = bootGo.id cfg U)
    (hcl : p.cl = c.cl) (hraft : { γr.raft.raft with reg := c.γ.reg } = c.γ)
    (hpre : γr.raft.pre = []) (hai0 : γr.raft.ai0 = W64 0)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (γk : KVNames) (hpin : kvPin c.γ γk)
    (SD : GName → Nat → IProp GF)
    (hSD : ∀ γf j, SD γf j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (hNR : ∀ (γf : GName) (L' : GooseLocalGS GF) (w w' : Robust.WalAbs),
      Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (nrBOf NR L γf -∗ NR w ∗ NR' L' w'))
    (γa : auth.AuthNames) (astl : Loc) (RD : IProp GF) (q : Qp) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let Lk := writerLink (srvLink γr.raft.raft lw) γr k0 γl;
    let Ir : backend.BNames → IProp GF := fun _ => iprop(True);
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗
        isDataStoreOB c img eqD L γd (walLbN NR L) ∗
        backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg (walLbN NR L) ∗
        preFinB_U γd ∗
        srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb (GF := GF) γr.raft [] ∗
        bornMember c L γd ∗ PreDB L γd }}
      (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ finShotB_U γd ∗
        (⌜err ≠ GoInterface.nil⌝ ∨
         ⌜err = GoInterface.nil⌝ ∗
         ∃ (be : Loc) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal)
           (D : backend.Data) (i0 : Ino) (γf : GName) (Hk : backend.Data → IProp GF),
           bootClusterDone U cfg bc.cl' be ∗
           bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d p.cl (Lk := Lk) (rd := true)
             (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
           backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
             (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeft p.N) d.be
             (bootGo.withMemBkts D) (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
           srvFreezeCert γA d.P (srvPr γr k0 γA.ph.ls) Hk) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hzlg, Hc, Hs, Hw, Hcb, HO, HBG, Hpf, #Hsrl, #Hrlb0, #Hmem, Hpre⟩ HΦ
  wp_apply (dataBorn.finalize_wp_selG c img eqD p L cfg hFin (walLbN NR L)
      U c' s bc sto bw γd bkl lw γl γr k0 (fun _ => iprop(True)) hsb hhw hmok hinit hid)
    $$ [$Hpkg $Hzlg $Hc $Hs $Hw $Hcb $HO $HBG $Hpf] as %err ⟨Hc, Hs, Hw, HO, #HfinS, Hr⟩
  iapply HΦ
  iframe Hc Hs Hw HfinS
  icases Hr with (⟨%Herr, -⟩ | ⟨%Herr, HB, %be, Hdone, Hfin⟩)
  · ileft; ipureintro; exact Herr
  iright
  isplitr; · ipureintro; exact Herr
  ihave Hcore := dataBorn.serverRows_alarm_sel_core_consumer c img eqD p L hcore NR NR'
    γd bkl be (srvLink γr.raft.raft lw) γr k0 γl cfg hcl hraft hpre hai0 hfresh γk hpin
    SD hSD hImg hDet hNR γa astl RD q $$ [HO HB Hfin Hpre]
  · iframe HO HB Hfin Hsrl Hrlb0 Hmem Hpre
  icases Hcore with ⟨%bk, %γA, %cil, %d, %D, %i0, %γf, %Hk, Hrows, Hnew, #HfzC, -, -, -⟩
  iexists be, bk, γA, cil, d, D, i0, γf, Hk
  iframe Hdone Hrows Hnew HfzC

/-! ### Guarded fresh `Close`, `Finalize`, and `serverRows_alarm` at `ciSavedFresh` + `bootSeal gBoot 0` + `freshRtMeta` -/

private theorem bootBackendRowsQTM_beSel (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster)
    (CP : GName → GName → w64 → w64 → w64 → IProp GF) (Lk : TLink GF) (Hp : IProp GF)
    (rd : Bool := false) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    bootBackendRowsQTM cfg bk γA q cil d cl CP (Lk := Lk) (Hp := Hp) (rd := rd) ⊢
      ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
      bootBackendRowsQTM cfg bk γA q cil d cl CP (Lk := Lk) (Hp := Hp) (rd := rd) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  unfold bootBackendRowsQTM
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %H13, H14, H15, H16, H17⟩
  isplitr
  · ipureintro
    obtain ⟨a, _, _, _, _, _, _, _, _, _, _, m, mr, c⟩ := H13
    exact ⟨a, m, mr, c⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H16 H17
  ipureintro; exact H13

/-- I-B, I-F. Pre-`Finalize` error-path `Close` over `backendBSelGFreshRt`. -/
theorem dataBorn.backendClose_wp_selGFreshRt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hClose : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedBackend.Close.specG (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendBSelGFreshRt c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb }}
      (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
    {{ RET #(); isDataStoreOB c img eqD L γd WLb }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd bkl lw γl γr k0 Ir cfg
  iintro %Φ ⟨#Hpkg, HO, HU⟩ HΦ
  iunfold backendBSelGFreshRt at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #Hs, Hv, #Hci, HC, Hr⟩
  iunfold bkCloseBG at HC
  icases HC with ⟨%bk, %P, %W, %Pk, %Pr, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  wp_apply (hClose (openingGate 2 g.γb γA) bkl bk γB P W Pk Pr be t) $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  iexact HO

/-- I-B, I-F. Post-`Finalize` error-path `Close` over `backendBSelFreshRt`. -/
theorem dataBorn.backendClose_wp_selFreshRt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hClose : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedBackend.Close.spec (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (bkl : Loc) (lw : GName) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat)
      (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 Ir cfg fin WLb }}
      (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
    {{ RET #(); isDataStoreOB c img eqD L γd WLb }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd bkl lw Lk γr k0 Ir cfg fin
  iintro %Φ ⟨#Hpkg, HO, HU⟩ HΦ
  iunfold backendBSelFreshRt at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #Hs, Hv, #Hci, HC, Hr⟩
  iunfold bkCloseB at HC
  icases HC with ⟨%bk, %P, %W, %Pk, %Pr, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  wp_apply (hClose bkl bk γB P W Pk Pr be t) $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  iexact HO

/-- I-B, I-F, I-L. **Guarded fresh `Finalize` releasing `backendBSelGFreshRt` → `backendBSelFreshRt`**:
preserves the exact same `(lw, gBoot, bootSeal gBoot (W64 0), ciSavedFreshAt, freshRtMeta)` across `Finalize`. -/
theorem dataBorn.finalize_wp_selGFreshRt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hFin : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedCluster.Finalize.specPr (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
      (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    let Lk := writerLink (srvLink γr.raft.raft lw) γr k0 γl;
    sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
    bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendBSelGFreshRt c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb ∗ preFinB_U γd }}
      (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗
        isDataStoreOB c img eqD L γd WLb ∗ finShotB_U γd ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 Ir cfg true WLb) ∨
         ⌜err = GoInterface.nil⌝ ∗ backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 Ir cfg true WLb ∗
           ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ finB c p L γd bkl be Lk Ir cfg) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro U c' s bc sto bw γd bkl lw γl γr k0 Ir Lk hsb hhw hmok hinit hid
  iintro %Φ ⟨#Hpkg, #Hzlg, Hc, Hs, Hw, Hcb, HO, HU, Hpf⟩ HΦ
  iunfold backendBSelGFreshRt at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #HDS, Hv, #Hci, HC, Hr⟩
  iunfold preFinB_U at Hpf
  icases Hpf with ⟨%γf0, %g0, #Hbd0, %hgn0, Hpf0⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseBG at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  rcases x with ⟨γt0, i0, r0, γc0⟩
  imod dataBorn_finalize_stage_sel c img eqD L γd γf γc0 ρ g 0 γA γA.ph (1 : Qp).half.half (WLb γf)
      γB P0 W0 Pk0 i0 r0 gic0 gout0 γt0 Hk0 Pr0 1
      $$ HDS Hv Hci Hopen Hpf0 Hnc with ⟨Hv, Hopen, Hnc, #Hlb2⟩
  imodintro
  iframe Hnc
  ihave #HS : finShotB_U γd $$ []
  · iunfold finShotB_U; iexists γf, g; iframe Hbd Hlb2; ipureintro; exact hgn
  ihave #HGall : □ (∀ S, openingGate 2 g.γb γA S) $$ []
  · iapply openingGate_release 2 g.γb γA $$ Hlb2
  ihave #HB'u : backend.isBackend γB P' W' Pk' be' Pr' $$ []
  · iapply backend.isBackendG_release (openingGate 2 g.γb γA) γB P' W' Pk' be' Pr' $$ HB' HGall
  ihave #HSC'u : backend.isStopChansM γB P' W' Pk' be' t' Pr' $$ []
  · iapply backend.isStopChansMG_release (openingGate 2 g.γb γA) γB P' W' Pk' be' t' Pr' $$ HSC' HGall
  iunfold backendRowsBSelGFreshRt at Hr
  icases Hr with ⟨%gBoot, %bk, %cil, %d, %D, %gic1, %gout1, %γt1, %Hk1, #Hseal, #Hbk, %hp, HrowsG, Hck, Hhalf, %hHkRel, HnkG, Hwb⟩
  obtain ⟨hγB, hbe0, hsnap, hdat⟩ := hp
  subst hγB
  ihave #HhkR : srvHkRow γA d.P γr k0 Hk1 $$ []
  · iapply hHkRel $$ Hlb2
  ihave Hrows : bootBackendRowsQTM cfg bk γA (1 : Qp).half.half cil d p.cl (ciSavedFreshAt gBoot lw p.cl)
      (Lk := Lk) (rd := true)
      (Hp := iprop(cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (freshRtMeta p.cl none lw γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True)))) i0
          (pendingKB c γc0 g.γb ρ r0 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ γc0) gic1 gout1 γt1 Hk1 (srvPr γr k0 γA.ph.ls) ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) $$ [HrowsG]
  · iapply (bootBackendRowsQGTM_release cfg bk γA (1 : Qp).half.half cil d p.cl (monoNatLbOwn g.γb 2)
      (ciSavedFreshAt gBoot lw p.cl)
      TRow.triv (writerLink (gatedLink 2 g.γb (srvLink γr.raft.raft lw)) γr k0 γl) Lk _ true)
    iframe HrowsG
    isplitr; · iintro !>; iexact Hlb2
    iintro #Hc
    iapply gatedLink_release 2 γA TRow.triv (srvLink γr.raft.raft lw) γr k0 γl g.γb $$ Hc Hlb2
  ihave Hnk : backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (freshRtMeta p.cl none lw γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
      (bootLeftW p.N) d.be D (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [HnkG]
  · iapply (backend.newPostKMG_release (fun _ => openingGate 2 g.γb γA) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (freshRtMeta p.cl none lw γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
      (bootLeftW p.N) d.be D (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1)) $$ [HnkG]
    iframe HnkG
    iintro !>; iexact HGall
  icases bootBackendRowsQTM_beSel (L := L) _ _ _ _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  obtain ⟨hbe, hm, hmr, hcl⟩ := hf
  ihave Hnk := newPostKM_bootLeft_joinSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  subst hsb
  have h' := hFin cfg U c' s bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (freshRtMeta p.cl none lw γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
      p.N D (DFrac.own 1) (DFrac.own 1)
      DFrac.discard (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) (some i0)
      (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1)
      (fun _ => ⟨hmok, hinit, hid⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true) hbe hm hmr hcl
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [Hc Hs Hw Hcb Hnk Hwb] as %err ⟨Hc, Hs, Hbk2, Hw, Hnew, Htoks, Herr⟩
  · iframe Hc Hs Hw Hcb Hnk Hwb
    iframe #
    iapply srvPr_rbUpdS_memBkts γr k0 γA.ph.ls (backend.rbData d.P D)
  icases bootNewPostIn_bootLeft_splitSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ Hnew
    with ⟨Hnew, Hopen⟩
  ihave HbB : backendBSelFreshRt c img eqD p L γd sto.backend' lw Lk γr k0 Ir cfg true WLb
      $$ [Hv Hopen Hrows Hck Hhalf Hnew Htoks]
  · iunfold backendBSelFreshRt
    iexists γf, g, (γt0, i0, r0, γc0), ρ, γA, d.γB, d.be, P0, W0, Pk0, gic0, gout0, Hk0, Pr0
    iframe Hbd HDS Hv Hci
    isplitr; · ipureintro; exact hgn
    isplitl [Hopen]
    · iunfold bkCloseB
      iexists bk', P', W', Pk', Pr', be', t'
      iframe Hbk' HB'u HSC'u Hopen
      ipureintro; exact Hbe'
    iunfold backendRowsBSelFreshRt
    iexists gBoot, bk, cil, d, D, gic1, gout1, γt1, Hk1
    iframe Hseal Hbk Hrows Hck Hhalf HhkR
    isplitr; · ipureintro; exact ⟨rfl, rfl, hsnap, hdat⟩
    isimp only [ite_true, ↓reduceIte]
    iframe Hnew Htoks
  iapply HΦ
  iframe Hc Hs Hw HO HS
  icases Herr with (%Herr | ⟨%Herr, Hdone⟩)
  · ileft
    iframe HbB
    ipureintro; exact Herr
  iright
  isplitr; · ipureintro; exact Herr
  iframe HbB
  iexists d.be
  iframe Hdone
  iunfold finB
  iframe HS
  iexists bk
  iframe Hbk
  ipureintro; exact hbe

/-- I-B, I-F, I-L, I-S. Split `backendBSelFreshRt ... true ∗ finB` into `bootSeal gBoot (W64 0)`,
`bootBackendRowsQTM ... (ciSavedFreshAt gBoot lw p.cl)`, `newPostKM ... (freshRtMeta ...)`, and handover bundle. -/
theorem dataBorn.serverRows_selFreshRt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl be : Loc) (lw : GName) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat)
    (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isDataStoreOB c img eqD L γd WLb ∗ backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 Ir cfg true WLb ∗
      finB c p L γd bkl be Lk Ir cfg ⊢
      ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal)
        (D : backend.Data) (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (ρ : GName)
        (Hk : backend.Data → IProp GF) (gic gout γt : GName),
        bootSeal gBoot (W64 0) ∗
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRowsQTM cfg bk γA (1 : Qp).half.half cil d p.cl (ciSavedFreshAt gBoot lw p.cl)
          (Lk := Lk) (rd := true)
          (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (freshRtMeta p.cl none lw γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
          (bootLeft p.N) d.be (bootGo.withMemBkts D) (some x.2.1) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        srvHkRow γA d.P γr k0 Hk ∗
        cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (freshRtMeta p.cl none lw γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True)))) x.2.1
          (pendingKB c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ x.2.2.2) gic gout γt Hk (srvPr γr k0 γA.ph.ls) ∗
        dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
        □ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb γf)) ∗
        isDataStoreOB c img eqD L γd WLb ∗ bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗
        bkHandleHoU bkl d.γB ∗ monoNatLbOwn g.γb 2 ∗ selectedWriterB c g.γb x d.γB ρ γA := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨HO, HU, HF⟩
  iunfold backendBSelFreshRt at HU
  icases HU with ⟨%γf, %g, %x, %ρ, %γA, %γB, %be0, %P, %W, %Pk, %gic, %gout, %Hk, %Pr,
    #Hbd, %hgn, #HDS, Hv, #Hci, HC, Hr⟩
  iunfold finB at HF
  icases HF with ⟨HS, %bk0, #Hbk0, %hbe⟩
  iunfold finShotB_U at HS
  icases HS with ⟨%γf0, %g0, #Hbd0, %hgn0, #Hlb⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseB at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  iunfold backendRowsBSelFreshRt at Hr
  icases Hr with ⟨%gBoot, %bk, %cil, %d, %D, %gic1, %gout1, %γt1, %Hk1, #Hseal, #Hbk, %hp, Hrows, Hck, Hhalf, #HhkR, Hnw⟩
  icombine Hbk Hbk0 gives %hbk
  have heq : bk = bk0 := hbk
  subst bk0
  icases bootBackendRowsQTM_beSel (L := L) _ _ _ _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  have hptr : d.be = be := go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 (hf.1.symm.trans hbe)).2
  obtain ⟨hγB, -, -, hdat⟩ := hp
  subst hγB
  iunfold isDataStoreOB at HO
  icases HO with ⟨%γf2, %g2, #Hbd2, %hgn2, -, #Hsi⟩
  ihave %heqf2 := bornPinD_agree γd γf γf2 $$ Hbd Hbd2
  subst heqf2
  isimp only [↓reduceIte] at Hnw
  icases Hnw with ⟨Hnew, Htoks⟩
  ihave Hnk := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnew Htoks]
  · iframe Hnew Htoks
  ihave Hnk := newPostKM_bootLeft_joinSel _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  iunfold bootBackendRowsQTM at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, ⟨#Hcmt, Hp⟩, H17⟩
  iexists gBoot, bk, γA, cil, d, D, γf, g, x, ρ, Hk1, gic1, gout1, γt1
  iframe Hseal Hbk Hnk HhkR Hcmt Hck Hhalf Hbd HDS Hv Hlb
  isplitr; · ipureintro; exact ⟨hptr.symm, hdat⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hp H17]
  · iunfold bootBackendRowsQTM
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hp H17
  isplitr; · iexact Hsi
  isplitr
  · iunfold isDataStoreOB
    iexists γf, g
    iframe Hbd HDS Hsi
    ipureintro; exact hgn
  isplitr; · ipureintro; exact hgn
  isplitr
  · iunfold bkHandleHoU
    iexists bk', P', W', Pk', Pr', be', t'
    iframe Hbk' HB' HSC'
    ipureintro; exact Hbe'
  iunfold selectedWriterB
  iexists P, W, Pk, Pk, Pr, kbStageIC c g.γb, Hk, gic, gout
  iExactEq Hci; rfl

/-- I-B, I-F, I-L, I-S. Selected-owner fresh `serverRows` at `ciSavedFresh` + `bootSeal gBoot 0` + `freshRtMeta`
packaged with `srvAlarmK` yielding `backendHoBSel`. -/
theorem dataBorn.serverRows_alarm_selFreshRt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl be : Loc) (lw : GName) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat)
    (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hcl : p.cl = c.cl) (hraft : { γr.raft.raft with reg := c.γ.reg } = c.γ)
    (hpre : γr.raft.pre = []) (hai0 : γr.raft.ai0 = W64 0)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (γk : KVNames) (hpin : kvPin c.γ γk)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isDataStoreOB c img eqD L γd WLb ∗ backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 Ir cfg true WLb ∗
      finB c p L γd bkl be Lk Ir cfg ⊢
      ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal)
        (D : backend.Data) (i0 : Ino) (γf : GName) (Hk : backend.Data → IProp GF),
        bootSeal gBoot (W64 0) ∗
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRowsQTM cfg bk γA (1 : Qp).half.half cil d p.cl (ciSavedFreshAt gBoot lw p.cl)
          (Lk := Lk) (rd := true)
          (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (freshRtMeta p.cl none lw γA.ph γB d.P (Ir γB) (fun _ => iprop(True))))
          (bootLeft p.N) d.be (bootGo.withMemBkts D) (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        srvHkRow γA d.P γr k0 Hk ∗
        srvAlarmK γA d
          (batchLockInv γA (freshRtMeta p.cl none lw γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True)))) γr k0
          (backendHoBSel c img eqD L γd bkl Lk Ir cfg γA d.γB i0 WLb) ∗
        dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
        bornPinD γd γf ∗
        □ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb γf)) ∗
        isDataStoreOB c img eqD L γd WLb := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  icases dataBorn.serverRows_selFreshRt c img eqD p L γd bkl be lw Lk γr k0 Ir cfg WLb $$ H with
    ⟨%gBoot, %bk, %γA, %cil, %d, %D, %γf, %g, %x, %ρ, %Hk, %gic, %gout, %γt, #Hseal, %hdat, #Hbk, Hrows, Hnk,
      #HhkR, #Hcmt, Hck, Hhalf, #Hsi, HO, #Hbd, %hgn, #HDS, Hv, Hbh, #Hlb, #Hsw⟩
  ihave ⟨%hci, Hrows⟩ : iprop(⌜ciKeys d.P ∧ ∀ n ∈ mvcc.restBuckets, d.P.RB n = true⌝ ∗
      bootBackendRowsQTM cfg bk γA (1 : Qp).half.half cil d p.cl (ciSavedFreshAt gBoot lw p.cl)
        (Lk := Lk) (rd := true)
        (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J))) $$ [Hrows]
  · iunfold bootBackendRowsQTM at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %H13, H14, H15, H16, H17⟩
    isplitr
    · ipureintro
      refine ⟨H13.2.2.1, ?_⟩
      exact schema.kb_RB d
    iunfold bootBackendRowsQTM
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H16 H17
    ipureintro; exact H13
  iexists gBoot, bk, γA, cil, d, D, x.2.1, γf, Hk
  iframe Hseal Hbk Hrows Hnk HhkR Hck Hhalf Hbd Hsi HO
  isplitr; · ipureintro; exact hdat
  iunfold srvAlarmK
  iintro %γa %stl %RD %q #HL Hauth
  ihave #HLc : srvRLogLb (GF := GF) ⟨c.γ, [], W64 0⟩ [] $$ []
  · rw [← hraft, ← hpre, ← hai0]
    iExactEq HL; cases γr.raft; simp only [srvRLogLb, srvLE]
  ihave Hobs := dataBorn_alarm_obs_sel_freshRt c img eqD L γd γf g x ρ (WLb γf) d p.cl lw γA (Ir d.γB)
    gic gout γt Hk (srvPr γr k0 γA.ph.ls) q γk γa stl RD hfresh hpin hci.1 hci.2
    $$ HDS Hv Hlb Hcmt HLc Hauth
  iunfold alarmSyncObs at Hobs
  iunfold alarmSyncObs
  iintro Hrb
  ihave Hobs := Hobs $$ Hrb
  iunfold batchSyncObs at Hobs
  iunfold batchSyncObs
  iintro %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc
  imod Hobs $$ %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc with ⟨Hph, Hg, HW, HPk, HPr, Ho, Hnc, Hrb, Hauth, Hv, #Hcl⟩
  imodintro
  iframe Hph Hg HW HPk HPr Ho Hnc Hrb Hauth
  iunfold backendHoBSel
  iexists γf, g, x, ρ
  iframe Hbd HDS Hv Hbh Hcl Hsw
  ipureintro; exact ⟨hgn, rfl⟩

end finalizeSel

end Perennial.EtcdGrove.etcd_dist.Skel
