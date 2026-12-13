/- Lean-first (no Rocq counterpart).

**`Finalize`'s data-store part on `DataBorn` (`dataU.Finalize.spec`)** (X04 hole #9 / Step 2 of switching
`X04.member` from `FDU` to `DataBorn` + `RestDBw`; I-B, I-F, I-L).

`c.Finalize(cfg, s)` at a first start (`bootstrap.go:584-599`):
* `dataBorn.finalize_stage`: before calling Go's `Finalize`, bumps `DataBorn`'s two-share stage counter `g.γb` from
  below 2 to 2 (`kbStageB_finalize`), consuming `preFinB_U`'s `token g.γpf` into `preFinB g.γpf g.γb 2` and minting
  persistent `finShotB_U` (`monoNatLbOwn g.γb 2`). Zero later credits: `wp_notCrashed_acc` gives `notCrashed` to
  open `dataBN` (timeless `dataRepB`) and `cmtN` (with `bOpen γB 1` refuting `bStopped γB`, timeless `kbStageB`).
* `dataBorn.finalize_wp`: applies `bootstrappedCluster.Finalize.spec`'s first-start arm at crash tag `some i0`,
  returning `isDataStoreOB`, `finShotB_U`, `backendB … true` on both arms, and `bootClusterDone ∗ finB` on `err = nil`.

Proof tier: a theorem over its callee's spec (imports Defs-tier modules and callee Spec only). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandover
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section helpers
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

private theorem newPostKM_bootLeft_joinB (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → backend.Data → IProp GF) :
    newPostKM γ P W Pk (bootLeftW N) b D t Pr Hk ∗ bOpen γ 1 ⊢ newPostKM γ P W Pk (bootLeft N) b D t Pr Hk := by
  unfold newPostKM
  iintro ⟨⟨H1, H2, HK, Hr⟩, Ho⟩
  iframe H1 H2 Hr
  iunfold bootLeft
  iunfold bootLeftW at HK
  iframe HK Ho

private theorem bootNewPostIn_bootLeft_splitB (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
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

private theorem bootBackendRows_beB (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF) (Hp : IProp GF) :
    bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp) ⊢
      ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
      bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp) := by
  unfold bootBackendRows
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %H13, H14, H15, H16, H17⟩
  isplitr
  · ipureintro
    obtain ⟨a, _, _, _, _, _, _, _, _, _, _, m, mr, c⟩ := H13
    exact ⟨a, m, mr, c⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H16 H17
  ipureintro; exact H13

end helpers

section finalize
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- I-S. With no install in flight, the run ceiling can be changed to any upper
bound on the removal floor. The lower bound uses the cap named by the run pin. -/
private theorem run_ceiling (c : DataNU) (eqD : backend.Data → backend.Data → Prop)
    (L : GooseLocalGS GF) (γf : GName) (g : DataGB) (WLb : Nat → IProp GF)
    (n : Nat) (d : DA) (u u' : Nat) (rp : GName × Ino × Option Nat × GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataBodyB c eqD L γf g WLb n d (.run u rp) ⊢
      ∃ f : Nat, monoNatLbOwn rp.2.2.2 f ∗ ⌜f ≤ u⌝ ∗
        (⌜f ≤ u'⌝ -∗ dataBodyB c eqD L γf g WLb n d (.run u' rp)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [dataBodyB]
  iintro ⟨%hp, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl,
    %hr, #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hrest, Hsc, Hdbn, #Hnl, #Hpk, #Hps,
    Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  iunfold floorCeilB at Hfr
  icases Hfr with ⟨%f, Ha, #Hcap, %hf⟩
  obtain rfl := hr.2.2.2.2
  iexists f
  iframe Hcap
  isplitr; · ipureintro; exact hf
  iintro %hf'
  iframe Hsn Hfl
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, fun _ h => by cases h⟩
  iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
  iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hrest Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hroot
  isplitr; · ipureintro; exact hr
  iunfold floorCeilB
  iexists f
  iframe Ha Hcap
  ipureintro; exact hf'

/-- **Credit-free `Finalize` stage transition (below 2 → 2) on `DataBorn`** (over `cmtInvLastR` at any `(Hk, Pr)`):
opens `dataBN` (via `notCrashed`, timeless `dataRepB`) and `cmtN` (via `backend.cmtInvKc_updKB_open` with `bOpen γB q`
refuting `bStopped γB`, timeless `kbStageB`, framing `Last Dc` unchanged), verifies `n < 2` from
`preFinB_lt`, runs `kbStageB_finalize` (putting `token g.γpf` into `preFinB g.γpf g.γb 2`), and mints persistent
`monoNatLbOwn g.γb 2`. -/
theorem dataBorn.finalize_stage (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc : GName) (g : DataGB) (u : Nat)
    (rp : GName × Ino × Option Nat × GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Ino) (r : Option Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (q : Qp)
    (u' : Nat) (hu : u ≤ u' ∨ rp.2.2.2 = γc) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u rp) -∗
      cmtInvKc γB P W Pk i0 (kbStageB c γc g.γb r) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt Hk Pr -∗
      bOpen γB q -∗ token g.γpf -∗ notCrashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u' rp) ∗ bOpen γB q ∗
      notCrashed (hC := (atCtxD L).goose_crashGS) ∗ monoNatLbOwn g.γb 2 := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hci Ho Hpf0 Hnc
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, -, -⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
  · iexact Hbit
  icases run_ceiling c eqD L γf g WLb n d u u' rp $$ Hbody with ⟨%f, #Hfloor, %hf, Hbody⟩
  imod backend.cmtInvKc_updKB_open γB P W Pk i0 (kbStageB c γc g.γb r) (kbStageIC c g.γb)
      (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt Hk Pr q
      (⊤ \ ↑dataBN) hsubCmt
      iprop(monoNatAuthOwn g.γb (1 : Qp).half n ∗ token g.γpf ∗ monoNatLbOwn rp.2.2.2 f)
      iprop(monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ preFinB g.γpf g.γb 2 ∗ monoNatLbOwn g.γb 2 ∗ ⌜f ≤ u'⌝)
      (fun Dl Dn => by
        iintro HK ⟨Hbit, Hpf0, #Hfloor⟩
        iunfold kbStageB at HK
        icases HK with ⟨%n', Hbit', Hkb, %hpre, Hcap⟩
        ihave %hag := monoNatAuthOwn_agree g.γb _ _ n' n $$ Hbit' Hbit
        have hz : uint.nat (metaIdx Dl) = 0 := by
          rw [preCreateB_metaIdx (hpre (hag.2.symm ▸ hlt)).1]; rfl
        ihave %hf' : ⌜f ≤ u'⌝ $$ [Hcap]
        · rcases hu with hu | hu
          · ipureintro; exact Nat.le_trans hf hu
          isimp only [hu] at Hfloor
          ihave %hv := monoNatLbOwn_valid γc 1 (uint.nat (metaIdx Dl)) f $$ Hcap Hfloor
          ipureintro; omega
        ihave HK : kbStageB c γc g.γb r Dl Dn $$ [Hbit' Hkb Hcap]
        · iunfold kbStageB
          iexists n'
          iframe Hbit' Hkb Hcap
          ipureintro; exact hpre
        imod kbStageB_finalize c γc g.γb g.γpf r Dl Dn n (by omega) $$ Hbit HK Hpf0 with ⟨Hbit, HK, Hpf2⟩
        ihave #Hlb2 : monoNatLbOwn g.γb 2 $$ [Hbit]
        · iapply monoNatLbOwn_get g.γb (1 : Qp).half 2 $$ Hbit
        imodintro
        iframe HK Hbit Hpf2 Hlb2
        ipureintro; exact hf')
      $$ Hci Ho Hnc [Hbit Hpf0] with ⟨Ho, Hnc, Hbit, Hpf2, #Hlb2, %hf'⟩
  · iframe Hbit Hpf0 Hfloor
  ihave Hbody := Hbody $$ %hf'
  imod ghostVar_update_halves (BornPh.run u' rp) g.γv _ _ $$ Hv Hv2 with ⟨Hv, Hv2⟩
  imod Hclose $$ [Hw Hpv Hrow Hbit Hpf2 Hv2 Htr Hbody] with -
  · inext
    ileft
    iunfold dataRepB
    iexists d
    iframe Hw Hlr Hlp Hpv Hrow
    iexists 2
    iframe Hbit Hpf2
    iexists BornPh.run u' rp
    isimp only [BornPh.run, dataBodyB] at Hbody
    isimp only [BornPh.run, BornPh.inst] at Htr
    isimp only [BornPh.run, BornPh.inst, dataBodyB]
    iframe Hv2 Htr Hbody
  imodintro
  iframe Hv Ho Hnc Hlb2

/-- **`bootstrappedCluster.Finalize` on `DataBorn`** (the exact shape of `dataU.Finalize.spec` over `isDataStoreOB`,
`backendB`, `preFinB_U`, `finShotB_U`, and `finB`): runs `dataBorn.finalize_stage` (below 2 → 2, consuming `preFinB_U`
and minting `finShotB_U`) before calling `hFin` (`bootstrappedCluster.Finalize.specPr`'s first-start arm at
`Pr := fun _ => srvPr γr k0 γA.ph.ls` and `Hk`, discharging `rbUpdS` with `srvPr_rbUpdS_memBkts`). -/
theorem dataBorn.finalize_wp (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hFin : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedCluster.Finalize.specPr (GF := GF)) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
      (γd : GName) (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
    sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
    bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗
        isDataStoreOB c img eqD L γd ∗ backendB c img eqD p L γd bkl Lk Ir cfg false ∗ preFinB_U γd }}
      (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗
        isDataStoreOB c img eqD L γd ∗ finShotB_U γd ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ backendB c img eqD p L γd bkl Lk Ir cfg true) ∨
         ⌜err = GoInterface.nil⌝ ∗ backendB c img eqD p L γd bkl Lk Ir cfg true ∗
           ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ finB c p L γd bkl be Lk Ir cfg) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro U c' s bc sto bw γd bkl Lk Ir hsb hhw hmok hinit hid
  iintro %Φ ⟨#Hpkg, #Hzlg, Hc, Hs, Hw, Hcb, HO, HU, Hpf⟩ HΦ
  -- unpack `backendB … false` and `preFinB_U`, equate `(γf, g)`
  iunfold backendB at HU
  icases HU with ⟨%γf, %g, %x, %u, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #HDS, Hv, #Hx, #Hci, HC, Hr⟩
  iunfold preFinB_U at Hpf
  icases Hpf with ⟨%γf0, %g0, #Hbd0, %hgn0, Hpf0⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseB at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  -- bump `DataBorn`'s stage (below 2) → 2 via `wp_notCrashed_acc` (0 credits)
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hv
  imod dataBorn.finalize_stage c img eqD L γd γf x.2.2.2 g u x (walLbF (P := skelP) walOf γf)
      γB P0 W0 Pk0 x.2.1 x.2.2.1 gic0 gout0 x.1 Hk0 Pr0 1 0 (.inr rfl)
      $$ HDS Hv Hci Hopen Hpf0 Hnc with ⟨Hv, Hopen, Hnc, #Hlb2⟩
  imodintro
  iframe Hnc
  ihave #HS : finShotB_U γd $$ []
  · iunfold finShotB_U; iexists γf, g; iframe Hbd Hlb2; ipureintro; exact hgn
  -- unpack pre-Finalize backend rows and call `bootstrappedCluster.Finalize` at `Pr := srvPr γr k0 γA.ph.ls`
  iunfold backendRowsB at Hr
  icases Hr with ⟨%bk, %γA, %cil, %d, %D, %gic1, %gout1, %γt1, %γr, %k0, %Hk1, #Hbk, %hp, Hrows, Hck, Hhalf, Hnw⟩
  isimp only [Bool.false_eq_true, ite_false, ↓reduceIte] at Hnw
  icases Hnw with ⟨Hnk, Hwb⟩
  obtain ⟨hγB, hbe0, hsnap, hdat⟩ := hp
  subst hγB
  icases bootBackendRows_beB _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  obtain ⟨hbe, hm, hmr, hcl⟩ := hf
  ihave Hnk := newPostKM_bootLeft_joinB _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  subst hsb
  have h' := hFin cfg U c' s bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) p.N D (DFrac.own 1) (DFrac.own 1)
      DFrac.discard (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) (some x.2.1)
      (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1)
      (fun _ => ⟨hmok, hinit, hid⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true) hbe hm hmr hcl
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [Hc Hs Hw Hcb Hnk Hwb] as %err ⟨Hc, Hs, Hbk2, Hw, Hnew, Htoks, Herr⟩
  · iframe Hc Hs Hw Hcb Hnk Hwb
    iframe #
    iapply srvPr_rbUpdS_memBkts γr k0 γA.ph.ls (backend.rbData d.P D)
  icases bootNewPostIn_bootLeft_splitB _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ Hnew
    with ⟨Hnew, Hopen⟩
  -- rebuild `backendB … true`
  ihave HbB : backendB c img eqD p L γd sto.backend' Lk Ir cfg true $$ [Hv Hopen Hrows Hck Hhalf Hnew Htoks]
  · iunfold backendB
    iexists γf, g, x, 0, d.γB, d.be, P0, W0, Pk0, gic0, gout0, Hk0, Pr0
    isimp only [↓reduceIte]
    iframe Hbd HDS Hv Hx Hci
    isplitr; · ipureintro; exact hgn
    isplitl [Hopen]
    · iunfold bkCloseB
      iexists bk', P', W', Pk', Pr', be', t'
      iframe Hbk' HB' HSC' Hopen
      ipureintro; exact Hbe'
    iunfold backendRowsB
    iexists bk, γA, cil, d, D, gic1, gout1, γt1, γr, k0, Hk1
    iframe Hbk Hrows Hck Hhalf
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

/-- I-B, I-F. Split the successful born `Finalize` result before the server's boot commits.
The rows and the handover pieces agree on both the full backend names and the inode, and
the rows are for the actual pointer returned by `Finalize`. The server takes `bOpen` with
the rows and later uses the same open token at `dataBorn.backendHo_narrow`. -/
theorem dataBorn.serverRows (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl be : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isDataStoreOB c img eqD L γd ∗ backendB c img eqD p L γd bkl Lk Ir cfg true ∗ finB c p L γd bkl be Lk Ir cfg ⊢
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
        (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (γr : ReadNames) (k0 : Nat)
        (Hk : backend.Data → IProp GF) (gic gout γt : GName),
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRows cfg bk γA cil d p.cl (Lk := Lk)
          (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeft p.N) d.be
          (bootGo.withMemBkts D) (some x.2.1) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) x.2.1
          (kbStageB c x.2.2.2 g.γb x.2.2.1) (kbStageIC c g.γb)
          (fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))) gic gout γt Hk (srvPr γr k0 γA.ph.ls) ∗
        dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
        □ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (walLbF (P := skelP) walOf γf)) ∗
        isDataStoreOB c img eqD L γd ∗ bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗ Robust.dataPinK g.γK x ∗
        bkHandleHoU bkl d.γB ∗ monoNatLbOwn g.γb 2 ∗ runHBAt c L γf g.γb x d.γB := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨HO, HU, HF⟩
  iunfold backendB at HU
  icases HU with ⟨%γf, %g, %x, %u, %γB, %be0, %P, %W, %Pk, %gic, %gout, %Hk, %Pr,
    #Hbd, %hgn, #HDS, Hv, #Hx, #Hci, HC, Hr⟩
  iunfold finB at HF
  icases HF with ⟨HS, %bk0, #Hbk0, %hbe⟩
  iunfold finShotB_U at HS
  icases HS with ⟨%γf0, %g0, #Hbd0, %hgn0, #Hlb⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseB at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  iunfold backendRowsB at Hr
  icases Hr with ⟨%bk, %γA, %cil, %d, %D, %gic1, %gout1, %γt1, %γr, %k0, %Hk1, #Hbk, %hp, Hrows, Hck, Hhalf, Hnw⟩
  icombine Hbk Hbk0 gives %hbk
  have heq : bk = bk0 := hbk
  subst bk0
  icases bootBackendRows_beB _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  have hptr : d.be = be := go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 (hf.1.symm.trans hbe)).2
  obtain ⟨hγB, -, -, hdat⟩ := hp
  subst hγB
  iunfold isDataStoreOB at HO
  icases HO with ⟨%γf2, %g2, #Hbd2, %hgn2, -, #Hsi⟩
  ihave %heqf2 := bornPinD_agree γd γf γf2 $$ Hbd Hbd2
  subst heqf2
  isimp only [↓reduceIte] at Hv Hnw
  icases Hnw with ⟨Hnew, Htoks⟩
  ihave Hnk := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnew Htoks]
  · iframe Hnew Htoks
  ihave Hnk := newPostKM_bootLeft_joinB _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  iunfold bootBackendRows at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, ⟨#Hcmt, Hp⟩, H17⟩
  iexists bk, γA, cil, d, D, γf, g, x, γr, k0, Hk1, gic1, gout1, γt1
  isplitr; · ipureintro; exact ⟨hptr.symm, hdat⟩
  iframe Hbk Hnk Hcmt Hck Hhalf Hbd HDS Hv Hx Hlb
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hp H17]
  · iunfold bootBackendRows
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
  iunfold runHBAt
  iexists P, W, Pk, gic, gout, Hk, Pr
  iexact Hci

/-- I-B, I-F. Complete the handover after the boot commits, using precisely the observation
and the open token of `dataBorn_narrow`. No image observation is assumed at `Finalize`. -/
theorem dataBorn.backendHo_narrow (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γd γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName)
    (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γB : BNames) (q : Qp) (R : IProp GF)
    (hobs : ∀ Dl Dn : backend.Data,
      letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ⊢ kbStageB c x.2.2.2 g.γb x.2.2.1 Dl Dn -∗ R ={((⊤ \ ↑dataBN) \ ↑cmtN)}=∗
        kbStageB c x.2.2.2 g.γb x.2.2.1 Dl Dn ∗ R ∗
        srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗ Robust.dataPinK g.γK x ∗
        bkHandleHoU bkl γB ∗ monoNatLbOwn g.γb 2 ∗ runHBAt c L γf g.γb x γB) -∗
      bOpen γB q -∗ notCrashed (hC := (atCtxD L).goose_crashGS) -∗ R ={⊤}=∗
      backendHoB c img eqD L γd bkl Lk Ir cfg γB x.2.1 ∗
      bOpen γB q ∗ notCrashed (hC := (atCtxD L).goose_crashGS) ∗ R := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hbd, %hgn, #HDS, Hv, #Hx, Hbh, #Hlb, #Hrun⟩ Hopen Hnc HR
  ihave #Hrun' := Hrun
  iunfold runHBAt at Hrun'
  icases Hrun' with ⟨%P, %W, %Pk, %gic, %gout, %Hk, %Pr, #Hci⟩
  imod dataBorn_narrow c img eqD L γd γf x.2.2.2 g 0 x (walLbF (P := skelP) walOf γf)
    γB P W Pk x.2.1 x.2.2.1 gic gout x.1 Hk Pr q R hobs
    $$ HDS Hv Hlb Hci Hopen Hnc HR with ⟨Hv, Hopen, Hnc, HR, #Hcl⟩
  imodintro
  iframe Hopen Hnc HR
  iunfold backendHoB
  iexists γf, g, x
  iframe Hbd HDS Hv Hx Hbh Hcl Hrun
  isplitr; · ipureintro; exact hgn
  ipureintro; rfl

/-- **Compiled minimal end-to-end client of `FDB.openCertU` (`openCertB`) + `OpenSeed.wp_openSeed` +
`dataBorn.finalize_stage` + `dataBorn_narrow` (0 credits, masks exact, `Pr := openSeedPr`, `Last := srvFloorLast`)**:
consumes `(FDB …).isDataStoreUS γd` and `(FDB …).openCertU γd` (`openCertB`), binds `(γf, g)` via `bornPinD` / `gnAtB`,
runs `openCertB` at the actual open inputs to obtain `∃ Hk` with `hooksOk` and `liveStageR c g.γb … (Hk γB)`,
calls `OpenSeed.wp_openSeed` (seeding `Pr := openSeedPr γr k0 π0` and `Last := srvFloorLast π0.q`, at concrete cap
receipt `Out := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))`), and shows that the resulting `cmtInvKc` survives
both `dataBorn.finalize_stage` (below 2 → 2, framing `Last Dc`, 0 credits) and `dataBorn_narrow` (`2 → 3`, framing
`Last Dc`, 0 credits, minting `bootClosed g.γb`). -/
theorem openCertB_openSeed_finalize_narrow_client
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hOB : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      storage.OpenBackend.spec (GF := GF))
    (γd γc : GName) (r : Option Nat) (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (K : BNames → IProp GF)
    (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (D : backend.Data)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (u : Nat) (rp : GName × Ino × Option Nat × GName) (R : IProp GF)
    (hcfg : storage.dbOpensOk ∧ storage.openMmapOk cfg ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      cfg.DataDir'.length < 2 ^ 60)
    (hopen : ciKeys P ∧ storage.hooksParams P ∧ metaIs D π0.m0 ∧ bkImage.bkPreImage D ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (FDB c img eqD p L).isDataStoreUS γd -∗
      (FDB c img eqD p L).openCertU γd -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
      isCI ci γA.ci (srvCIP c.cl γA.reg γA.dn) -∗
      srvTermPos c.cl -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      srvRaftLogInv (GF := GF) γr.raft -∗
      srvRLogLb (GF := GF) γr.raft [] -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      □ (∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB)
        (fun v m => iprop(∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
          ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝))) -∗
      zapLoggerOk cfg.Logger' -∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') -∗
      ⌜EtcdVerifyOff (GF := GF)⌝ -∗
      monoNatAuthOwn π0.ls (1 : Qp).half 0 -∗
      srvLockQ π0.q π0.m0.1 -∗
      -- (D67 step 2c) with the client's half of the committed hook keys in and its law out
      (srvLockQ π0.q π0.m0.1 -∗ ∀ γB : BNames, hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ openSeedPk c.cl γA π0 P Ir Q γB ∗ K γB ∗ hkcLaw γB P W (openSeedPk c.cl γA π0 P Ir Q γB)) -∗
      (∀ (γf : GName) (g : DataGB), bornPinD γd γf -∗ ⌜gnAtB g γf⌝ -∗
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P (fun _ => W)
          (openSeedPk c.cl γA π0 P Ir Q)
          (openSeedMd c γc g.γb r (kbStageIC c g.γb)
            (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt)) -∗
      WP (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg))
            (Val #(storage.hooksIface bh))) {{ v,
        ∃ (γf : GName) (g : DataGB) (b : Loc) (γ : BNames) (i0 : Fs.Ino) (Hk : BNames → backend.Data → IProp GF),
          ⌜v = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗
          srvFloorLast π0.q D ∗
          newPostKM γ P (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q) K b D (some i0) (openSeedPr γr k0 π0) Hk ∗
          (ghostVar g.γv (1 : Qp).half (BornPh.run u rp) -∗
           bOpen γ 1 -∗ token g.γpf -∗
           notCrashed (hC := (atCtxD L).goose_crashGS) -∗ R -∗
           iprop(□ (∀ (Dl Dn : backend.Data),
              kbStageB c γc g.γb r Dl Dn -∗ R ={((⊤ \ ↑dataBN) \ ↑cmtN)}=∗
                kbStageB c γc g.γb r Dl Dn ∗ R ∗ srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn)) ={⊤}=∗
           ghostVar g.γv (1 : Qp).half (BornPh.run u rp) ∗ bOpen γ 1 ∗
           notCrashed (hC := (atCtxD L).goose_crashGS) ∗ R ∗
           monoNatLbOwn g.γb 2 ∗ bootClosed g.γb) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  letI := hT
  letI := hR
  obtain ⟨hP, hH, hm, hpreD, hraft, hpre, hai0, hc0⟩ := hopen
  simp only [FDB]
  iintro Hst #Hcert #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hainv #Hrlog #Hrlb #HQm #Hlk
    #Hzl Hg %Hvoff Hls HQ Hmk Hfile
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #HDS, -⟩
  iapply fupd_wp
  iunfold openCertB at Hcert
  ihave Hc1 := Hcert $$ %γf %g %cfg %P %W %γA %π0 %Lk %Ir %Q %bh %ci %lgh %γr %k0 %D
    Hpin [] [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hainv Hrlog Hrlb HQm Hlk
  · ipureintro; exact hg
  · ipureintro; exact ⟨hP, hH, hcfg.2.2.1, hcfg.2.2.2.1, hm, hpreD, hraft, hpre, hai0, hc0⟩
  imod Hc1 with ⟨%Hk, #Hhk, #Hlive⟩
  imodintro
  ihave Hfm := Hfile $$ %γf %g Hpin []
  · ipureintro; exact hg
  ihave Hwp := wp_openSeed hOB cfg (storage.hooksIface bh) c γc g.γb r (kbStageIC c g.γb)
      (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt
      γA π0 P hP W Ir Q K γr k0 Hk D hm hpreD hpre hc0 Qc Qo hcfg
      $$ Hp1 Hfm Hzl Hg [] Hhk Hlive Hrlb Hls HQ Hmk
  · ipureintro; exact Hvoff
  iapply wp_wand $$ Hwp
  iintro %v ⟨%b, %γ, %i0, %hv, #HLD, Hnew, #Hcmt⟩
  iexists γf, g, b, γ, i0, Hk
  iframe HLD Hnew
  isplitr; · ipureintro; exact hv
  iintro Hv Ho Hpf Hnc HR #Hobs
  imod dataBorn.finalize_stage c img eqD L γd γf γc g u rp (walLbF (P := skelP) walOf γf)
      γ P W (openSeedPk c.cl γA π0 P Ir Q γ) i0 r gic gout γt (Hk γ) (openSeedPr γr k0 π0 γ) 1 u (.inl (Nat.le_refl _))
      $$ HDS Hv Hcmt Ho Hpf Hnc with ⟨Hv, Ho, Hnc, #Hlb2⟩
  imod dataBorn_narrow c img eqD L γd γf γc g u rp (walLbF (P := skelP) walOf γf)
      γ P W (openSeedPk c.cl γA π0 P Ir Q γ) i0 r gic gout γt (Hk γ) (openSeedPr γr k0 π0 γ) 1
      iprop(R ∗ □ (∀ (Dl Dn : backend.Data),
        kbStageB c γc g.γb r Dl Dn -∗ R ={((⊤ \ ↑dataBN) \ ↑cmtN)}=∗
          kbStageB c γc g.γb r Dl Dn ∗ R ∗ srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn))
      (fun Dl Dn => by
        iintro HK ⟨HR, #Hobs⟩
        imod Hobs $$ %Dl %Dn HK HR with ⟨HK, HR, #Hil, #Hin⟩
        imodintro
        iframe HK HR Hobs Hil Hin)
      $$ HDS Hv Hlb2 Hcmt Ho Hnc [HR] with ⟨Hv, Ho, Hnc, ⟨HR, -⟩, #Hcl⟩
  · iframe HR Hobs
  imodintro
  iframe Hv Ho Hnc HR Hlb2 Hcl

end finalize

end Skel
end etcd_dist
end EtcdGrove
end Perennial
