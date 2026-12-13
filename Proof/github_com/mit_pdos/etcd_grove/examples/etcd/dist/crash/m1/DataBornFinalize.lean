/- Lean-first (no Rocq counterpart).

**`Finalize`'s data-store part on `DataBorn` (`dataU.Finalize.spec`)** (X04 hole #9 / Step 2 of switching
`X04.member` from `FDU` to `DataBorn` + `RestDBw`; I-B, I-F, I-L).

`c.Finalize(cfg, s)` at a first start (`bootstrap.go:584-599`):
* `dataBorn.finalize_stage`: before calling Go's `Finalize`, bumps `DataBorn`'s two-share stage counter `g.γb` from
  `1 → 2` (`kbStageB_finalize`), consuming `preFinB_U`'s `token g.γpf` into `preFinB g.γpf g.γb 2` and minting
  persistent `finShotB_U` (`monoNatLbOwn g.γb 2`). Zero later credits: `wp_notCrashed_acc` gives `notCrashed` to
  open `dataBN` (timeless `dataRepB`) and `cmtN` (with `bOpen γB 1` refuting `bStopped γB`, timeless `kbStageB`).
* `dataBorn.finalize_wp`: applies `bootstrappedCluster.Finalize.spec`'s first-start arm at crash tag `some i0`,
  returning `isDataStoreOB`, `finShotB_U`, `backendB … true` on both arms, and `bootClusterDone ∗ finB` on `err = nil`.

Proof tier: a theorem over its callee's spec (imports Defs-tier modules and callee Spec only). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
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
    (D : backend.Data) (t : Option Ino) :
    newPostKM γ P W Pk (bootLeftW N) b D t ∗ bOpen γ 1 ⊢ newPostKM γ P W Pk (bootLeft N) b D t := by
  unfold newPostKM
  iintro ⟨⟨H1, H2, HK, Hr⟩, Ho⟩
  iframe H1 H2 Hr
  iunfold bootLeft
  iunfold bootLeftW at HK
  iframe HK Ho

private theorem bootNewPostIn_bootLeft_splitB (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino) :
    bootNewPostIn γ P W Pk (bootLeft N) b D t ⊢ bootNewPostIn γ P W Pk (bootLeftW N) b D t ∗ bOpen γ 1 := by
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

/-- **Credit-free `Finalize` stage transition (`1 → 2`) on `DataBorn`**: opens `dataBN` (via `notCrashed`, timeless
`dataRepB`) and `cmtN` (via `notCrashed` + `bOpen γB q`, timeless `kbStageB`), verifies `n = 1` from `bootOpened` and
`preFinB_lt`, runs `kbStageB_finalize` (putting `token g.γpf` into `preFinB g.γpf g.γb 2`), and mints persistent
`monoNatLbOwn g.γb 2`. -/
theorem dataBorn.finalize_stage (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc : GName) (g : DataGB) (u : Nat)
    (rp : GName × Ino × Option Nat × GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Ino) (r : Option Nat)
    (Out : backend.Data → IProp GF) (gic gout γt : GName) (q : Qp) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u rp) -∗
      bootOpened g.γb -∗
      cmtInvKc γB P W Pk i0 (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γt -∗
      bOpen γB q -∗ token g.γpf -∗ notCrashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u rp) ∗ bOpen γB q ∗
      notCrashed (hC := (atCtxD L).goose_crashGS) ∗ monoNatLbOwn g.γb 2 := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hop #Hci Ho Hpf0 Hnc
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, -, -⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
  · iexact Hbit
  iunfold bootOpened at Hop
  ihave %hge := monoNatLbOwn_valid g.γb _ n 1 $$ Hbit Hop
  obtain rfl : n = 1 := by omega
  imod cmtInvKc_upd_KB_open γB P W Pk i0 (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γt q
      (⊤ \ ↑dataBN) hsubCmt
      iprop(monoNatAuthOwn g.γb (1 : Qp).half 1 ∗ token g.γpf)
      iprop(monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ preFinB g.γpf g.γb 2 ∗ monoNatLbOwn g.γb 2)
      (fun Dl Dn => by
        iintro HK ⟨Hbit, Hpf0⟩
        imod kbStageB_finalize c γc g.γb g.γpf r Dl Dn $$ Hbit HK Hpf0 with ⟨Hbit, HK, Hpf2⟩
        ihave #Hlb2 : monoNatLbOwn g.γb 2 $$ [Hbit]
        · iapply monoNatLbOwn_get g.γb (1 : Qp).half 2 $$ Hbit
        imodintro
        iframe HK Hbit Hpf2 Hlb2)
      $$ Hci Ho Hnc [Hbit Hpf0] with ⟨Ho, Hnc, Hbit, Hpf2, #Hlb2⟩
  · iframe Hbit Hpf0
  imod Hclose $$ [Hw Hrow Hbit Hpf2 Hv2 Htr Hbody] with -
  · inext
    ileft
    iunfold dataRepB
    iexists d
    iframe Hw Hlr Hlp Hrow
    iexists 2
    iframe Hbit Hpf2
    iexists BornPh.run u rp
    isimp only [dataBodyB] at Hbody
    isimp only [dataBodyB]
    iframe Hv2 Htr Hbody
  imodintro
  iframe Hv Ho Hnc Hlb2

/-- **`bootstrappedCluster.Finalize` on `DataBorn`** (the exact shape of `dataU.Finalize.spec` over `isDataStoreOB`,
`backendB`, `preFinB_U`, `finShotB_U`, and `finB`): runs `dataBorn.finalize_stage` (`1 → 2`, consuming `preFinB_U`
and minting `finShotB_U`) before calling `hFin` (`bootstrappedCluster.Finalize.spec`'s first-start arm). -/
theorem dataBorn.finalize_wp (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hFin : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedCluster.Finalize.spec (GF := GF)) :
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
  icases HU with ⟨%γf, %g, %x, %u, %γB, %be0, %P0, %W0, %Pk0, %Out0, %gic0, %gout0,
    #Hbd, %hgn, #HDS, Hv, #Hx, #Hop, #Hci, HC, Hr⟩
  iunfold preFinB_U at Hpf
  icases Hpf with ⟨%γf0, %g0, #Hbd0, %hgn0, Hpf0⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseU at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  -- bump `DataBorn`'s stage 1 → 2 via `wp_notCrashed_acc` (0 credits)
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod dataBorn.finalize_stage c img eqD L γd γf x.2.2.2 g u x (walLbF (P := skelP) walOf γf)
      γB P0 W0 Pk0 x.2.1 x.2.2.1 Out0 gic0 gout0 x.1 1
      $$ HDS Hv Hop Hci Hopen Hpf0 Hnc with ⟨Hv, Hopen, Hnc, #Hlb2⟩
  imodintro
  iframe Hnc
  ihave #HS : finShotB_U γd $$ []
  · iunfold finShotB_U; iexists γf, g; iframe Hbd Hlb2; ipureintro; exact hgn
  -- unpack pre-Finalize backend rows and call `bootstrappedCluster.Finalize`
  isimp only [Bool.false_eq_true, ite_false, ↓reduceIte] at Hr
  iunfold backendRowsB at Hr
  icases Hr with ⟨%bk, %γA, %cil, %d, %D, %Out1, %gic1, %gout1, %γt1, #Hbk, %hp, Hrows, Hck, Hhalf, Hnw⟩
  isimp only [Bool.false_eq_true, ite_false, ↓reduceIte] at Hnw
  icases Hnw with ⟨Hnk, Hwb⟩
  obtain ⟨hγB, hbe0, hsnap, hdat⟩ := hp
  subst hγB
  icases bootBackendRows_beB _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
  obtain ⟨hbe, hm, hmr, hcl⟩ := hf
  ihave Hnk := newPostKM_bootLeft_joinB _ _ _ _ _ _ _ _ $$ [Hnk Hopen]
  · iframe Hnk Hopen
  subst hsb
  have h' := hFin cfg U c' s bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) p.N D (DFrac.own 1) (DFrac.own 1)
      DFrac.discard (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) (some x.2.1)
      (fun _ => ⟨hmok, hinit, hid⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true) hbe hm hmr hcl
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [Hc Hs Hw Hcb Hnk Hwb] as %err ⟨Hc, Hs, Hbk2, Hw, Hnew, Htoks, Herr⟩
  · iframe Hc Hs Hw Hcb Hnk Hwb
    iframe #
  icases bootNewPostIn_bootLeft_splitB _ _ _ _ _ _ _ _ $$ Hnew with ⟨Hnew, Hopen⟩
  -- rebuild `backendB … true`
  ihave HbB : backendB c img eqD p L γd sto.backend' Lk Ir cfg true $$ [Hv Hopen]
  · iunfold backendB
    iexists γf, g, x, u, d.γB, d.be, P0, W0, Pk0, Out0, gic0, gout0
    iframe Hbd HDS Hv Hx Hop Hci
    isplitr; · ipureintro; exact hgn
    isplitl [Hopen]
    · iunfold bkCloseU
      iexists bk', P', W', Pk', be', t'
      iframe Hbk' HB' HSC' Hopen
      ipureintro; exact Hbe'
    isimp only [ite_true, ↓reduceIte]
    iempintro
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
  iexists γf, x.2.2.2, g, x.2.1, x.2.2.1, d.γB
  iframe Hbd
  isplitr; · ipureintro; exact hgn
  iunfold backendRowsB
  iexists bk, γA, cil, d, D, Out1, gic1, gout1, γt1
  iframe Hbk Hrows Hck Hhalf
  isplitr; · ipureintro; exact ⟨rfl, rfl, hsnap, hdat⟩
  isimp only [ite_true, ↓reduceIte]
  iframe Hnew Htoks

end finalize

end Skel
end etcd_dist
end EtcdGrove
end Perennial
