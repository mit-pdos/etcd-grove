/- Lean-first (no Rocq counterpart).

**Milestone 1, `Finalize`'s data-store part (the data store's `dataU.Finalize.spec`; etcd-grove-d4 hSC, 2026-12-11).**
`c.Finalize(cfg, s)` at a first start (`bootstrap.go:584-599` at the fork `ffcd2bf6e`: `SetID`, `SetBackend(
NewMembershipBackend(…, s.backend.be))`, whose `MustCreateBackendBuckets` commits the membership buckets at consistent
index 0, then `ValidateMaxLearnerConfig`), at the realization `FDU` (`DataU.lean`), over
`bootstrappedCluster.Finalize.spec`'s first-start arm: `backendU … false`'s rows (the constructor's post over the open's
data and `Finalize`'s write-back token) with the open token from `bkCloseU` (reassembling `bootLeft N`) go to the call;
its post (the buckets created, `bootNewPostIn … (bootGo.withMemBkts D)`, the members buckets' claim tokens) becomes the
rows at stage `true`, which go to `finU` on success and are dropped on the error arm (Go closes the backend,
`bootstrap.go:126-128`); `Finalize`'s stage `γfin` is set (both halves: `isDataStoreO`'s and `backendU`'s) on both arms,
so `backendU … true` holds only the `Close` pieces. The store's abstract state does not move (S2: the commit moves only
the payload, a boot stage at consistent index 0).

Proof tier: a theorem over its callee's spec. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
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

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- `newPostKM` with the leftover `bootLeftW N` and the open token is `newPostKM` at `bootLeft N`. -/
theorem newPostKM_bootLeft_join (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino) :
    newPostKM γ P W Pk (bootLeftW N) b D t ∗ bOpen γ 1 ⊢ newPostKM γ P W Pk (bootLeft N) b D t := by
  unfold newPostKM
  iintro ⟨⟨H1, H2, HK, Hr⟩, Ho⟩
  iframe H1 H2 Hr
  iunfold bootLeft
  iunfold bootLeftW at HK
  iframe HK Ho

/-- `bootNewPostIn` at `bootLeft N` gives the open token apart, the leftover `bootLeftW N`. -/
theorem bootNewPostIn_bootLeft_split (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino) :
    bootNewPostIn γ P W Pk (bootLeft N) b D t ⊢ bootNewPostIn γ P W Pk (bootLeftW N) b D t ∗ bOpen γ 1 := by
  unfold bootNewPostIn
  iintro ⟨H1, H2, HK, Hr⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hw, Ho⟩
  iframe H1 H2 Hr Ho
  iunfold bootLeftW
  iexact Hw

/-- `bootBackendRows`' facts `Finalize` needs (`%Hbe`: the record's backend and the membership buckets' indices). -/
theorem bootBackendRows_be (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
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

/-- Two quarters of a ghost variable at one value are its half. -/
theorem ghostVar_quarters_half (γ : GName) (a : Bool × Option (GName × GName)) :
    ghostVar (GF := GF) γ (1 : Qp).half.half a ∗ ghostVar γ (1 : Qp).half.half a ⊢ ghostVar γ (1 : Qp).half a := by
  conv => rhs; rw [← Qp.half_add_half (1 : Qp).half]
  iintro ⟨H1, H2⟩
  iframe H1
  iexact H2

/-- A ghost variable's half as two quarters. -/
theorem ghostVar_half_quarters (γ : GName) (a : Bool × Option (GName × GName)) :
    ghostVar (GF := GF) γ (1 : Qp).half a ⊢ ghostVar γ (1 : Qp).half.half a ∗ ghostVar γ (1 : Qp).half.half a := by
  conv => lhs; rw [← Qp.half_add_half (1 : Qp).half]
  iintro H
  iapply ghostVar_split
  iexact H

/-- The open backend's rows after `Finalize` (`bootstrappedCluster.Finalize.spec`'s post: the buckets created, the
members buckets' claim tokens) with the rest of `backendRowsU … false` (at the stage set) are `finU`. -/
theorem dataU.finalize_rows (p : BackendPU GF) (γd : GName) (bkl : Loc) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (g : DataGU) (i0 : Ino)
    (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
    (Qo0 Qs0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hg : gnAt g γd) (hsnap : bk.snapshot' = null) (hdat : bootBackendData γA d D) :
    bkl ↦□ bk ∗
    bootBackendRows cfg bk γA cil d p.cl (Lk := Lk)
      (Hp := iprop(storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) cfg.UnsafeNoFsync'
        (bootQoS bk.beExist' Qo0 Qs0) i0 (mfU g) ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ dataHalfKA cfg.DataDir' ∗
    ghostVar g.γfin ((1 : Qp).half.half) (true, some (bOpenNames d.γB)) ∗
    bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be
      (bootGo.withMemBkts D) ((mfU (GF := GF) g).at i0).tagOf ∗
    backend.rbClaimToks d.γB d.P membership.memberBkts ⊢
    finU p γd bkl d.be Lk Ir cfg := by
  iintro ⟨#Hbk, Hrows, Hck, Hrm, Hhalf, Hfin2, Hnew, Htoks⟩
  iunfold finU
  iexists g, i0, d.γB
  isplitr
  · ipureintro; exact hg
  iunfold backendRowsU
  iexists bk, γA, cil, d, D, Qo0, Qs0
  iframe Hbk Hrows Hck Hrm Hhalf Hfin2
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hsnap, hdat⟩
  isimp only [ite_true, ↓reduceIte]
  iframe Hnew Htoks

/-- **`Finalize`'s pre, from the store's handles** (`isDataStoreO ∗ backendU … false`): `Finalize`'s stage set (all
three parts of `γfin`), and the callee's pre (`newPostKM` at `bootLeft`, with the open token from `bkCloseU`, and the
write-back token, with the record's facts), and what makes the post: `isDataStoreO` (stage set), `backendU … true`
once the open token is back, and `finU` once the callee's rows are. -/
theorem dataU.finalize_pre (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF) (γd : GName)
    (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    isDataStoreO c img γd ∗ backendU c img p γd bkl Lk Ir cfg false ⊢ |==>
    ∃ (g : DataGU) (i0 : Ino) (bk : bootstrappedBackend) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data),
      ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
      bkl ↦□ bk ∗
      backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeft p.N) d.be D
        ((mfU (GF := GF) g).at i0).tagOf ∗
      backend.wbTok d.γB ∗
      isDataStoreO c img γd ∗
      (bOpen d.γB 1 -∗ backendU c img p γd bkl Lk Ir cfg true) ∗
      (bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be
          (bootGo.withMemBkts D) ((mfU (GF := GF) g).at i0).tagOf ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts -∗ finU p γd bkl d.be Lk Ir cfg) := by
  iintro ⟨HO, HU⟩
  iunfold backendU at HU
  icases HU with ⟨%g, %J, %i0, %γB, %be0, %hg, #Hst, Hv, #Hk, HC, Hfin, Hr⟩
  isimp only [Bool.false_eq_true, ite_false, ↓reduceIte] at Hr
  iunfold backendRowsU at Hr
  icases Hr with ⟨%bk, %γA, %cil, %d, %D, %Qo0, %Qs0, #Hbk, %hp, Hrows, Hck, Hrm, Hhalf, Hfin2, Hnw⟩
  isimp only [Bool.false_eq_true, ite_false, ↓reduceIte] at Hnw
  icases Hnw with ⟨Hnk, Hwb⟩
  obtain ⟨hγB, hbe0, hsnap, hdat⟩ := hp
  icases bootBackendRows_be _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hbe, Hrows⟩
  iunfold bkCloseU at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  subst hγB
  ihave Hnk := newPostKM_bootLeft_join _ _ _ _ _ _ _ _ $$ [Hnk Hopen]
  · iframe Hnk Hopen
  iunfold isDataStoreO at HO
  icases HO with ⟨%g', %hg', #Hst', Hcode⟩
  have hgg := gnAt_agree hg hg'
  subst hgg
  iunfold dataCodePostU at Hcode
  icases Hcode with ⟨%i0', %b, %o, #Hk', Hfc, #Hsi⟩
  -- `Finalize`'s stage set: backendU's and the rows' quarters with code's half
  ihave Hfin := ghostVar_quarters_half g.γfin _ $$ [Hfin Hfin2]
  · iframe Hfin Hfin2
  imod ghostVar_update_halves (true, some (bOpenNames d.γB)) g.γfin _ _ $$ Hfin Hfc with ⟨Hfin, Hfc⟩
  icases ghostVar_half_quarters g.γfin _ $$ Hfin with ⟨Hfin, Hfin2⟩
  imodintro
  iexists g, i0, bk, γA, d, D
  isplitr
  · ipureintro; exact hbe
  iframe Hbk Hnk Hwb
  isplitl [Hfc]
  · iunfold isDataStoreO
    iexists g
    iframe Hst'
    isplitr
    · ipureintro; exact hg
    iunfold dataCodePostU
    iexists i0', true, some (bOpenNames d.γB)
    iframe Hk' Hfc Hsi
  -- `backendU … true`: the view, `γk`, the `Close` pieces back, backendU's quarter of the stage set
  isplitl [Hv Hfin]
  · iintro Hopen
    iunfold backendU
    iexists g, J, i0, d.γB, d.be
    iframe Hst Hv Hk Hfin
    isplitr
    · ipureintro; exact hg
    isplitl [Hopen]
    · iunfold bkCloseU
      iexists bk', P', W', Pk', be', t'
      iframe Hbk' HB' HSC' Hopen
      ipureintro; exact Hbe'
    isimp only [ite_true, ↓reduceIte]
    iempintro
  iintro ⟨Hnew, Htoks⟩
  iapply dataU.finalize_rows p γd bkl Lk Ir cfg g i0 bk γA cil d D Qo0 Qs0 hg hsnap hdat
  iframe Hbk Hrows Hck Hrm Hhalf Hfin2 Hnew Htoks

/-- **`Finalize`'s data-store part over the store's predicates** (`dataU.Finalize.spec` with `FDU`'s fields), at any
`HeapGS`, over `bootstrappedCluster.Finalize.spec`'s first-start arm. (D3-16) It shoots `Finalize`'s one-shot
(`preFinU` to `finShotU`) before the call, so every commit of `MustCreateBackendBuckets`'s buckets
(`schema/membership.go:171-178`, the first write beyond the meta bucket, `bootstrap.go:126`) comes after the shot. -/
theorem dataU.finalize_wp (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hFin : bootstrappedCluster.Finalize.spec (GF := GF)) :
  ∀ (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (_γr : ReadNames) (_k0 : Nat) (Ir : backend.BNames → IProp GF),
  sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
  bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗ isDataStoreO c img γd ∗
      backendU c img p γd bkl Lk Ir cfg false ∗ preFinU γd }}
    (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ isDataStoreO c img γd ∗ finShotU γd ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ backendU c img p γd bkl Lk Ir cfg true) ∨
       ⌜err = GoInterface.nil⌝ ∗ backendU c img p γd bkl Lk Ir cfg true ∗
         ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ finU p γd bkl be Lk Ir cfg) }} := by
  intro U c' s bc sto bw γd bkl Lk _ _ Ir hsb hhw hmok hinit hid
  iintro %Φ ⟨#Hpkg, #Hzlg, Hc, Hs, Hw, Hcb, HO, HU, Hpf⟩ HΦ
  -- (D3-16) shoot `Finalize`'s one-shot first
  iunfold preFinU at Hpf
  icases Hpf with ⟨%g0, %hg0, Hpf⟩
  imod preFinG_shoot g0.γpf $$ Hpf with #Hshot
  ihave #HS : finShotU γd $$ []
  · iunfold finShotU; iexists g0; iframe Hshot; ipureintro; exact hg0
  ihave Hpre := dataU.finalize_pre c img p γd bkl Lk Ir cfg $$ [HO HU]
  · iframe HO HU
  imod Hpre with ⟨%g, %i0, %bk, %γA, %d, %D, %hf, #Hbk, Hnk, Hwb, HO, HbU, Hfu⟩
  obtain ⟨hbe, hm, hmr, hcl⟩ := hf
  subst hsb
  have h' := hFin cfg U c' s bc sto bk bw d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) p.N D (DFrac.own 1) (DFrac.own 1)
      DFrac.discard (DFrac.own 1) (W64 0) (W64 0) ∅ (fun _ => none) ((mfU (GF := GF) g).at i0).tagOf
      (fun _ => ⟨hmok, hinit, hid⟩) (fun ht => absurd (hhw.symm.trans ht) Bool.false_ne_true) hbe hm hmr hcl
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [Hc Hs Hw Hcb Hnk Hwb] as %err ⟨Hc, Hs, Hbk2, Hw, Hnew, Htoks, Herr⟩
  · iframe Hc Hs Hw Hcb Hnk Hwb
    iframe #
  icases bootNewPostIn_bootLeft_split _ _ _ _ _ _ _ _ $$ Hnew with ⟨Hnew, Hopen⟩
  ihave HbU := HbU $$ Hopen
  iapply HΦ
  iframe Hc Hs Hw HO HS
  icases Herr with (%Herr | ⟨%Herr, Hdone⟩)
  · ileft
    iframe HbU
    ipureintro; exact Herr
  iright
  isplitr
  · ipureintro; exact Herr
  iframe HbU
  iexists d.be
  iframe Hdone
  iapply Hfu
  iframe Hnew Htoks


end lemmas

section fin
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`dataU.Finalize.spec` at the realization `FDU`**, over `bootstrappedCluster.Finalize.spec`'s first-start arm
(`dataU.finalize_wp` at `FDU`'s instance). -/
theorem dataU.Finalize_holds (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64)
    (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    bootstrappedCluster.Finalize.spec (GF := GF) → dataU.Finalize.spec (FDU c imgF p lim L) cfg :=
  fun hFin => dataU.finalize_wp (hG := ⟨G, Robust.atCtxD L⟩) c (imgF L) p cfg hFin

end fin

end Skel
end etcd_dist
end EtcdGrove
end Perennial
