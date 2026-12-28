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

private theorem bootBackendRows_beB (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF) (Hp : IProp GF) (rd : Bool := false) :
    bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp) (rd := rd) ⊢
      ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
      bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp) (rd := rd) := by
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

/-- I-B, I-F. Split the successful born `Finalize` result before the server's boot commits.
The rows and the handover pieces agree on both the full backend names and the inode, and
the rows are for the actual pointer returned by `Finalize`. The server takes `bOpen` with
the rows and later uses the same open token at `dataBorn.backendHo_narrow`. -/
theorem dataBorn.serverRows (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl be : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    isDataStoreOB c img eqD L γd WLb ∗ backendB c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb ∗ finB c p L γd bkl be Lk Ir cfg ⊢
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
        (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName)
        (Hk : backend.Data → IProp GF) (gic gout γt : GName),
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRows cfg bk γA cil d p.cl (Lk := Lk) (rd := true)
          (Hp := iprop(∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeft p.N) d.be
          (bootGo.withMemBkts D) (some x.2.1) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
        cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB)))
          (kbStageB c x.2.2.2 g.γb x.2.2.1) (kbStageIC c g.γb)
          (fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))) gic gout γt Hk (srvPr γr k0 γA.ph.ls) ∗
        dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
        □ snapDirInvL (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb γf)) ∗
        isDataStoreOB c img eqD L γd WLb ∗ bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗ Robust.dataPinK g.γK (runOpenKeyB x) ∗
        bkHandleHoU bkl d.γB ∗ monoNatLbOwn g.γb 2 ∗ runHBAt c L γf g.γb x d.γB := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨HO, HU, HF⟩
  iunfold backendB at HU
  icases HU with ⟨%γf, %g, %x, %γB, %be0, %P, %W, %Pk, %gic, %gout, %Hk, %Pr,
    #Hbd, %hgn, #HDS, Hv, #Hx, #Hci, #Htg, HC, Hr⟩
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
  icases Hr with ⟨%bk, %γA, %cil, %d, %D, %gic1, %gout1, %γt1, %Hk1, #Hbk, %hp, Hrows, Hck, Hhalf, Hnw⟩
  icombine Hbk Hbk0 gives %hbk
  have heq : bk = bk0 := hbk
  subst bk0
  icases bootBackendRows_beB _ _ _ _ _ _ _ _ _ $$ Hrows with ⟨%hf, Hrows⟩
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
  ihave Hnk := newPostKM_bootLeft_joinB _ _ _ _ _ _ _ _ (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk1) $$ [Hnk Hopen]
  · iframe Hnk Hopen
  iunfold bootBackendRows at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, ⟨#Hcmt, Hp⟩, H17⟩
  iexists bk, γA, cil, d, D, γf, g, x, Hk1, gic1, gout1, γt1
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
  iframe Hci Htg

end finalize

end Skel
end etcd_dist
end EtcdGrove
end Perennial
