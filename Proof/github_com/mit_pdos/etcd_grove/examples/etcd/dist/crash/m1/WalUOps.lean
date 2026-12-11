/- Lean-first (no Rocq counterpart).

**The unborn WAL store's operations** (milestone 1, rows C2-C5 of `notes/crash-dev/obligations.md`; d4 hSC, 2026-12-11):
`wal.Exist`, `wal.Unsaved`, `wal.Discard`, `wal.Create` at the store of `WalU.lean` (`isWalStoreU`, `walSeenU`), from the
WAL package's specs (`Spec/go_etcd_io/etcd/server/v3/storage/wal/{Exist,Unsaved,Discard,Create}.lean`, hypotheses here;
the linking module passes their `wp_proof`s). Each is stated over the store's own predicates at the member's WAL
directory (`cfg.DedicatedWALDir' = ℓ.dir`), the shape of the skeleton's `walU.*.spec` (`skel/Specs/BootOps.lean`).

Defs tier: every callee spec is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Discard
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Create

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs
open Perennial.EtcdGrove.Robust (WalAbs)

/-- The store's invariant is in the WAL's update mask. -/
theorem walStoreUN_sub_walAuMask : (↑walStoreUN : CoPset) ⊆ WalFs.walAuMask := by
  have h1 : (↑walStoreUN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑walStoreUN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑walStoreUN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩

theorem nameOk_wal : NameOk go!"wal" := by unfold NameOk; decide

section view
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The view of a store not handed** (`Exist`'s and `Unsaved`'s updates): the directory at the pinned incarnation
`i` holds `o`, present as pinned (`p`), blank, clean when present; the representation back from the same view. -/
theorem walRunRep_view (a : WalA GF) (i : Nat) (p : Bool) (w : WalAbs) :
    walRunRep a i p false w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗
        ⌜o.isSome = p ∧ ∀ d, o = some d → walNoSaveD d⌝ ∗ (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i) ∗
        (WalFs.walDirIsI a.dir i o -∗ walRunRep a i p false w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRunRep]
    iintro ⟨%o, Hd, %ho, #Hcl⟩
    iexists o
    iframe Hd Hcl
    isplitr
    · ipureintro; exact ⟨ho.2, ho.1⟩
    iintro Hd
    iexists o
    iframe Hd Hcl
    ipureintro; exact ho
  · simp only [walRunRep]
    iintro ⟨%hm, (⟨%d, Hd, #Hcl, #Hn, %hd⟩ | ⟨%hc, -⟩)⟩
    rotate_left
    · cases hc
    iexists some d
    iunfold WalFs.walDiskAtI at Hd
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hm.2 ▸ rfl, fun d' h => by cases h; exact hd.1⟩
    isplitr
    · iright; iexact Hcl
    iintro Hd
    isplitr
    · ipureintro; exact hm
    ileft
    iexists d
    iunfold WalFs.walDiskAtI
    iframe Hd Hcl Hn
    ipureintro; exact hd
  · simp only [walRunRep]
    iintro H; iexfalso; iexact H

end view

/-! ## `Exist` (C2) -/

section exist
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`wal.Exist(cfg.WALDir())` at the store** (C2; I-F; `bootstrap.go:75`, `wal/util.go` Exist): a read at the pinned
incarnation; `true` means a WAL is there (F3: with no file-system error, `Exist` answers `false` on no WAL), so the pin
says present and the store is `walSeenU`. -/
theorem walU_exist
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ isWalStoreU ℓ γw }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; (⌜b = false⌝ ∗ isWalStoreU ℓ γw) ∨ (⌜b = true⌝ ∗ walSeenU ℓ γw) }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold isWalStoreU at Hst
  icases Hst with ⟨%v, Hat, Hhd, Hk⟩
  obtain ⟨i, p⟩ := v
  iunfold walStoreAt at Hat
  icases Hat with ⟨%a, %hp, #Hsi, #Hai, Hak, Hpin⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  ihave Hau : iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI ℓ.dir i o }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI ℓ.dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
          iprop(ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half (i, p) ∗
            ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half false ∗ ⌜o.isSome = p⌝) }>)
      $$ [Hpin Hhd]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    iunfold storeInv at Hsi
    imod inv_acc walStoreUN_sub_walAuMask $$ Hsi with ⟨Hi, Hclose⟩
    imod Hi with (Hb | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    iunfold storeBody at Hb
    icases Hb with ⟨Hb, Hl⟩
    iunfold storeCore at Hb
    icases Hb with ⟨%w, %i', %p', %c, Hw, Hrep, Hct, Hs, Hc, %hc⟩
    icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hc with %he
    subst he
    rw [← hdir]
    icases walRunRep_view a i p w $$ Hrep with ⟨%o, Hd, %ho, #Hcl, Hback⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro Hmc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists o
    iframe Hd
    isplit
    · iintro Hd
      imod Hmc with -
      ihave Hrep := Hback $$ Hd
      imod Hclose $$ [Hw Hrep Hct Hs Hc Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists w, i, p, false
          iframe Hw Hrep Hct Hs Hc
          ipureintro; exact hc
        · iexact Hl
      imodintro
      iframe Hnc Hpin Hhd
    · iintro Hd
      imod Hmc with -
      ihave Hrep := Hback $$ Hd
      imod Hclose $$ [Hw Hrep Hct Hs Hc Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists w, i, p, false
          iframe Hw Hrep Hct Hs Hc
          ipureintro; exact hc
        · iexact Hl
      imodintro
      iframe Hnc Hpin Hhd
      ipureintro; exact ho.1
  have hia' : WalFs.InArea a.r ℓ.dir go!"wal" := hdir ▸ hia
  wp_apply (hEx a.R a.jr a.r ℓ.dir go!"wal" (1 : Qp)
      (fun o => iprop(ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half (i, p) ∗
        ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half false ∗ ⌜o.isSome = p⌝)) i hia' nameOk_wal)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %o, ⟨Hpin, Hhd, %ho⟩, %hb, %hnb⟩
  · iframe; iframe #
  iapply HΦ
  cases b with
  | false =>
    ileft
    isplitr
    · ipureintro; rfl
    iunfold isWalStoreU
    iexists (i, p)
    iframe Hhd Hk
    iunfold walStoreAt
    iexists a
    iframe Hsi Hai Hpin
    isplitr
    · ipureintro; exact hp
    iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨hdir, hia, hca, hsp⟩
  | true =>
    have hfe : Fs.FsNoErrAt ℓ.dir := by
      have hf := a.fits
      rw [hdir] at hf
      exact ⟨Fs.FsNoErr.on hp.2, ⟨by have := hf.1; omega, hf.2⟩⟩
    have hpt : p = true := by
      rw [← ho]
      cases o with
      | none => exact absurd (hnb rfl hfe) (by decide)
      | some _ => rfl
    subst hpt
    iright
    isplitr
    · ipureintro; rfl
    iunfold walSeenU
    iexists i
    iframe Hhd Hk
    iunfold walStoreAt
    iexists a
    iframe Hsi Hai Hpin
    isplitr
    · ipureintro; exact hp
    iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨hdir, hia, hca, hsp⟩

end exist

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
