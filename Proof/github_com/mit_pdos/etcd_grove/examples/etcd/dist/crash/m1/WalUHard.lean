/- Lean-first (no Rocq counterpart).

**The torn first `Save`'s `haveWAL` path at the unborn WAL store** (G1, ledger W45 Addendum 9; I-W, I-F;
`bootstrap.go:89-111`): `fileutil.IsDirWriteable(cfg.WALDir())` on `walHardBU` (`walU.dirWHard.spec`'s core), over the
store's crash-aware update (`walStore_dirAU`: the pinned WAL is there) and `Robust.walDirWritableAU` (the WAL side of
robust's `walHaveDirW`, `crash/robust/BtFWalOps.lean`); the files stay in the store.

Defs tier: the callee spec (`IsDirWriteable.spec`) is a hypothesis. -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshTorn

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

section hard
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The store's update at a pinned present WAL** (crash-aware, `walStore_viewAU`'s with its commit saying a WAL is
there, `IsDirWriteable`'s probe, `Robust.walTornAU`'s twin): the view at the pinned incarnation, unchanged; the pin and
the handed bit's halves back. -/
theorem walStore_dirAU (a : WalA GF) (γw : GName) (i : Nat) (m : Bool) (x : Option (List w8)) :
    storeInv a γw -∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, true, m, x) -∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir i o }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDirIsI a.dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜o ≠ none⌝ ∗
            (ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
              ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV)) }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi Hpin Hhd Hnc
  iauintro
  unfold atomic_acc
  iunfold storeInv at Hsi
  imod inv_acc walStoreUN_sub_walAuMask $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with (⟨Hb, Hl⟩ | ⟨HL, -⟩)
  rotate_left
  · iexfalso; iapply storeLent_none _ _ $$ HL Hhd
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hc, %hc⟩
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hpin Hs with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hm, rfl⟩ := he
  subst hm
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hc with %he
  subst he
  icases walRunRep_view a i true x w $$ Hrep with ⟨%o, Hd, %ho, #Hcl, Hback⟩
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
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists w, i, true, (none : HandV), x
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
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists w, i, true, (none : HandV), x
        iframe Hw Hrep Hct Hs Hc
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iframe Hnc Hpin Hhd
    ipureintro
    intro hn; subst hn; simp at ho


/-- `walU_dirWHard` for any predicate of the error (p2-su-err). -/
theorem walU_dirWHardErr (E : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)]
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specErr E (GF := GF) (hG := hG))
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) (bkl : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ walHardBU ℓ γw bkl }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
    {{ (err : GoInterface), RET #err; errOrNil E err ∗ walHardBU ℓ γw bkl }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, Hh⟩ HΦ
  iunfold walHardBU at Hh
  icases Hh with ⟨Hh, Hbk⟩
  iunfold walHardU at Hh
  icases Hh with ⟨%a, %i, %m, %x, %hp, #Hsi, #Hai, Hak, Hpin, Hhd, #Hw⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have hd : a.dir = ℓ.dir := hp.1.1
  rw [← hd]
  icases Robust.walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, Hakb⟩
  ihave Hau := walStore_dirAU a γw i m x $$ Hsi Hpin Hhd
  wp_apply (Robust.walDirWritableAUErr E hW a i 1 iprop(ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))) $$ [Hau Hfh Hheld]
    as %err ⟨#He, ⟨Hpin, Hhd⟩, Hfh, Hheld⟩
  · iframe Hau Hfh Hheld
  iapply HΦ
  iframe He
  ihave Hak := Hakb $$ Hfh Hheld
  iunfold walHardBU
  iframe Hbk
  iunfold walHardU
  iexists a, i, m, x
  rw [← hd]
  iframe Hsi Hai Hak Hpin Hhd Hw
  ipureintro; exact hp

/-- **`fileutil.IsDirWriteable(cfg.WALDir())` at a torn first `Save`** (G1; `bootstrap.go:107`; `walU.dirWHard.spec`'s
core): the probe's pin over the store's update (`walStore_dirAU`, `Robust.walDirWritableAU`); `walHardBU` back. -/
theorem walU_dirWHard
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) (bkl : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ walHardBU ℓ γw bkl }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ walHardBU ℓ γw bkl }} :=
  walU_dirWHardErr fmtErrorOk hW ℓ dir hdir γw bkl

end hard

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
