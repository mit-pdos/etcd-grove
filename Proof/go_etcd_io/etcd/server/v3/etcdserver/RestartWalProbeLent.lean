/-
(R4 item A, 2026-12-05, `notes/etcd-crash-b4r-r4.md`) **`bootstrap`'s probe `wal.Exist(cfg.WALDir())` over the lent
files**: `wal.Exist.wp_filesFw` (`RestartWalProbe.lean`) with the WAL's durable state lent by `srvFilesLent` in
place of owned (`Fw`): the client's update opens the lent rows inside `Exist`'s start step, with the token
`wal.Exist.spec` hands it (`srvFilesLent`'s opening needs `notCrashed`), reads the WAL row, and puts it back at the
same phase. The first consumer of `srvFilesLent`: it decides that the callees' updates need the crash-aware form
(`…Nc`, bbolt's `ncAU`). Lean-first; defs tier (the callee spec a hypothesis). Prototype: not linked yet.

(B4-R R9, 2026-12-06) **The restart path's other WAL callees before `Open`, lent**: `wal.Unsaved.wp_filesLent`
(`bootstrap`'s probe of an unsaved WAL, step (8) of `bootstrap.specRestartBranchAt`'s proof) and
`bootstrapWalDirWriteable.wp_filesLent` (`fileutil.IsDirWriteable(cfg.WALDir())`, step (14), after
`bootstrapBackend`), over the probe's pin's crash-aware update (`WalFs.walTouch_pin`, around the canonical
`IsDirWriteable.spec`; hNS H7, N2-os item 5 rev. 9; restated in place, ledger 2026-12-06). The
three share the update the lent rows give (`walRowAt_auNc`), and the lens `walRowAt` gives a history that is not
blank (`walBlank`, what `Unsaved` answers `true` on; a blank history may be empty, so `Exist`'s `d.H ≠ []` follows).
`RecordSnapshotDrop` is a method of the open WAL (`openWALFromSnapshot`, after `Open` and `ReadAll`): not a callee
before `Open`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TouchLend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

-- `walFilesH` (the WAL files' code-held part) moved to `InvCrashImage.lean` (R4 point 1).

/-- **The rows of phase `o` hold the WAL** at the incarnation `iw` (an outer binder, R4 review (1)), of a history
that is not blank (`walFilesFactsC_not_blank` on a restart's files: `Unsaved` does not answer `true` on it, and it is
not empty, so `Exist` does not answer `false`; R9 strengthened `d.H ≠ []` to it), and take it back. -/
def walRowAt {Ph : Type} (RowsT : Ph → IProp GF) (a : WalA GF) (iw : Nat) (o : Ph) : Prop :=
  RowsT o ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ ⌜¬ WalFs.walBlank (d.H.map WalOpG.toM)⌝ ∗
      (WalFs.walDiskAtI a.dir iw d -∗ RowsT o)))

/-- (R9) **The crash-aware update the lent rows give** at a phase `o` whose rows hold the WAL (`walRowAt`): built
given the generation's token, it opens the rows (`srvFilesLent`), reads the WAL row and puts it back at the same
phase, committing the state unchanged; its commit says a WAL is there, of a history that is not blank, and gives the
witness back. The update `wal.Exist.spec`, `wal.Unsaved.spec` and the probe's pin (`WalFs.walTouch_pin`) take. -/
theorem walRowAt_auNc {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (o : Ph) (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowAt RowsT a iw o) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    srvFilesLent Nk Wt RowsT RowsP ⊢ Wt o -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir iw x }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir iw x, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜x ≠ none⌝ ∗
          (⌜∃ d : WalDur, x = some d ∧ ¬ WalFs.walBlank (d.H.map WalOpG.toM)⌝ ∗ Wt o) }>) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowAt at hrow
  iintro #Hlent Hw Hnc
  iunfold srvFilesLent at Hlent
  iauintro
  unfold atomic_acc
  imod Hlent $$ %WalFs.walAuMask %o %hNk Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := hrow $$ HT
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (some d)
  iunfold WalFs.walDiskAtI at Hd
  iframe Hd
  isplit
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
    isplitr
    · ipureintro; simp
    ipureintro; exact ⟨d, rfl, hd⟩

/-- A history that is not blank is not empty. -/
theorem walHist_ne_nil_of_not_blank {H : List (WalOpG WalEnt)} (h : ¬ WalFs.walBlank (H.map WalOpG.toM)) : H ≠ [] := by
  rintro rfl
  exact h (fun o ho => by simp at ho)

/-- **`Exist(a.dir)` on the lent files**: `true`; the witness, the code-held part and the share back. -/
theorem wal.Exist.wp_filesLent
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (qp : Qp) (o : Ph)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowAt RowsT a iw o) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walFilesH a ∗ walAreaHeld a qp }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #a.dir))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗ Wt o ∗ walFilesH a ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hw, #Hlent, Hh, Harea⟩ HΦ
  iunfold walFilesH at Hh
  icases Hh with ⟨Htok, Hcp1⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw := walArea_callKey_dir a hia hkc
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  -- the client's crash-aware update: the WAL row read out of the lent rows and put back at the same phase
  ihave Hau := walRowAt_auNc Nk Wt RowsT RowsP a iw o hNk hrow $$ Hlent Hw
  wp_apply (hEx a.R a.jr a.r a.dir go!"wal" qp
      (fun x => iprop(⌜x ≠ none⌝ ∗ (⌜∃ d : WalDur, x = some d ∧ ¬ WalFs.walBlank (d.H.map WalOpG.toM)⌝ ∗ Wt o)))
      iw hia hnm)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %x, ⟨-, %hx, Hw⟩, %hb, -⟩
  · iframe; iframe #
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  iapply HΦ
  isplitr
  · ipureintro
    cases b with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨d, rfl, hd⟩ := hx
      rcases hb rfl with h0 | ⟨d', hd', hH, -⟩
      · cases h0
      · cases hd'
        exact walHist_ne_nil_of_not_blank hd hH
  iframe Hw
  iunfold walFilesH
  iframe Htok Hcp1
  iunfold walAreaHeld
  iframe; iframe #
  try (ipureintro; exact har)

/-- (R9) **`Unsaved(lg, a.dir)` on the lent files**: not `true` (the rows' history is not blank); the witness, the
code-held part and the share back. -/
theorem wal.Unsaved.wp_filesLent
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (lg : Loc) (a : WalA GF) (iw : Nat) (qp : Qp) (o : Ph)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowAt RowsT a iw o) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walFilesH a ∗ walAreaHeld a qp }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #a.dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
        ⌜b = false⌝ ∗ Wt o ∗ walFilesH a ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Hw, #Hlent, Hh, Harea⟩ HΦ
  iunfold walFilesH at Hh
  icases Hh with ⟨Htok, Hcp1⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  obtain ⟨hia, hca, hpf⟩ := har
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw := walArea_callKey_dir a hia hkc
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  ihave Hau := walRowAt_auNc Nk Wt RowsT RowsP a iw o hNk hrow $$ Hlent Hw
  wp_apply (hUn lg a.R a.jr a.r a.dir go!"wal" qp
      (fun x => iprop(⌜x ≠ none⌝ ∗ (⌜∃ d : WalDur, x = some d ∧ ¬ WalFs.walBlank (d.H.map WalOpG.toM)⌝ ∗ Wt o)))
      iw false hia hnm hca a.fits)
    $$ [Hpath Hres Hcp Htok Hau] as %b %err ⟨Hpath, Hres, Hcp, Htok, %x, ⟨-, %hx, Hw⟩, %hb, -⟩
  · iframe; iframe #
    simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  iapply HΦ
  isplitr
  · ipureintro
    cases b with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨d, rfl, hd⟩ := hx
      obtain ⟨-, d', hd', hbl⟩ := hb rfl
      cases hd'
      exact hd hbl
  iframe Hw
  iunfold walFilesH
  iframe Htok Hcp1
  iunfold walAreaHeld
  iframe; iframe #
  try (ipureintro; exact ⟨hia, hca, hpf⟩)

/-- (R9) **`fileutil.IsDirWriteable(a.dir)` on the lent files** (`bootstrap`'s check after `bootstrapBackend`): some
error, printable or nil (`bootstrap` wraps it with `%w`), and the witness, the code-held part and the share back, as
`bootstrapWalDirWriteable.spec` gives on owned files. -/
theorem bootstrapWalDirWriteable.wp_filesLent
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (qp : Qp) (o : Ph)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowAt RowsT a iw o) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walFilesH a ∗ walAreaHeld a qp }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #a.dir))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ Wt o ∗ walFilesH a ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hw, #Hlent, Hh, Harea⟩ HΦ
  iunfold walFilesH at Hh
  icases Hh with ⟨Htok, Hc⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp, %har⟩
  obtain ⟨hia, hca, hfit⟩ := har
  ihave Hau := walRowAt_auNc Nk Wt RowsT RowsP a iw o hNk hrow $$ Hlent Hw
  -- the pin (`WalFs.walTouch_pin`), at the call's first step; the release after it
  iapply wp_ncfupd_post _ _ rfl
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod WalFs.walTouch_pin walSrvMr a.R a.jr a.r a.dir go!"wal" iw
      (fun x => iprop(⌜∃ d : WalDur, x = some d ∧ ¬ WalFs.walBlank (d.H.map WalOpG.toM)⌝ ∗ Wt o)) hia
    $$ Hao Hres Htok Hau Hnc with ⟨Hnc, #Hos, #Hsi, %J, %X, %hJ, %q, %I, %hbX, Hp, Hq, HLd, #HL, Ht, Hrel⟩
  imodintro
  iframe Hnc
  wp_apply (hW a.dir a.R J (DFrac.own q) (.except X) WalFs.qQuarter ((1 : Qp).half + WalFs.qQuarter) (1 : Qp).half
      hJ (WalFs.walTouchLd a.dir I J X) (by have := hfit.1; omega) hbX WalFs.touch_quarter_three)
    $$ [Hp Hc Hq HLd Ht] as %err ⟨#He, Hp, Hc, %hJ', Hq, HLd, Ht, -⟩
  · iframe; iframe #
  iintro Hnc
  imod Hrel $$ %hJ' Hp Hq HLd Ht Hnc with ⟨Hnc, Hres, Htok, %x, -, Hw⟩
  imodintro
  iframe Hnc
  iapply HΦ
  iframe He Hw
  iunfold walFilesH
  iframe Htok Hc
  iunfold walAreaHeld
  iframe Hao Hpath Hres Hcp
  ipureintro; exact ⟨hia, hca, hfit⟩

end spec

end EtcdGrove
end Perennial
