/-
(R4 item A, 2026-12-05, `notes/etcd-crash-b4r-r4.md`) **`bootstrap`'s probe `wal.Exist(cfg.WALDir())` over the lent
files**: `wal.Exist.wp_filesFw` (`RestartWalProbe.lean`) with the WAL's durable state lent by `srvFilesLent` in
place of owned (`Fw`): the client's update opens the lent rows inside `Exist`'s start step, with the token
`wal.Exist.specNc` hands it (`srvFilesLent`'s opening needs `notCrashed`), reads the WAL row, and puts it back at the
same phase. The first consumer of `srvFilesLent`: it decides that the callees' updates need the crash-aware form
(`…Nc`, bbolt's `ncAU`). Lean-first; defs tier (the callee spec a hypothesis). Prototype: not linked yet.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ExistNc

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

/-- **The WAL files' code-held part** (R4 v2 (1)'s `walFilesH`): the lock token and the WAL directory's half call
permission, which the probes hold across their non-atomic calls, so not in the lent rows. -/
def walFilesH (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half)

/-- **The rows of phase `o` hold the WAL** at the incarnation `iw` (an outer binder, R4 review (1)), of a history
`Exist` cannot take for blank (`d.H ≠ []`: `walFilesFactsC_not_blank` on a restart's files), and take it back. -/
def walRowAt {Ph : Type} (RowsT : Ph → IProp GF) (a : WalA GF) (iw : Nat) (o : Ph) : Prop :=
  RowsT o ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ ⌜d.H ≠ []⌝ ∗ (WalFs.walDiskAtI a.dir iw d -∗ RowsT o)))

/-- **`Exist(a.dir)` on the lent files**: `true`; the witness, the code-held part and the share back. -/
theorem wal.Exist.wp_filesLent
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.specNc (GF := GF) walCodec walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (qp : Qp) (o : Ph)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowAt RowsT a iw o) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walFilesH a ∗ walAreaHeld a qp }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #a.dir))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗ Wt o ∗ walFilesH a ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowAt at hrow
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
  iunfold srvFilesLent at Hlent
  -- the client's crash-aware update: the WAL row read out of the lent rows and put back at the same phase
  ihave Hau : (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir iw x }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir iw x, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
          (⌜∃ d : WalDur, x = some d ∧ d.H ≠ []⌝ ∗ Wt o) }>) $$ [Hw]
  · iintro Hnc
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
      ipureintro; exact ⟨d, rfl, hd⟩
  wp_apply (hEx a.R a.jr a.r a.dir go!"wal" qp
      (fun x => iprop(⌜∃ d : WalDur, x = some d ∧ d.H ≠ []⌝ ∗ Wt o)) iw hia hnm)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %x, ⟨%hx, Hw⟩, %hb, -⟩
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
        exact hd hH
  iframe Hw
  iunfold walFilesH
  iframe Htok Hcp1
  iunfold walAreaHeld
  iframe; iframe #
  try (ipureintro; exact har)

end spec

end EtcdGrove
end Perennial
