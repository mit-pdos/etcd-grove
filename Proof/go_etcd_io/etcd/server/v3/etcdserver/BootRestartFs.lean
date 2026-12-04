/-
(bootstrap restart S5, 2026-12-03, seventh session; #34's restart plan, `notes/bootstrap-restart-s5.md`) **`bootstrap`'s
`TouchDirAll` of an existing directory on a restart** (`TouchDirAll(cfg.Logger, cfg.DataDir)` and `TouchDirAll(cfg.Logger,
cfg.MemberDir())`): over `bootFs.restartDir d` (the crash contract's `srvRestartDirs`), from
`fileutil.TouchDirAll.specExisting` at the program's file-extension instances (`backend.theFs`): an error, or the
directory with its `.touch` naming nothing (`bootFs.memberProbe d`, what `bootstrapCluster`'s restart arm takes of the
member directory) and the above-root invariant (what `bootstrapSnapshot`'s restart arm takes). Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllExisting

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

/-- **`TouchDirAll(lg, d)` on a restart's existing directory**: an error (printable), or the directory with `.touch`
naming nothing and the above-root invariant. -/
theorem bootFs.restartDir_touch
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.specExisting (GF := GF) (hG := hG))
    (d : GoString) (lg : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        bootFs.restartDir d }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
    {{ (err : GoInterface), RET #err;
        (⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err) ∨
        (⌜err = interface.nil⌝ ∗ bootFs.memberProbe d ∗ backend.onFs Fs.osAboveInv) }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, Hd⟩ HΦ
  iunfold bootFs.restartDir at Hd
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · rw [backend.onFs_none hfs]
    iexfalso; iexact Hd
  rw [backend.onFs_some hfs]
  icases Hd with ⟨%R, %J, %dq, %hJ, %qc, %hlen, #Hos, #Hsh, #Hab, Hp, Hperm, Hn, Ht⟩
  wp_apply hT lg R J d dq qc hJ hlen $$ [Hp Hperm Hn Ht] as %err ⟨#Hfe, Hp, Hperm, %hJ', Hn, -, %hn⟩
  · iframe; iframe #
  cases err with
  | ok e =>
    iapply HΦ
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    isplitl
    · iunfold bootFs.memberProbe
      rw [backend.onFs_some hfs]
      iexists R, J, dq, hJ', qc
      iframe; iframe #
      ipureintro; exact ⟨hlen, hn rfl⟩
    rw [backend.onFs_some hfs]
    iexact Hab

/-- (AR-10 graceful rows, 2026-12-03) **`restartDir_touch`'s success post back to `bootFs.restartDir`**: a directory
whose `.touch` names nothing (`bootFs.memberProbe d`), with the above-root invariant, is an existing directory as a
restart's `TouchDirAll` takes it (its `.touch` in the left disjunct); the invariant given back (it is persistent at the
program's instances). What the restart core keeps of its two `TouchDirAll`s for `bootOkR`'s `srvRestartDirs`. -/
theorem bootFs.restartDir_of_probe (d : GoString) :
    bootFs.memberProbe (GF := GF) d ∗ backend.onFs Fs.osAboveInv ⊢
      bootFs.restartDir d ∗ backend.onFs Fs.osAboveInv := by
  iintro ⟨Hp, Hab⟩
  iunfold bootFs.restartDir
  iunfold bootFs.memberProbe at Hp
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · repeat rw [backend.onFs_none hfs]
    iexfalso; iexact Hp
  repeat rw [backend.onFs_some hfs]
  icases Hab with #Hab
  icases Hp with ⟨%R, %J, %dq, %hJ, %qc, ⟨%hlen, %hn⟩, #Hos, #Hsh, Hpath, Hperm, Hn⟩
  iframe Hab
  iexists R, J, dq, hJ, qc
  iframe Hpath Hperm Hn; iframe #
  isplitr
  · ipureintro; exact hlen
  ileft; ipureintro; exact hn

end spec

end EtcdGrove
end Perennial
