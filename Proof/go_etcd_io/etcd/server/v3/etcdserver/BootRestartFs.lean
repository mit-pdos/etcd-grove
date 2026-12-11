/-
(bootstrap restart S5, 2026-12-03, seventh session; #34's restart plan, `notes/bootstrap-restart-s5.md`) **`bootstrap`'s
`TouchDirAll` of an existing directory on a restart** (`TouchDirAll(cfg.Logger, cfg.DataDir)` and `TouchDirAll(cfg.Logger,
cfg.MemberDir())`): over `bootFs.restartDir d` (the crash contract's `srvRestartDirs`), from
`fileutil.TouchDirAll.spec`'s `.dir` case (the caller lending itself half its claim) at the program's file-extension instances (`backend.theFs`): an error, or the
directory with its `.touch` naming nothing (`bootFs.memberProbe d`, what `bootstrapCluster`'s restart arm takes of the
member directory) and the above-root invariant (what `bootstrapSnapshot`'s restart arm takes). Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllTouchDir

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
naming nothing and the above-root invariant. A `.touch` directory (M5 (ii) option (B), 2026-12-11) is the error arm
(`fileutil.TouchDirAll.specTouchDir`, `hTD`: `IsDirWriteable`'s write of `.touch` fails with `EISDIR`). -/
theorem bootFs.restartDir_touch
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hTD : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.specTouchDir (GF := GF) (hG := hG))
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
  ihave Ht : iprop(WalFs.tmpEnt (GF := GF) (hJ.cur !! go!".touch") ∨
      ∃ J', ⌜hJ.cur !! go!".touch" = some (.dir J')⌝) $$ [Ht]
  · icases Ht with (%h0 | ⟨%i, %h0, Ht⟩ | ⟨%J', %h0⟩)
    · ileft; rw [h0]; unfold WalFs.tmpEnt; iempintro
    · ileft; rw [h0]; unfold WalFs.tmpEnt; iexact Ht
    · iright; iexists J'; ipureintro; exact h0
  icases Ht with (Ht | ⟨%J', %h0⟩)
  rotate_left
  · -- `.touch` a directory: the probe fails (`specTouchDir`)
    have hT1 := hTD lg R d J J' dq qc (.only [go!".touch"]) 1 hJ hlen (by simp [Fs.NameSet.Mem]) h0
    wp_apply hT1 $$ [Hp Hperm Hn] as %err ⟨%hne, #Hfe, -⟩
    · iframe; iframe #
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact hne
    iexact Hfe
  icases (Fs.osNames_join J (.only [go!".touch"]) _ _ hJ (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  ihave #HL := osNamesLend_own (GF := GF) J (.only [go!".touch"]) (1 : Qp).half (touchOk J)
  -- (#92 item 7) the `.dir` arm's log bound: the trivial one (its commit bound is not used here)
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg R d (.dir J 0) dq qc (.only [go!".touch"]) (1 : Qp).half (1 : Qp).half hJ
    (fun h' => Fs.osNames J (.only [go!".touch"]) (DFrac.own (1 : Qp).half) h') (fun _ _ => iprop(emp)) hlen
    (Qp.half_add_half 1) (by simp [Fs.NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  wp_apply hT1 $$ [Hp Hperm Hq Hr Ht] as %err ⟨#Hfe, Hp, Hperm, %hJ', Hq, Hr, -, %hn, -⟩
  · iframe; iframe #
  ihave Hn := (Fs.osNames_join J _ _ _ hJ' (Qp.half_add_half 1)).1 $$ [Hq Hr]
  · iframe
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
      ipureintro; exact ⟨hlen, hn.1 rfl⟩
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
