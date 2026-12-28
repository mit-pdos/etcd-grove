/-
**`wal.Exist(cfg.WALDir())` before `NewServer`: the laws' proofs over `wal.Exist.spec`** (#99 walx, 2026-12-19).
Lean-first. A defs module: every theorem takes `wal.Exist.spec` (at the WAL area's file-extension instances) as a
hypothesis `hE`, as `bootFs.walExist_law_holds` does (`BootFsLaws.lean`); `ExistBeforeLinked.lean` passes the WAL
Link's `walfs.wal.wp_Exist`.

- `existBefore.freshA_wp`: `Exist` on a fresh WAL area at a *named* area `a` answers `false` and gives back
  `walAreaFreshA a dir` at the same `a` (`bootFs.walExist_law_holds`'s argument, the area kept, so that what the
  member's fresh areas hold beside it, at `a`'s instances and roots, recombines).
- `existBefore.memberAreasFresh_wp`: the same over `memberAreasFresh d`, at `srvWalDirOf d`.
- `existBefore.fresh_law_of`: `existBefore.fresh.law`, through `wal.bootRes_iff`.
- `existBefore.dir_solo_fresh_of`, `existBefore.dir_solo_stopped_of`, `existBefore.dir_gen_stopped`: the cases of
  `existBefore.dir.law` that its resource supports. The others (`(solo, crashed)`, `(gen, crashed)`: the crash image
  carries no share of the WAL area, `walAreaHeld`; `(gen, fresh)`: the area's disk state is in the keep slot at the
  custody's generation `L`, which the law does not tie to the caller's) are open: see the report on #99.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFsLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`Exist(dir)` on the fresh WAL area `a`**: `false`, the area as it was, at the same `a`
(`bootFs.walExist_law_holds`'s argument: no WAL, `walAbsent`, committed unchanged; no file-system error on the
directory, `FsNoErrAt`, from the area's I/O set). -/
theorem existBefore.freshA_wp
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (a : WalA GF) (dir : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walAreaFreshA a dir }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ RET #false; walAreaFreshA a dir }} := by
  iintro %Φ ⟨#Hpkg, Ha⟩ HΦ
  iunfold walAreaFreshA at Ha
  icases Ha with ⟨%ha, #Hok, Hdur, Hp, Hres, Hperm, Hu, Hc, Habs⟩
  obtain ⟨hdir, hin, hcl, hpath⟩ := ha
  have hne : @Fs.FsNoErrAt a.ext a.dir :=
    ⟨⟨a.Sio, a.cov, a.sat, a.satL, fun p hp => hp ▸ hpath⟩,
      ⟨by have := a.fits.1; omega, a.fits.2⟩⟩
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  subst hdir
  iunfold WalFs.walAbsent at Habs
  icases (WalFs.walDirIs_inc (W := a.W) a.dir none).1 $$ Habs with ⟨%ia, Habs⟩
  ihave Hau := bootFs.walAbsent_au (W := a.W) a.dir ia $$ [Habs]
  · iunfold WalFs.walAbsentI; iexact Habs
  ihave Hau := (letI := a.ext; letI := a.semOk; letI := a.has; wal.Exist.au_nc (W := a.W) a.dir ia _) $$ Hau
  wp_apply (@hE a.ext a.semOk a.has a.W a.R a.jr a.r a.dir go!"wal" 1
      (fun o => iprop(⌜o = none⌝ ∗ WalFs.walAbsentI (W := a.W) a.dir ia)) ia hin hnm)
    $$ [Hp Hres Hperm Hu Hau] as %b ⟨Hp, Hres, Hperm, Hu, %o, ⟨%ho, Habs⟩, -, %hf⟩
  · iframe; try iframe #
  subst ho
  have hb : b = false := hf rfl hne
  subst hb
  iapply HΦ
  iunfold walAreaFreshA
  isplitr
  · ipureintro; exact ⟨rfl, hin, hcl, hpath⟩
  iframe Hok Hdur Hp Hres Hperm Hu Hc
  iunfold WalFs.walAbsent
  iunfold WalFs.walAbsentI at Habs
  iapply WalFs.walDirIsI_dirIs (W := a.W) a.dir ia none $$ Habs

/-- **`Exist(srvWalDirOf d)` on the member's fresh areas**: `false`, the areas as they were (the WAL area's by
`existBefore.freshA_wp` at its own `a`; the data directory's, at `a`'s instances, untouched). -/
theorem existBefore.memberAreasFresh_wp
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (d : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ memberAreasFresh d }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf d)))
    {{ RET #false; memberAreasFresh d }} := by
  iintro %Φ ⟨#Hpkg, Hma⟩ HΦ
  iunfold memberAreasFresh at Hma
  icases Hma with ⟨%a, Ha, Hrest⟩
  wp_apply (existBefore.freshA_wp hE a (srvWalDirOf d)) $$ [Ha] as Ha
  · iframe; try iframe #
  iapply HΦ
  iunfold memberAreasFresh
  iexists a
  iframe Ha Hrest

/-- **`existBefore.fresh.law`** from `wal.Exist.spec`: `wal.bootRes cfg` is the WAL-directory tie and the member's
fresh areas (`wal.bootRes_iff`), on which `Exist` answers `false` (`existBefore.memberAreasFresh_wp`). -/
theorem existBefore.fresh_law_of
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr) :
    existBefore.fresh.law (GF := GF) := by
  intro cfg
  iintro %Φ ⟨#Hpkg, Hb⟩ HΦ
  icases (wal.bootRes_iff cfg).1 $$ Hb with ⟨%hw, Hma⟩
  rw [hw]
  wp_apply (existBefore.memberAreasFresh_wp hE cfg.DataDir') $$ [Hma] as Hma
  · iframe; try iframe #
  iapply HΦ
  iapply (wal.bootRes_iff cfg).2
  iframe Hma
  ipureintro; exact hw

/-- **`Exist(a.dir)` on a restart's files and the area's share** (`wal.Exist.wp_filesFw` without its `0 < σ.commit`
premise, so without its answer `true`): some answer, the files' form and the share back. -/
theorem existBefore.filesFw_wp
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (hFw : walFilesOpens Fw)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        Fw a id cid σ Hs ∗ walAreaHeld a qp }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #a.dir))
    {{ (b : Bool), RET #b; Fw a id cid σ Hs ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hfiles, Harea⟩ HΦ
  icases hFw a id cid σ Hs $$ Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf, Hcl⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  have hia : WalFs.InArea a.r a.dir go!"wal" := har.1
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw := walArea_callKey_dir a hia hkc
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iunfold WalFs.walDiskAtI at Hdisk
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdisk
  ihave Hau := wal.Exist.au_nc a.dir i _ $$ Hau
  wp_apply (hE a.R a.jr a.r a.dir go!"wal" qp
      (fun o => iprop(⌜o = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i hia hnm)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %o, ⟨%ho, Hdisk⟩, -, -⟩
  · iframe; try iframe #
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  ihave Hdisk : WalFs.walDiskAtI a.dir i d $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  iapply HΦ
  isplitl [Hdisk Htok Hcp1 Hcl]
  · iapply Hcl $$ Hdisk Htok Hcp1
  iunfold walAreaHeld
  iframe; iframe #
  try (ipureintro; exact har)

/-- **`existBefore.dir.law`'s case `(solo, fresh ctxs)`**: the member's fresh areas
(`existBefore.memberAreasFresh_wp`), the rest framed. -/
theorem existBefore.dir_solo_fresh_of
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (ctxs : List (List w8)) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        srvMemberDir .solo γ ρ id dd (.fresh ctxs) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
    {{ (b : Bool), RET #b; srvMemberDir .solo γ ρ id dd (.fresh ctxs) }} := by
  iintro %Φ ⟨#Hpkg, Hdir⟩ HΦ
  simp only [srvMemberDir]
  icases Hdir with ⟨Hma, Hrest⟩
  wp_apply (existBefore.memberAreasFresh_wp hE dd) $$ [Hma] as Hma
  · iframe; try iframe #
  iapply HΦ
  iframe Hma Hrest

/-- **`existBefore.dir.law`'s case `(solo, stopped w)`**: the stopped image's files nothing purged and
not torn (`srvFilesRA`, through `walFilesR_opens`) and the WAL area's share it carries (`walAreaHeld`), by
`existBefore.filesFw_wp`; the rest of the image framed. -/
theorem existBefore.dir_solo_stopped_of
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (w : DirImage) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        srvMemberDir .solo γ ρ id dd (.stopped w) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
    {{ (b : Bool), RET #b; srvMemberDir .solo γ ρ id dd (.stopped w) }} := by
  iintro %Φ ⟨#Hpkg, Hdir⟩ HΦ
  simp only [srvMemberDir]
  icases Hdir with ⟨%hpre, Himg⟩
  iunfold srvDiskImageAt at Himg
  icases Himg with ⟨H1, H2, %H3, H4, %H5, H6, H7, %H8, H9, %H10, H11, H12, H13,
    ⟨%Hs, %a, Hf, ⟨%qp, Harea⟩, H14⟩, H15, H16⟩
  iunfold srvFilesRA at Hf
  icases Hf with ⟨⟨%cid, %hadir, Hw⟩, Hbk⟩
  rw [← hadir]
  wp_apply (existBefore.filesFw_wp hE walFilesR walFilesR_opens a id cid w.σ Hs qp) $$ [Hw Harea]
    as %b ⟨Hw, Harea⟩
  · iframe; try iframe #
  iapply HΦ
  isplitr
  · ipureintro; exact hpre
  iunfold srvDiskImageAt
  iframe H1 H2 H4 H6 H7 H9 H11 H12 H13 H15 H16
  isplitr
  · ipureintro; exact H3
  isplitr
  · ipureintro; exact H5
  isplitr
  · ipureintro; exact H8
  isplitr
  · ipureintro; exact H10
  iexists Hs, a
  iframe H14
  isplitl [Hw Hbk]
  · iunfold srvFilesRA
    iframe Hbk
    iexists cid
    iframe Hw
    ipureintro; exact hadir
  iexists qp
  iframe Harea

/-- **`existBefore.dir.law`'s case `(gen, stopped w)`**: the directory is `False`. -/
theorem existBefore.dir_gen_stopped (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (w : DirImage) (γ : SrvRaft) (ρ : ReqNames) (id : w64)
    (dd : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        srvMemberDir (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.stopped w) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
    {{ (b : Bool), RET #b; srvMemberDir (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.stopped w) }} := by
  iintro %Φ ⟨-, Hdir⟩ _
  simp only [srvMemberDir]
  iexfalso
  iexact Hdir

end proofs

end EtcdGrove
end Perennial

end
