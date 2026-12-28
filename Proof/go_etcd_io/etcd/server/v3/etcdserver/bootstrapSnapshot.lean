/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapshot.lean` (claim #34, stage 4,
2026-11-23), over `TouchDirAll`, `RemoveMatchFile` (of the new, empty directory), `cfg.SnapDir()`,
`snap.New` and zap's logging, at the program's file-extension instances (`backend.theFs`, which the
`.lent` mode's `backend.onFs` names). (hNS H7 N2 B2-lent, 2026-12-09) At a first start the member
directory's claim on `snap` is lent (`osNamesLendMk`): the call makes `snap` (`TouchDirAll`'s `.absent`
arm) or probes the one it finds (`.dir`, its lender `LdJ`), runs the `RemoveMatchFile`s and `snap.New` over
a spine to the snapshot directory built out of a fraction of the member claim (`osPathS_child`), and takes
that spine apart again (`osPathS_unchild`) to give the claim back whole; the carve of the snapshot
directory's names (`bootSnap.snapDir_carve`) is the caller's. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__SnapDir
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.New
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapNames
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirClean
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirCleanOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRepin
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapPre
public import Spec.strings.ToLower
public import Perennial.Spec.strings.HasPrefix
public import Perennial.Spec.strings.HasSuffix
public import GooseLang.Ext.Fs.TreeSharedRoots
public import Proof.path.CleanIdem
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import GooseLang.Ext.Fs.PathUnchild
public import Perennial.Std.Qextra

@[expose] public section

-- Build speed: the unused-variables linter cost 0.9s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`err != nil` on any error** (`RemoveMatchFile`'s `err`): `i == nil` on an interface steps to
`decide (i = nil)` for every `i`. Derived from Perennial's `go_eq_interface`, whose rule matches on
both sides, so it does not step on a variable `i` (`CoreComparisonSemantics` has this rule for
functions, not for interfaces: `notes/perennial-changes.md`). Local (pending-callees, 2026-12-11): as a global
instance of high priority it changed how `err == nil` steps in every module importing this one (the server Link's
importers, `BootOnlyRobust.lean`). -/
local instance (priority := high) go_eq_interface_nil_r (elems : List go.InterfaceElem) (i : GoInterface) :
    ⟦GoOp GoEquals (go.InterfaceType elems), (#i, #interface.nil)⟧ ⤳[under]
      #(decide (i = interface.nil)) := by
  have h := go.go_eq_interface (elems := elems) i interface.nil
  cases i <;> simpa using h

section lentAux
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- The probe's lender of a directory, out of a `mkdir`'s lender (`osNamesLendMk`'s second half). -/
theorem bootSnap.lendMk_dir (j : Fs.Ino) (N : Fs.NameSet) (r : Qp) (b : GoString) (Ld : Fs.NamesH → IProp GF)
    (LdJ : Fs.Ino → Fs.NamesH → IProp GF) (J : Fs.Ino) :
    osNamesLendMk (GF := GF) j N r b Ld LdJ ⊢ osNamesLend J (.except []) (1 : Qp).half (touchOk J) (LdJ J) := by
  unfold osNamesLendMk
  iintro ⟨-, #H⟩
  iapply H

/-- A spine's path is a clean absolute path; the spine kept. -/
theorem bootSnap.osPathS_cleanAbs_k (R : Fs.Roots) (d : GoString) (dq : DFrac) (j : Fs.Ino) :
    Fs.osPathS (GF := GF) R d dq j ⊢ Fs.osPathS R d dq j ∗ ⌜filepath.CleanAbs d⌝ := by
  unfold Fs.osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  obtain ⟨hR, hr, hcs, rfl⟩ := h
  isplitl [Hs]
  · iexists r, j0, cs; iframe; ipureintro; exact ⟨hR, hr, hcs, rfl⟩
  · ipureintro; exact WalFs.cleanAbs_joinPath hR hr hcs

/-- (#92 item 7) **A child of a directory with a spine is not a root**: it lies strictly below the spine's root, and
roots do not nest (`RootsOk`). What `TouchDirAll`'s `.dir` commit bound asks of `member/snap`. -/
theorem bootSnap.osPathS_child_notRoot (R : Fs.Roots) (d b : GoString) (dq : DFrac) (j : Fs.Ino) :
    Fs.osPathS (GF := GF) R d dq j ⊢ Fs.osPathS R d dq j ∗ ⌜∀ j', (Fs.child d b, j') ∉ R⌝ := by
  unfold Fs.osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  obtain ⟨hR, hr, hcs, rfl⟩ := h
  isplitl [Hs]
  · iexists r, j0, cs; iframe; ipureintro; exact ⟨hR, hr, hcs, rfl⟩
  · ipureintro
    intro j' hj'
    have hne : r ≠ Fs.child (joinPath r cs) b := by
      intro he
      have := congrArg List.length he
      simp [Fs.child, joinPath] at this
    have hu : IsUnder r (Fs.child (joinPath r cs) b) := by
      rw [← Fs.joinPath_snoc]; exact Fs.isUnder_joinPath _ _
    exact ((hR.2.2 _ hr).2 _ hj' hne) hu

end lentAux

open Fs in
/-- The snapshot directory is `snap` of the member directory (the member directory's path clean). -/
theorem bootSnap.snapDirOf_child' {dd : GoString} (hm : filepath.CleanAbs (path.joinModel [dd, go!"member"])) :
    config.snapDirOf dd = child (path.joinModel [dd, go!"member"]) go!"snap" := by
  unfold config.snapDirOf
  rw [← path.joinModel_triple dd go!"member" go!"snap" (by decide) (by decide),
    filepath.joinModel_name _ _ hm (by unfold path.cleanSeg; decide)]
  simp [child, slashB]

/-- A fraction below two. -/
theorem bootSnap.qp_below2 (q qm : Qp) : ∃ c : Qp, c < q ∧ c < qm := by
  have hq0 := q.2
  have hm0 := qm.2
  refine ⟨(QpMin q qm).half, ?_, ?_⟩ <;>
    (by_cases hle : q.val ≤ qm.val <;>
      simp only [QpMin, hle, ↓reduceIte, Qp.lt_iff, Qp.val_half] <;> grind)

/-- (Data/K1 lead 33, ledger "store-held mode, (d)") **`bootstrapSnapshot(cfg)` over any handle of the existing
snapshot directory satisfying the prefix's two triples** (`bootstrapSnapDirClean.specAt H`): the restart arm's body,
generic in the handle; the `.held` mode, and the restart arm at its two handles. -/
theorem bootstrapSnapshot.wp_proofHeldArm
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hLower : strings.ToLower.spec (GF := GF) (hG := hG))
    (hPre : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (hSuf : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (H : GoString → GName → (w64 → backend.Data → IProp GF) → (w64 → IProp GF) → IProp GF)
    (hC : bootstrapSnapDirClean.specAt (GF := GF) (hG := hG) H) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (Hlen0 : cfg.DataDir'.length < 2 ^ 60) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        (£ 2 -∗ |NC={⊤}=> H (config.snapDirOf cfg.DataDir') γd img Rm) ∗ backend.onFs Fs.osAboveInv }}
      (App (Val (@! bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        £ 1 ∗ H (config.snapDirOf cfg.DataDir') γd img Rm }} := by
  wp_start as ⟨#Hzlg, Hsd, Hab⟩
  wp_auto_lc 3
  iapply (wp_ncfupd _ _ rfl)
  unfold ncfupd
  iintro Hnc
  imod Hsd $$ [Hlc1 Hlc2] Hnc with ⟨Hnc, Hsd⟩
  · iapply (lc_split (n := 1) (m := 1)).2; iframe Hlc1 Hlc2
  imodintro
  iframe Hnc
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
  · iPkgInit
  ihave #Hstpkg : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := Hlen0
  -- `TouchDirAll(cfg.Logger, cfg.SnapDir())`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (hC.1 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm) $$ [Hab Hsd] as %terr ⟨#Hrdt, Hsd⟩
  · iframe Hab Hsd; iframe #
  cases terr with
  | ok ti =>
    wp_auto
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD2
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hFatal as %r Hf
    · iframe #
    iexfalso; iexact Hf
  | nil =>
  wp_auto
  -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), tmp)`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
  · iframe DataDirF
  wp_apply (hC.2 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm _) $$ [Hsd] as %rerr Hsd
  · iframe Hsd; iframe #
    iintro !> %s %Φ'
    iintro !> - HΦ'
    wp_auto
    wp_apply hPre
    (try wp_auto)
    iapply HΦ'
    ipureintro
    intro hd
    refine ⟨fun hs => bootSnap.snapDirNames_not_tmp hs (of_decide_eq_true hd), ?_⟩
    rintro rfl
    exact absurd (of_decide_eq_true hd) (by decide)
  (try wp_auto)
  wp_join (iprop(True) : IProp GF) with [err] as -
  all_goals try (ipureintro; trivial)
  · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hError
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), db.tmp)`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
  · iframe DataDirF
  wp_apply (hC.2 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm _) $$ [Hsd] as %rerr Hsd
  · iframe Hsd; iframe #
    iintro !> %s %Φ'
    iintro !> - HΦ'
    wp_auto
    wp_apply hLower as %r %hr
    (try wp_auto)
    wp_apply hPre
    (try wp_auto)
    iapply HΦ'
    ipureintro
    intro hd
    refine ⟨fun hs => ?_, ?_⟩
    · have hl := bootSnap.snapDirNames_lower hs
      have hrs := (hr s hl).2 (bootSnap.lowersTo_self s hl)
      subst hrs
      exact bootSnap.snapDirNames_not_dbtmp hs (of_decide_eq_true hd)
    · rintro rfl
      have hl : strings.lowerWord go!".touch" := by decide
      have hrs := (hr _ hl).2 (bootSnap.lowersTo_self _ hl)
      subst hrs
      exact absurd (of_decide_eq_true hd) (by decide)
  (try wp_auto)
  wp_join (iprop(True) : IProp GF) with [err] as -
  all_goals try (ipureintro; trivial)
  · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hError
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), .snap)`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
  · iframe DataDirF
  wp_apply (hC.2 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm _) $$ [Hsd] as %rerr Hsd
  · iframe Hsd; iframe #
    iintro !> %s %Φ'
    iintro !> - HΦ'
    wp_auto
    wp_apply hLower as %r %hr
    (try wp_auto)
    wp_apply hSuf
    (try wp_auto)
    iapply HΦ'
    ipureintro
    intro hd
    refine ⟨fun hs => ?_, ?_⟩
    · have hl := bootSnap.snapDirNames_lower hs
      have hrs := (hr s hl).2 (bootSnap.lowersTo_self s hl)
      subst hrs
      exact bootSnap.snapDirNames_not_snap hs (of_decide_eq_true hd)
    · rintro rfl
      have hl : strings.lowerWord go!".touch" := by decide
      have hrs := (hr _ hl).2 (bootSnap.lowersTo_self _ hl)
      subst hrs
      exact absurd (of_decide_eq_true hd) (by decide)
  (try wp_auto)
  wp_join (iprop(True) : IProp GF) with [err] as -
  · wp_apply hInfo
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hError
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  -- `snap.New(cfg.Logger, cfg.SnapDir())`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDn
  · iframe DataDirF
  wp_apply (hNew cfg.Logger' (config.snapDirOf cfg.DataDir') ⟨cfg.DataDir', rfl⟩) as %ss #Hss
  · iframe #
    iapply zapLoggerOk_orNil; iexact Hzlg
  (try wp_auto)
  iapply HΦ
  iframe Hss Hlc3 Hsd

/-- **`bootstrapSnapshot(cfg)` at a restart** (`.restart`): `bootstrapSnapshot.specAt` at that mode. -/
theorem bootSnap.restartArm
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hClean : bootstrapSnapDirClean.spec (GF := GF) (hG := hG))
    (hCleanO : bootstrapSnapDirCleanOpen.spec (GF := GF) (hG := hG))
    (hLower : strings.ToLower.spec (GF := GF) (hG := hG))
    (hPre : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (hSuf : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (C : IProp GF) :
    bootstrapSnapshot.specAt (GF := GF) (hG := hG) cfg (.restart γd img Rm C) := by
  intro Hlen0 _Hfits
  try dsimp only
  iintro %Φ ⟨#Hpkg, #Hzlg, Hsd0, Hab⟩ HΦ
  have hsdl : (config.snapDirOf cfg.DataDir').length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax := by
    have hl := path.joinModel_triple_length cfg.DataDir' go!"member" go!"snap" (by decide) (by decide)
    have hl0 : cfg.DataDir'.length < 2 ^ 60 := Hlen0
    unfold config.snapDirOf
    simp [_root_.Perennial.strings.joinMax] at hl ⊢; omega
  -- (row 6b-2) the capability: the prefix's publication gives it at the prefix's end, the open handle's caller lends it
  ihave Hsd : iprop(∃ b : Bool, cond b (iprop(snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∗
        ⌜(config.snapDirOf cfg.DataDir').length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝))
      (snapDirReopen (config.snapDirOf cfg.DataDir') γd img Rm C)) $$ [Hsd0]
  · icases Hsd0 with (Hsd0 | Hsd0)
    · iexists true; simp only [cond_true]; iframe Hsd0; ipureintro; exact hsdl
    · iexists false; simp only [cond_false]; iexact Hsd0
  icases Hsd with ⟨%b, Hsd⟩
  have hC : bootstrapSnapDirClean.specAt (GF := GF) (hG := hG)
      (fun sd γd img Rm => cond b (iprop(snapDirPre sd γd img Rm C ∗
        ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝)) (iprop((snapSteps.snapDirPinG sd γd img Rm ∗
        ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝) ∗ (snap.defragTmpOwn sd -∗ C)))) := by
    cases b
    · refine ⟨fun lg sd γd img Rm => ?_, fun lg sd γd img Rm mf => ?_⟩
      · simp only [cond_false]
        iintro %Φ ⟨#Hp, #Hz, Hab, Hd, HF⟩ HΦ
        wp_apply (hCleanO.1 lg sd γd img Rm) $$ [Hab Hd] as %err ⟨#He, Hd⟩
        · iframe Hab Hd; iframe #
        iapply HΦ
        iframe He Hd HF
      · simp only [cond_false]
        iintro %Φ ⟨#Hp, #Hz, ⟨Hd, HF⟩, #Hmf⟩ HΦ
        wp_apply (hCleanO.2 lg sd γd img Rm mf) $$ [Hd] as %err Hd
        · iframe Hd; iframe #
        iapply HΦ
        iframe Hd HF
    · exact hClean C
  iapply wp_fupd
  wp_apply (bootstrapSnapshot.wp_proofHeldArm hSnapDir hNew hFatal hError hInfo hStr hErr hLower hPre hSuf cfg _ hC γd img Rm Hlen0)
    $$ [Hsd Hab] as %ss ⟨#Hss, Hlc, Hsd⟩
  · iframe Hab; iframe #
    -- (2026-12-28) a graceful stop's open directory, lent with every share of it, is pinned (`snapDirReopen_pinF`)
    iintro Hlc Hnc
    irevert Hsd
    cases b <;> simp only [cond_true, cond_false]
    · iintro Hsd
      icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hlc1, Hlc2⟩
      imod snapSteps.snapDirReopen_pinF (config.snapDirOf cfg.DataDir') γd img Rm C $$ Hlc1 Hlc2 Hsd Hnc with ⟨Hnc, Hp, HC⟩
      imodintro
      iframe Hnc Hp HC
      ipureintro; exact hsdl
    · iintro Hsd
      imodintro
      iframe Hnc Hsd
  -- (F1 option 2) the prefix's end (`snapDirPre_openA`, row 6b-2: with its capability), or the pinned directory opened
  -- again (`snapDirPinG_openF`)
  ihave Hsdo : iprop(|={⊤}=> snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C) $$ [Hsd Hlc]
  · irevert Hsd
    cases b <;> simp only [cond_true, cond_false]
    · iintro ⟨⟨Hsd, -⟩, HC⟩
      imod snapSteps.snapDirPinG_openF (config.snapDirOf cfg.DataDir') γd img Rm $$ Hlc Hsd with ⟨#Hi, Ha, Ht⟩
      imodintro
      iframe Hi Ha
      iapply HC $$ Ht
    · iintro ⟨Hsd, -⟩
      iapply (snapDirPre_openA _ _ _ _ C ⊤ CoPset.subseteq_top snapTmpN_snapDirN osShN_snapDirN_top)
      iexact Hsd
  imod Hsdo with ⟨#Hsdo, Ha, HC⟩
  imodintro
  iapply HΦ
  iframe Hss Hsdo Ha HC

/-- **`bootstrapSnapshot(cfg)` at a first start** (`.lent`): `bootstrapSnapshot.specAt` at that mode. -/
theorem bootSnap.lentArm
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.specErr errReadable (GF := GF) (hG := hG))
    (hRemove : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hLower : strings.ToLower.spec (GF := GF) (hG := hG))
    (hPre : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (hSuf : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Fs.Roots) (jm : Fs.Ino) (qm : Qp) (hm : Fs.NamesH)
    (sn : Option (Fs.Ino × Fs.NamesH)) (nl : Nat) (q r : Qp) (Ld : Fs.NamesH → IProp GF)
    (LdJ : Fs.Ino → Fs.NamesH → IProp GF) :
    bootstrapSnapshot.specAt (GF := GF) (hG := hG) cfg (.lent R jm qm hm sn nl q r Ld LdJ) := by
  intro Hlen0 Hfits
  have Hfits' : Fs.DirFits cfg.DataDir' := Hfits
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.onFs_none hfs]
    wp_start as ⟨-, H⟩
    iexfalso; iexact H
  simp only [backend.onFs_some hfs]
  rcases sn with _ | ⟨js0, hs0⟩
  · -- a new snapshot directory: `TouchDirAll`'s `.absent` arm under the lent `mkdir`
    wp_start as ⟨#Hzlg, %hqr, #Hinv, #Hsh, #Hab, Hp, Hc, Hm, HLd, #HLm, Hpre, #Hnl⟩
    isimp only [bootSnapPre] at Hpre
    icases Hpre with %hnone
    wp_auto
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamedSuffix Hcf "F"
    ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
    · iPkgInit
    ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
    · iPkgInit
    have Hlen : cfg.DataDir'.length < 2 ^ 60 := Hlen0
    have Hslen : (config.snapDirOf cfg.DataDir').length < 2 ^ 60 := by
      have := (config.snapDirOf_fits Hfits').2; have := Hfits'.1; omega
    icases bootSnap.osPathS_cleanAbs_k R _ _ jm $$ Hp with ⟨Hp, %hcl⟩
    have hsd := bootSnap.snapDirOf_child' hcl
    obtain ⟨c, hcq, hcm⟩ := bootSnap.qp_below2 q qm
    obtain ⟨q2, hq2⟩ := Qp_split_lt c q hcq
    obtain ⟨qm2, hqm2⟩ := Qp_split_lt c qm hcm
    -- `TouchDirAll(cfg.Logger, cfg.SnapDir())`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
    · iframe DataDirF
    have hT1 := hTouch cfg.Logger' R (config.snapDirOf cfg.DataDir')
      (.absent jm (path.joinModel [cfg.DataDir', go!"member"]) go!"snap" nl) (DFrac.own qm) 1 (.only [go!"snap"])
      q r hm Ld LdJ Hslen hqr ⟨hsd, bootSnap.nameOk_snap, rfl, hnone, qm, rfl⟩
    simp only [TouchAt.ino, TouchAt.base] at hT1
    wp_apply hT1 $$ [Hp Hc Hm HLd] as %terr ⟨#Hrdt, Hp, Hc, %h', Hm, HLd, Hr⟩
    · iframe Hp Hc Hm HLd; iframe #
    icases Hr with (⟨%Hne, -⟩ | ⟨%Heq, %hJ, %J, %n, ⟨%hJ1, -, %hn', %hnl', %hJ3, %hJ4⟩, HJ, HLdJ, #Hcm⟩)
    · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
        cases terr with
        | nil => exact absurd rfl Hne
        | ok ti => exact ⟨ti, rfl⟩
      wp_auto
      wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD2
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hFatal as %r Hf
      · iframe #
      iexfalso; iexact Hf
    subst Heq
    wp_auto
    -- a spine to the new directory out of a fraction `c` of the member claim and spine
    ihave Hm' : Fs.osNames jm (.only [go!"snap"]) (DFrac.own (c + q2)) h' $$ [Hm]
    · rw [hq2]; iexact Hm
    icases (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) c q2 h').1 $$ Hm' with ⟨Hmc, Hm2⟩
    ihave Hp' : Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own (c + qm2)) jm $$ [Hp]
    · rw [hqm2]; iexact Hp
    icases (Fs.osPathS_frac (GF := GF) R _ c qm2 jm).1 $$ Hp' with ⟨Hpc, Hp2⟩
    icases Fs.osCallPerm_child R _ go!"snap" _ jm 1 $$ Hp2 Hc with ⟨Hp2, Hc⟩
    ihave HpJ := Fs.osPathS_child R _ go!"snap" (DFrac.own c) jm J h' bootSnap.nameOk_snap hJ1 $$ Hpc Hmc
    rw [← hsd]
    have hJn : ∀ b, hJ.cur !! b = none := fun b => by rw [hJ3]; rfl
    -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), tmp)`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
    · iframe DataDirF
    wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R J (DFrac.own c) 1
        (DFrac.own (1 : Qp).half) hJ) $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
    · iframe HpJ Hc HJ; iframe #
      iintro !> %s %hs
      exact absurd hs (by rw [hJn s]; simp)
    (try wp_auto)
    wp_join (iprop(True) : IProp GF) with [err] as -
    all_goals try (ipureintro; trivial)
    · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hError
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), db.tmp)`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
    · iframe DataDirF
    wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R J (DFrac.own c) 1
        (DFrac.own (1 : Qp).half) hJ) $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
    · iframe HpJ Hc HJ; iframe #
      iintro !> %s %hs
      exact absurd hs (by rw [hJn s]; simp)
    (try wp_auto)
    wp_join (iprop(True) : IProp GF) with [err] as -
    all_goals try (ipureintro; trivial)
    · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hError
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), .snap)`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
    · iframe DataDirF
    wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R J (DFrac.own c) 1
        (DFrac.own (1 : Qp).half) hJ) $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
    · iframe HpJ Hc HJ; iframe #
      iintro !> %s %hs
      exact absurd hs (by rw [hJn s]; simp)
    (try wp_auto)
    wp_join (iprop(True) : IProp GF) with [err] as -
    · wp_apply hInfo
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hError
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    -- `snap.New(cfg.Logger, cfg.SnapDir())`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDn
    · iframe DataDirF
    wp_apply (hNew cfg.Logger' (config.snapDirOf cfg.DataDir') ⟨cfg.DataDir', rfl⟩) as %ss #Hss
    · iframe #
      iapply zapLoggerOk_orNil; iexact Hzlg
    (try wp_auto)
    iapply HΦ
    iframe Hss
    -- the snapshot directory's spine taken apart: the member claim and spine whole again
    rw [hsd]
    icases Fs.osCallPerm_unchild R _ go!"snap" _ jm 1 $$ Hp2 Hc with ⟨Hp2, Hc⟩
    icases Fs.osPathS_unchild R _ go!"snap" jm J c qm2 bootSnap.nameOk_snap $$ [HpJ Hp2] with
      ⟨%h'', Hp, Hmc, %hJ''⟩
    · iframe
    icases Fs.osNames_agree jm (.only [go!"snap"]) _ _ h'' h' $$ Hmc Hm2 with %he
    subst he
    ihave Hm := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) c q2 _).2 $$ [Hmc Hm2]
    · iframe
    rw [hq2, hqm2]
    iexists _, J, hJ, n
    iframe Hinv Hsh Hab Hp Hc Hm HLd HJ HLdJ Hcm
    ipureintro
    refine ⟨hJ'', (fun _ hp => nomatch hp), hn', hnl', (fun _ hp => nomatch hp), (fun _ => hJ4), hJn _,
      (fun b hb => ?_), hJn _⟩
    rw [hJn b] at hb; simp at hb
  · -- a found snapshot directory: `TouchDirAll`'s `.dir` arm, the probe lent by `LdJ`
    wp_start as ⟨#Hzlg, %hqr, #Hinv, #Hsh, #Hab, Hp, Hc, Hm, HLd, #HLm, Hpre, #Hnl⟩
    isimp only [bootSnapPre] at Hpre
    icases Hpre with ⟨%hpre, HJ0, HLdJ0, Htmp⟩
    obtain ⟨hjs, honly, -⟩ := hpre
    wp_auto
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamedSuffix Hcf "F"
    ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
    · iPkgInit
    ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
    · iPkgInit
    have Hlen : cfg.DataDir'.length < 2 ^ 60 := Hlen0
    have Hslen : (config.snapDirOf cfg.DataDir').length < 2 ^ 60 := by
      have := (config.snapDirOf_fits Hfits').2; have := Hfits'.1; omega
    icases bootSnap.osPathS_cleanAbs_k R _ _ jm $$ Hp with ⟨Hp, %hcl⟩
    have hsd := bootSnap.snapDirOf_child' hcl
    -- (#92 item 7) the member claim's log bound, which `TouchDirAll`'s parent `syncDir` commits; `member/snap` is not
    -- a root, and the file system cannot fail on it (`theFs`'s `FsNoErrAll`)
    imod Fs.osNames_next R jm _ _ hm CoPset.subseteq_top $$ Hsh Hm with ⟨Hm, #Hlbm1⟩
    -- (D31) and the caller's log bound `nl`
    ihave #Hlbm : Fs.osLogLb (max nl hm.next) $$ []
    · rcases Nat.le_total nl hm.next with hle | hle
      · rw [Nat.max_eq_right hle]; iexact Hlbm1
      · rw [Nat.max_eq_left hle]; iexact Hnl
    icases bootSnap.osPathS_child_notRoot R _ go!"snap" _ jm $$ Hp with ⟨Hp, %hnr⟩
    rw [← hsd] at hnr
    have hfne : Fs.FsNoErrAt (config.snapDirOf cfg.DataDir') := by
      obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
      refine ⟨⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩, ?_⟩
      have := (config.snapDirOf_fits Hfits').2; have := Hfits'.1
      exact ⟨by omega, (config.snapDirOf_fits Hfits').1⟩
    obtain ⟨c, hcq, hcm⟩ := bootSnap.qp_below2 q qm
    obtain ⟨q2, hq2⟩ := Qp_split_lt c q hcq
    obtain ⟨qm2, hqm2⟩ := Qp_split_lt c qm hcm
    -- a spine to the found directory out of a fraction `c` of the member claim and spine
    ihave Hm' : Fs.osNames jm (.only [go!"snap"]) (DFrac.own (c + q2)) hm $$ [Hm]
    · rw [hq2]; iexact Hm
    icases (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) c q2 hm).1 $$ Hm' with ⟨Hmc, Hm2⟩
    ihave Hp' : Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own (c + qm2)) jm $$ [Hp]
    · rw [hqm2]; iexact Hp
    icases (Fs.osPathS_frac (GF := GF) R _ c qm2 jm).1 $$ Hp' with ⟨Hpc, Hp2⟩
    icases Fs.osCallPerm_child R _ go!"snap" _ jm 1 $$ Hp2 Hc with ⟨Hp2, Hc⟩
    ihave HpJ := Fs.osPathS_child R _ go!"snap" (DFrac.own c) jm js0 hm bootSnap.nameOk_snap hjs $$ Hpc Hmc
    rw [← hsd]
    ihave #HLJ := bootSnap.lendMk_dir jm (.only [go!"snap"]) r go!"snap" Ld LdJ js0 $$ HLm
    -- `TouchDirAll(cfg.Logger, cfg.SnapDir())`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
    · iframe DataDirF
    have hT1 := hTouch cfg.Logger' R (config.snapDirOf cfg.DataDir') (.dir js0 (max nl hm.next)) (DFrac.own c) 1 (.except [])
      (1 : Qp).half (1 : Qp).half hs0 (LdJ js0) (fun _ _ => iprop(True)) Hslen (Qp.half_add_half 1)
      (by simp [Fs.NameSet.Mem])
    simp only [TouchAt.ino, TouchAt.base] at hT1
    wp_apply hT1 $$ [HpJ Hc HJ0 HLdJ0 Htmp] as %terr ⟨#Hrdt, HpJ, Hc, %h', HJ, HLdJ, -, %hpost, Hcw⟩
    · iframe HpJ Hc HJ0 HLdJ0 Htmp; iframe #
    obtain ⟨hok, hrest⟩ := hpost
    cases terr with
    | ok ti =>
      wp_auto
      wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD2
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hFatal as %r Hf
      · iframe #
      iexfalso; iexact Hf
    | nil =>
    have htouch : h'.cur !! go!".touch" = none := hok rfl
    have hpresent : ∀ s, (h'.cur !! s).isSome → s ∈ snap.snapDirNames ∨ s = go!".touch" := by
      intro s hs
      by_cases ht : s = go!".touch"
      · exact Or.inr ht
      · left
        rw [hrest s ht] at hs
        have h1 := honly s hs
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
        rcases h1 with h1 | h1
        · exact absurd h1 ht
        · rw [h1]; decide
    wp_auto
    -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), tmp)`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
    · iframe DataDirF
    wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R js0 (DFrac.own c) 1
        (DFrac.own (1 : Qp).half) h') $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
    · iframe HpJ Hc HJ; iframe #
      iintro !> %s %hs %Φ'
      iintro !> - HΦ'
      wp_auto
      wp_apply hPre
      (try wp_auto)
      iapply HΦ'
      ipureintro
      refine Bool.eq_false_iff.2 (fun hd => ?_)
      rcases hpresent s hs with hs' | rfl
      · exact bootSnap.snapDirNames_not_tmp hs' (of_decide_eq_true hd)
      · exact absurd (of_decide_eq_true hd) (by decide)
    (try wp_auto)
    wp_join (iprop(True) : IProp GF) with [err] as -
    all_goals try (ipureintro; trivial)
    · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hError
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), db.tmp)`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
    · iframe DataDirF
    wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R js0 (DFrac.own c) 1
        (DFrac.own (1 : Qp).half) h') $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
    · iframe HpJ Hc HJ; iframe #
      iintro !> %s %hs %Φ'
      iintro !> - HΦ'
      wp_auto
      wp_apply hLower as %r %hr
      (try wp_auto)
      wp_apply hPre
      (try wp_auto)
      iapply HΦ'
      ipureintro
      refine Bool.eq_false_iff.2 (fun hd => ?_)
      rcases hpresent s hs with hs' | rfl
      · have hl := bootSnap.snapDirNames_lower hs'
        have hrs := (hr s hl).2 (bootSnap.lowersTo_self s hl)
        subst hrs
        exact bootSnap.snapDirNames_not_dbtmp hs' (of_decide_eq_true hd)
      · have hl : strings.lowerWord go!".touch" := by decide
        have hrs := (hr _ hl).2 (bootSnap.lowersTo_self _ hl)
        subst hrs
        exact absurd (of_decide_eq_true hd) (by decide)
    (try wp_auto)
    wp_join (iprop(True) : IProp GF) with [err] as -
    all_goals try (ipureintro; trivial)
    · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hError
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), .snap)`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
    · iframe DataDirF
    wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R js0 (DFrac.own c) 1
        (DFrac.own (1 : Qp).half) h') $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
    · iframe HpJ Hc HJ; iframe #
      iintro !> %s %hs %Φ'
      iintro !> - HΦ'
      wp_auto
      wp_apply hLower as %r %hr
      (try wp_auto)
      wp_apply hSuf
      (try wp_auto)
      iapply HΦ'
      ipureintro
      refine Bool.eq_false_iff.2 (fun hd => ?_)
      rcases hpresent s hs with hs' | rfl
      · have hl := bootSnap.snapDirNames_lower hs'
        have hrs := (hr s hl).2 (bootSnap.lowersTo_self s hl)
        subst hrs
        exact bootSnap.snapDirNames_not_snap hs' (of_decide_eq_true hd)
      · have hl : strings.lowerWord go!".touch" := by decide
        have hrs := (hr _ hl).2 (bootSnap.lowersTo_self _ hl)
        subst hrs
        exact absurd (of_decide_eq_true hd) (by decide)
    (try wp_auto)
    wp_join (iprop(True) : IProp GF) with [err] as -
    · wp_apply hInfo
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
      · iframe DataDirF
      wp_apply hStr as %f0 -
      wp_apply hErr as %f1 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hError
      · iframe #
      wp_join_done
      try (ipureintro; trivial)
    -- (#92 item 7) the member claim's entries committed by `TouchDirAll`'s `syncDir` of the member directory
    have hpre : (GoInterface.nil : GoInterface) = interface.nil ∧ Fs.FsNoErrAt (config.snapDirOf cfg.DataDir') ∧
        ∀ j, (config.snapDirOf cfg.DataDir', j) ∉ R := ⟨rfl, hfne, hnr⟩
    ihave #Hcm := Hcw $$ %hpre
    -- `snap.New(cfg.Logger, cfg.SnapDir())`
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDn
    · iframe DataDirF
    wp_apply (hNew cfg.Logger' (config.snapDirOf cfg.DataDir') ⟨cfg.DataDir', rfl⟩) as %ss #Hss
    · iframe #
      iapply zapLoggerOk_orNil; iexact Hzlg
    (try wp_auto)
    iapply HΦ
    iframe Hss
    -- the snapshot directory's spine taken apart: the member claim and spine whole again
    rw [hsd]
    icases Fs.osCallPerm_unchild R _ go!"snap" _ jm 1 $$ Hp2 Hc with ⟨Hp2, Hc⟩
    icases Fs.osPathS_unchild R _ go!"snap" jm js0 c qm2 bootSnap.nameOk_snap $$ [HpJ Hp2] with
      ⟨%h'', Hp, Hmc, %hJ''⟩
    · iframe
    icases Fs.osNames_agree jm (.only [go!"snap"]) _ _ h'' hm $$ Hmc Hm2 with %he
    subst he
    ihave Hm := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) c q2 _).2 $$ [Hmc Hm2]
    · iframe
    rw [hq2, hqm2]
    iexists _, js0, h', max nl h''.next
    iframe Hinv Hsh Hab Hp Hc Hm HLd HJ HLdJ Hcm
    ipureintro
    refine ⟨hJ'', (fun p hp => by cases hp; rfl), Nat.le_max_right _ _, Nat.le_max_left _ _, (fun _ _ => rfl),
      (fun hp => nomatch hp),
      htouch, (fun b hb => ?_), hrest go!"db" (by decide)⟩
    by_cases ht : b = go!".touch"
    · rw [ht] at hb; rw [htouch] at hb; simp at hb
    · rw [hrest b ht] at hb
      exact honly b hb

theorem bootstrapSnapshot.wp_proof
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.specErr errReadable (GF := GF) (hG := hG))
    (hRemove : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hClean : bootstrapSnapDirClean.spec (GF := GF) (hG := hG))
    (hCleanO : bootstrapSnapDirCleanOpen.spec (GF := GF) (hG := hG))
    (hLower : strings.ToLower.spec (GF := GF) (hG := hG))
    (hPre : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (hSuf : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG)) :
    bootstrapSnapshot.spec (GF := GF) (hG := hG) := by
  intro cfg m
  cases m with
  | restart γd img Rm C =>
    exact bootSnap.restartArm hSnapDir hNew hFatal hError hInfo hStr hErr hClean hCleanO hLower hPre hSuf cfg γd img Rm C
  | held H γd img Rm =>
    intro Hlen0 _Hfits
    try dsimp only
    iintro %Φ ⟨#Hpkg, #Hzlg, %hC, Hsd, Hab⟩ HΦ
    wp_apply (bootstrapSnapshot.wp_proofHeldArm hSnapDir hNew hFatal hError hInfo hStr hErr hLower hPre hSuf cfg H hC γd img Rm Hlen0)
      $$ [Hsd Hab] as %ss ⟨#Hss, -, Hsd⟩
    · iframe Hab; iframe #
      iintro - Hnc; imodintro; iframe Hnc Hsd
    iapply HΦ
    iframe Hss Hsd
  | lent R jm qm hm sn nl q r Ld LdJ =>
    exact bootSnap.lentArm hSnapDir hTouch hRemove hNew hFatal hError hInfo hStr hErr hLower hPre hSuf cfg R jm qm hm
      sn nl q r Ld LdJ

/-- (bsnap, 2026-12-11) **`bootstrapSnapshot(cfg)` at a restart over the snapshot directory's prefix**
(`bootstrapSnapshot.specRestartPre`): `bootSnap.restartArm`'s proof at the prefix alone, over the proved
`bootstrapSnapDirClean.spec` (no `bootstrapSnapDirCleanOpen.spec`). -/
theorem bootSnap.restartArmPre
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hClean : bootstrapSnapDirClean.spec (GF := GF) (hG := hG))
    (hLower : strings.ToLower.spec (GF := GF) (hG := hG))
    (hPre : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (hSuf : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (C : IProp GF) :
    cfg.DataDir'.length < 2 ^ 60 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∗ backend.onFs Fs.osAboveInv) }}
      (App (Val (@! bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss;
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C }} := by
  intro Hlen0
  -- a restart: the snapshot directory's prefix by `bootstrapSnapDirClean.spec`, then `snap.New`
  try dsimp only
  wp_start as ⟨#Hzlg, Hsd0, Hab⟩
  -- (F1 option 2, 2026-12-04) the handle, the prefix's (`b`, a crash image's) or the open one (a graceful stop's),
  -- and the prefix's two triples over it: `bootstrapSnapDirClean.spec` or the graceful route's named `?` law
  -- (2026-12-04) the prefix's handle carries the snapshot directory's length bound (`bootstrapSnapDirClean.spec`)
  have hsdl : (config.snapDirOf cfg.DataDir').length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax := by
    have hl := path.joinModel_triple_length cfg.DataDir' go!"member" go!"snap" (by decide) (by decide)
    have hl0 : cfg.DataDir'.length < 2 ^ 60 := Hlen0
    unfold config.snapDirOf
    simp [_root_.Perennial.strings.joinMax] at hl ⊢; omega
  ihave Hsd : iprop(∃ b : Bool, ⌜b = true⌝ ∗ cond b (iprop(snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∗
        ⌜(config.snapDirOf cfg.DataDir').length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝))
      iprop(False)) $$ [Hsd0]
  · iexists true; simp only [cond_true]; isplitr; · ipureintro; trivial
    iframe Hsd0; ipureintro; exact hsdl
  icases Hsd with ⟨%b, %hb, Hsd⟩
  have hC : bootstrapSnapDirClean.specAt (GF := GF) (hG := hG)
      (fun sd γd img Rm => cond b (iprop(snapDirPre sd γd img Rm C ∗
        ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝)) iprop(False)) := by
    subst hb; exact hClean C
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
  · iPkgInit
  ihave #Hstpkg : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := Hlen0
  -- `TouchDirAll(cfg.Logger, cfg.SnapDir())`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (hC.1 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm) $$ [Hab Hsd] as %terr ⟨#Hrdt, Hsd⟩
  · iframe Hab Hsd; iframe #
  cases terr with
  | ok ti =>
    wp_auto
    wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD2
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hFatal as %r Hf
    · iframe #
    iexfalso; iexact Hf
  | nil =>
  wp_auto
  -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), tmp)`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
  · iframe DataDirF
  wp_apply (hC.2 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm _) $$ [Hsd] as %rerr Hsd
  · iframe Hsd; iframe #
    iintro !> %s %Φ'
    iintro !> - HΦ'
    wp_auto
    wp_apply hPre
    (try wp_auto)
    iapply HΦ'
    ipureintro
    intro hd
    refine ⟨fun hs => bootSnap.snapDirNames_not_tmp hs (of_decide_eq_true hd), ?_⟩
    rintro rfl
    exact absurd (of_decide_eq_true hd) (by decide)
  (try wp_auto)
  wp_join (iprop(True) : IProp GF) with [err] as -
  all_goals try (ipureintro; trivial)
  · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hError
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), db.tmp)`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
  · iframe DataDirF
  wp_apply (hC.2 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm _) $$ [Hsd] as %rerr Hsd
  · iframe Hsd; iframe #
    iintro !> %s %Φ'
    iintro !> - HΦ'
    wp_auto
    wp_apply hLower as %r %hr
    (try wp_auto)
    wp_apply hPre
    (try wp_auto)
    iapply HΦ'
    ipureintro
    intro hd
    refine ⟨fun hs => ?_, ?_⟩
    · have hl := bootSnap.snapDirNames_lower hs
      have hrs := (hr s hl).2 (bootSnap.lowersTo_self s hl)
      subst hrs
      exact bootSnap.snapDirNames_not_dbtmp hs (of_decide_eq_true hd)
    · rintro rfl
      have hl : strings.lowerWord go!".touch" := by decide
      have hrs := (hr _ hl).2 (bootSnap.lowersTo_self _ hl)
      subst hrs
      exact absurd (of_decide_eq_true hd) (by decide)
  (try wp_auto)
  wp_join (iprop(True) : IProp GF) with [err] as -
  all_goals try (ipureintro; trivial)
  · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hError
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), .snap)`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
  · iframe DataDirF
  wp_apply (hC.2 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm _) $$ [Hsd] as %rerr Hsd
  · iframe Hsd; iframe #
    iintro !> %s %Φ'
    iintro !> - HΦ'
    wp_auto
    wp_apply hLower as %r %hr
    (try wp_auto)
    wp_apply hSuf
    (try wp_auto)
    iapply HΦ'
    ipureintro
    intro hd
    refine ⟨fun hs => ?_, ?_⟩
    · have hl := bootSnap.snapDirNames_lower hs
      have hrs := (hr s hl).2 (bootSnap.lowersTo_self s hl)
      subst hrs
      exact bootSnap.snapDirNames_not_snap hs (of_decide_eq_true hd)
    · rintro rfl
      have hl : strings.lowerWord go!".touch" := by decide
      have hrs := (hr _ hl).2 (bootSnap.lowersTo_self _ hl)
      subst hrs
      exact absurd (of_decide_eq_true hd) (by decide)
  (try wp_auto)
  wp_join (iprop(True) : IProp GF) with [err] as -
  · wp_apply hInfo
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  · wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDe
    · iframe DataDirF
    wp_apply hStr as %f0 -
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hError
    · iframe #
    wp_join_done
    try (ipureintro; trivial)
  -- `snap.New(cfg.Logger, cfg.SnapDir())`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDn
  · iframe DataDirF
  -- (F1 option 2) the prefix's end (`snapDirPre_open`), or the open handle kept
  ihave Hsdo : iprop(|={⊤}=> snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C) $$ [Hsd]
  · irevert Hsd
    subst hb; simp only [cond_true]
    iintro ⟨Hsd, -⟩
    iapply (snapDirPre_openA _ _ _ _ C ⊤ CoPset.subseteq_top snapTmpN_snapDirN osShN_snapDirN_top)
    iexact Hsd
  imod Hsdo with ⟨#Hsdo, Ha, HC⟩
  wp_apply (hNew cfg.Logger' (config.snapDirOf cfg.DataDir') ⟨cfg.DataDir', rfl⟩) as %ss #Hss
  · iframe #
    iapply zapLoggerOk_orNil; iexact Hzlg
  (try wp_auto)
  iapply HΦ
  iframe Hss Hsdo Ha HC

/-- (bsnap, 2026-12-11) **`bootstrapSnapshot(cfg)` without the open handle's restart**
(`bootstrapSnapshot.specPre`): the `.lent` arm (`bootSnap.lentArm`) and the prefix's restart
(`bootSnap.restartArmPre`), over the proved `bootstrapSnapDirClean.spec` alone. -/
theorem bootstrapSnapshot.wp_proofPre
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.specErr errReadable (GF := GF) (hG := hG))
    (hRemove : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile.spec (GF := GF) (hG := hG))
    (hNew : snap.New.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hClean : bootstrapSnapDirClean.spec (GF := GF) (hG := hG))
    (hLower : strings.ToLower.spec (GF := GF) (hG := hG))
    (hPre : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (hSuf : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG)) :
    bootstrapSnapshot.specPre (GF := GF) (hG := hG) :=
  ⟨fun cfg R jm qm hm sn nl q r Ld LdJ =>
    bootSnap.lentArm hSnapDir hTouch hRemove hNew hFatal hError hInfo hStr hErr hLower hPre hSuf cfg R jm qm hm
      sn nl q r Ld LdJ,
   fun cfg γd img Rm C =>
    bootSnap.restartArmPre hSnapDir hNew hFatal hError hInfo hStr hErr hClean hLower hPre hSuf cfg γd img Rm C⟩

end proof

end EtcdGrove
end Perennial
