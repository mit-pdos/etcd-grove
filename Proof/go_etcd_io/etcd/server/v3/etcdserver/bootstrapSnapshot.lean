/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapshot.lean` (claim #34, stage 4,
2026-11-23), over `TouchDirAll`, `RemoveMatchFile` (of the new, empty directory), `cfg.SnapDir()`,
`snap.New` and zap's logging, at the program's file-extension instances (`backend.theFs`, which
`bootFs.dirFresh`'s `backend.onFs` names). The snapshot directory's names are carved by
`bootSnap.snapDir_carve` (`BootSnapCarve.lean`), the rest of its names into the directory's right
(`snap.snapDirOwn`, claim #34, 2026-11-23). Lean-first.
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
public import Spec.strings.ToLower
public import Perennial.Spec.strings.HasPrefix
public import Perennial.Spec.strings.HasSuffix
public import GooseLang.Ext.Fs.TreeSharedRoots
public import Proof.path.CleanIdem

@[expose] public section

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
functions, not for interfaces: `notes/perennial-changes.md`). -/
instance (priority := high) go_eq_interface_nil_r (elems : List go.InterfaceElem) (i : GoInterface) :
    ⟦GoOp GoEquals (go.InterfaceType elems), (#i, #interface.nil)⟧ ⤳[under]
      #(decide (i = interface.nil)) := by
  have h := go.go_eq_interface (elems := elems) i interface.nil
  cases i <;> simpa using h

theorem bootstrapSnapshot.wp_proof
    (hSnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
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
  intro cfg fresh γd img Rm Hfits Hlen0
  cases fresh
  · -- a restart: the snapshot directory's prefix by `bootstrapSnapDirClean.spec`, then `snap.New`
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_start as ⟨#Hzlg, Hsd0, Hab⟩
    -- (F1 option 2, 2026-12-04) the handle, the prefix's (`b`, a crash image's) or the open one (a graceful stop's),
    -- and the prefix's two triples over it: `bootstrapSnapDirClean.spec` or the graceful route's named `?` law
    -- (2026-12-04) the prefix's handle carries the snapshot directory's length bound (`bootstrapSnapDirClean.spec`)
    have hsdl : (config.snapDirOf cfg.DataDir').length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax := by
      have hl := path.joinModel_triple_length cfg.DataDir' go!"member" go!"snap" (by decide) (by decide)
      have hl0 : cfg.DataDir'.length < 2 ^ 60 := Hlen0
      unfold config.snapDirOf
      simp [_root_.Perennial.strings.joinMax] at hl ⊢; omega
    ihave Hsd : iprop(∃ b : Bool, cond b (iprop(snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm ∗
          ⌜(config.snapDirOf cfg.DataDir').length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝))
        (snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm)) $$ [Hsd0]
    · icases Hsd0 with (Hsd0 | Hsd0)
      · iexists true; simp only [cond_true]; iframe Hsd0; ipureintro; exact hsdl
      · iexists false; simp only [cond_false]; iexact Hsd0
    icases Hsd with ⟨%b, Hsd⟩
    have hC : bootstrapSnapDirClean.specAt (GF := GF) (hG := hG)
        (fun sd γd img Rm => cond b (iprop(snapDirPre sd γd img Rm ∗
          ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝)) (snapDirInvH sd γd img Rm)) := by
      cases b
      · exact hCleanO
      · exact hClean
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
    wp_apply (hC.1 cfg.Logger' (config.snapDirOf cfg.DataDir') γd img Rm) $$ [Hab Hsd] as %terr Hsd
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
    ihave Hsdo : iprop(|={⊤}=> snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) $$ [Hsd]
    · irevert Hsd
      cases b <;> simp only [cond_true, cond_false]
      · iintro Hsd; imodintro; iexact Hsd
      · iintro ⟨Hsd, -⟩; iapply (snapDirPre_open _ _ _ _ ⊤ CoPset.subseteq_top); iexact Hsd
    imod Hsdo with #Hsdo
    wp_apply (hNew cfg.Logger' (config.snapDirOf cfg.DataDir') ⟨cfg.DataDir', rfl⟩) as %ss #Hss
    · iframe #
      iapply zapLoggerOk_orNil; iexact Hzlg
    (try wp_auto)
    iapply HΦ
    iframe Hss Hsdo
  have Hfits := Hfits rfl
  simp only [↓reduceIte]
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [bootFs.dirFresh, backend.onFs_none hfs]
    wp_start as ⟨-, H, -⟩
    iexfalso; iexact H
  simp only [bootFs.dirFresh, bootFs.dataLeft, snapFreeAll, backend.fileFree, backend.fileFreeDur, snap.snapDirOwn,
    snap.snapDirOwnAt, srvRestartDirs, bootFs.restartDir, backend.onFs_some hfs]
  wp_start as ⟨#Hzlg, Hdf, Hdl⟩
  icases Hdf with ⟨%R, %j, %h, ⟨%hclean, %hmlen, %hcur⟩, #Hinv, #Hsh, #Hab, Hp, Hc, Hn⟩
  -- (AR-10 graceful rows, 2026-12-03) the data directory's leftover (`bootFs.dataLeft`)
  icases Hdl with ⟨%R', %Jd, %dqd, %hJd, ⟨%hdclean, %hdlen, %hdn⟩, #Hsh', Hpd, Hnd⟩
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
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := by have := Hfits.1; omega
  have hsd := bootSnap.snapDirOf_child hclean
  have Hslen : (config.snapDirOf cfg.DataDir').length < 2 ^ 60 := by
    have := (config.snapDirOf_fits Hfits).2; have := Hfits.1; omega
  -- `TouchDirAll(cfg.Logger, cfg.SnapDir())`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  imod Fs.osNames_split R j (.except []) [go!"snap"] h CoPset.subseteq_top $$ Hsh Hn with ⟨Hs, Hn⟩
  have hb : (Fs.NameSet.except []).inter [go!"snap"] = .only [go!"snap"] := by
    simp [Fs.NameSet.inter]
  rw [hb]
  -- (AR-10 graceful rows, 2026-12-03) the member directory's `.touch`, split off the rest of its names, for its
  -- `bootFs.restartDir`
  imod Fs.osNames_split R j ((Fs.NameSet.except []).diff [go!"snap"]) [go!".touch"]
    (h.restrict j ((Fs.NameSet.except []).diff [go!"snap"])) CoPset.subseteq_top $$ Hsh Hn with ⟨Hmt, -⟩
  have hb2 : ((Fs.NameSet.except []).diff [go!"snap"]).inter [go!".touch"] = .only [go!".touch"] := by
    first
      | decide
      | simp [Fs.NameSet.inter, Fs.NameSet.diff]
      | (simp [Fs.NameSet.inter, Fs.NameSet.diff]; decide)
  rw [hb2]
  -- (hNS H7, N2 B1) `TouchDirAll.spec`'s `.absent` case at `snap`'s whole claim: the call lends itself the other
  -- halves (`osNamesLendMk_own`) and joins them back
  imod Fs.osNames_restrictCur R j (.only [go!"snap"]) _ _ CoPset.subseteq_top $$ Hsh Hs with ⟨Hs, %hrc⟩
  icases (Fs.osNames_join j _ _ _ _ (Qp.half_add_half 1)).2 $$ Hs with ⟨Hsq, Hsr⟩
  ihave #HLm := osNamesLendMk_own (GF := GF) j (.only [go!"snap"]) (1 : Qp).half go!"snap"
    (by simp [Fs.NameSet.Mem])
  have hT1 := hTouch cfg.Logger' R (config.snapDirOf cfg.DataDir')
    (.absent j (path.joinModel [cfg.DataDir', go!"member"]) go!"snap") (DFrac.own 1) 1 (.only [go!"snap"])
    (1 : Qp).half (1 : Qp).half (h.restrict j (.only [go!"snap"]))
    (fun h' => iprop(Fs.osNames j (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h' ∗
      ⌜Fs.restrictN (.only [go!"snap"]) h'.cur = h'.cur⌝))
    (fun J hJ => Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ) Hslen (Qp.half_add_half 1)
    ⟨hsd, bootSnap.nameOk_snap, rfl, bootSnap.restrictN_none _ _ hcur _, 1, rfl⟩
  simp only [TouchAt.ino, TouchAt.base] at hT1
  wp_apply hT1 $$ [Hp Hc Hsq Hsr] as %terr ⟨-, Hp, Hc, %h', Hsq, ⟨Hsr, -⟩, Hr⟩
  · iframe Hp Hc Hsq Hsr; iframe #; ipureintro; exact hrc
  ihave Hs := (Fs.osNames_join j _ _ _ h' (Qp.half_add_half 1)).1 $$ [Hsq Hsr]
  · iframe
  icases Hr with (⟨%Hne, -⟩ | ⟨%Heq, %hJ, %J, %n, ⟨%hJ1, -, -, %hJ3, %hJ4⟩, HJq, HJr, #Hcm⟩)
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
  ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
  · iframe
  wp_auto
  -- (AR-10 graceful rows, 2026-12-03) half the call permission and half the spine kept for the two directories'
  -- `bootFs.restartDir`s; the snapshot directory takes the other halves
  have hsC := (Fs.osCallPerm_split (GF := GF) (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"]))
    (1 : Qp).half (1 : Qp).half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ Hc with ⟨Hc, Hck⟩
  icases Fs.osCallPerm_child R _ go!"snap" _ j (1 : Qp).half $$ Hp Hc with ⟨Hp, Hc⟩
  have hsP := (Fs.osPathS_frac (GF := GF) R (path.joinModel [cfg.DataDir', go!"member"])
    (1 : Qp).half (1 : Qp).half j).1
  rw [Qp.half_add_half] at hsP
  icases hsP $$ Hp with ⟨Hp, Hpm⟩
  have hsN := (Fs.osNames_frac (GF := GF) j (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half h').1
  rw [Qp.half_add_half] at hsN
  icases hsN $$ Hs with ⟨Hs, -⟩
  ihave HpJ := Fs.osPathS_child R _ go!"snap" (DFrac.own (1 : Qp).half) j J h' bootSnap.nameOk_snap hJ1 $$ Hp Hs
  rw [← hsd]
  have hJn : ∀ b, hJ.cur !! b = none := fun b => by rw [hJ3]; rfl
  -- `RemoveMatchFile(cfg.Logger, cfg.SnapDir(), tmp)`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDr
  · iframe DataDirF
  wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R J (DFrac.own (1 : Qp).half) (1 : Qp).half
      (DFrac.own 1) hJ hJn) $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
  · iframe HpJ Hc HJ; iframe #
  (try wp_auto)
  -- the branches: `err == nil` first (the split is on `decide (err = nil)`), then `err != nil`, which
  -- reads `err` again (`zap.Error(err)`)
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
  wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R J (DFrac.own (1 : Qp).half) (1 : Qp).half
      (DFrac.own 1) hJ hJn) $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
  · iframe HpJ Hc HJ; iframe #
  (try wp_auto)
  -- the branches: `err == nil` first (the split is on `decide (err = nil)`), then `err != nil`, which
  -- reads `err` again (`zap.Error(err)`)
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
  wp_apply (hRemove cfg.Logger' (config.snapDirOf cfg.DataDir') _ R J (DFrac.own (1 : Qp).half) (1 : Qp).half
      (DFrac.own 1) hJ hJn) $$ [HpJ Hc HJ] as %rerr ⟨HpJ, Hc, HJ⟩
  · iframe HpJ Hc HJ; iframe #
  (try wp_auto)
  -- the branches: `err == nil` first (the split is on `decide (err = nil)`), then `err != nil`, which
  -- reads `err` again (`zap.Error(err)`)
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
  -- the snapshot directory's claims
  imod bootSnap.snapDir_carve R cfg.DataDir' J (1 : Qp).half (1 : Qp).half hJ n Hfits hJn hJ4
    $$ Hinv Hsh Hcm HpJ Hc HJ with ⟨Hdb, ⟨%F, %hF, HF⟩, %q', %qc', %h', Hp', Hc', Hrest, %hcur', %hnd'⟩
  -- (AR-10 graceful rows, 2026-12-03) the two directories' `bootFs.restartDir`s: the data directory's leftover is at
  -- the member directory's roots (the shared invariants agree, at the next step), and the kept call permission is
  -- split between them (the data directory's key is the member directory's: one root)
  iapply Fs.wp_osSharedAgree (L := hG.goose_localGS) R R' _ rfl CoPset.subseteq_top _ $$ Hsh Hsh'
  iintro %hR
  subst R'
  have hsK := (Fs.osCallPerm_split (GF := GF) (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"]))
    (1 : Qp).half.half (1 : Qp).half.half).1
  rw [Qp.half_add_half] at hsK
  icases hsK $$ Hck with ⟨Hck, Hckd⟩
  have hmem := bootSnap.memberDir_child hdclean
  ihave Hckd : Fs.osCallPerm (Fs.callKey R (Fs.child cfg.DataDir' go!"member")) (1 : Qp).half.half $$ [Hckd]
  · iapply Fs.osCallPerm_congr _ (congrArg (Fs.callKey R) hmem) $$ Hckd
  icases Fs.osCallPerm_unchild R cfg.DataDir' go!"member" dqd Jd _ $$ Hpd Hckd with ⟨Hpd, Hckd⟩
  -- `snap.New(cfg.Logger, cfg.SnapDir())`
  wp_apply (hSnapDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDDn
  · iframe DataDirF
  wp_apply (hNew cfg.Logger' (config.snapDirOf cfg.DataDir') ⟨cfg.DataDir', rfl⟩) as %ss #Hss
  · iframe #
    iapply zapLoggerOk_orNil; iexact Hzlg
  (try wp_auto)
  iapply HΦ
  iframe Hss Hdb
  isplitl [HF]
  · iexists F
    iframe HF
    ipureintro
    exact hF
  isplitl [Hp' Hc' Hrest]
  · iexists J, h', config.snapDirOf cfg.DataDir', R, q', qc', n
    iframe Hinv Hsh Hp' Hc' Hrest Hcm
    ipureintro
    refine ⟨rfl, (fun b hb ht K hK J' h => by rw [hnd' b hb ht K hK] at h; cases h), fun b hb K hK hne => ?_⟩
    by_cases ht : b = go!".touch"
    · subst ht; decide
    · exact absurd (hnd' b hb ht K hK) hne
  isplitl [Hpd Hckd Hnd]
  · iexists R, Jd, dqd, hJd, (1 : Qp).half.half
    iframe Hpd Hckd Hnd; iframe #
    isplitr
    · ipureintro; exact hdlen
    ileft; ipureintro; exact hdn
  iexists R, j, DFrac.own (1 : Qp).half,
    ((h.restrict j ((Fs.NameSet.except []).diff [go!"snap"])).restrict j (.only [go!".touch"])), (1 : Qp).half.half
  iframe Hpm Hck Hmt; iframe #
  isplitr
  · ipureintro; omega
  ileft; ipureintro
  exact bootSnap.restrictN_none _ _ (bootSnap.restrictN_none _ _ hcur) _

end proof

end EtcdGrove
end Perennial
