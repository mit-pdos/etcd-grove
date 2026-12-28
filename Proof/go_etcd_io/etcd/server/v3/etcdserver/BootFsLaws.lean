/-
**`bootstrap`'s file-system laws over the WAL's sealed slot** (claim #34, 2026-11-23;
`BootParts.lean`'s header). `wal.bootRes` is sealed (`WalApi.lean`); the laws open it through its
API law `wal.bootRes_iff` (no `import all` of the slot's module): `bootFs.touchData.law` from
`TouchDirAll.spec`'s `.dir` case (at every file-extension instance: the slot's data area names its own);
`bootFs.touchMember.law` from its `.absent` case (2026-12-28);
`bootFs.walExist.law` from `wal.Exist.spec` at the WAL area's instances (2026-11-23).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import GooseLang.Ext.Fs.TreeShared
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootFs.touchData.law`** from `TouchDirAll.spec`'s `.dir` case at every file-extension instance: the
data area's directory is a root, its spine, its root's call permission and its whole claim held, so `TouchDirAll` runs
on it with half the claim, lending itself the other half (`osNamesLend_own`); on success `.touch` is absent again and
no other name changed, so the claim, joined back, names no entry: the start again. -/
theorem bootFs.touchData_law_holds
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG)) :
    bootFs.touchData.law (GF := GF) := by
  intro cfg lg
  iintro %Φ ⟨#Hpkg, #Hlg, Hb⟩ HΦ
  icases (wal.bootRes_iff cfg).1 $$ Hb with ⟨%hw, Hma⟩
  iunfold memberAreasFresh at Hma
  icases Hma with ⟨%a, Hw, %j, %h, %hp, #Hos, #Hsh, #Hab, Hp, Hperm, Hn⟩
  obtain ⟨hdR, hdr, hcl, hlen, hemp⟩ := hp
  letI := a.ext; letI := a.semOk; letI := a.has
  icases (Fs.osNames_join j (.except []) _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  ihave #HL := osNamesLend_own (GF := GF) j (.except []) (1 : Qp).half (touchOk j)
  -- (#92 item 7) the `.dir` arm's log bound: the trivial one (its commit bound is not used here)
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg a.R cfg.DataDir' (.dir j 0) (DFrac.own 1) 1 (.except []) (1 : Qp).half (1 : Qp).half h
    (fun h' => Fs.osNames j (.except []) (DFrac.own (1 : Qp).half) h') (fun _ _ => iprop(emp)) (by omega)
    (Qp.half_add_half 1) (by simp [Fs.NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_fupd
  wp_apply hT1 $$ [Hp Hperm Hq Hr]
  · iframe; iframe #
    rw [show h.cur !! go!".touch" = none from hemp _]
    unfold WalFs.tmpEnt; iempintro
  iintro %err ⟨#Hfe, Hp, Hperm, %hT', Hq, Hr, -, %hTn', -⟩
  cases err with
  | ok e =>
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    ihave HM := (Fs.osNames_join j _ _ _ hT' (Qp.half_add_half 1)).1 $$ [Hq Hr]
    · iframe
    imodintro
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iapply (wal.bootRes_iff cfg).2
    isplitr
    · ipureintro; exact hw
    iunfold memberAreasFresh
    iexists a
    iframe Hw
    iexists j, hT'
    iframe Hos Hsh Hab Hp Hperm HM
    ipureintro
    refine ⟨hdR, hdr, hcl, hlen, fun c => ?_⟩
    by_cases hc : c = go!".touch"
    · subst hc; exact hTn'.1 rfl
    · rw [hTn'.2 c hc]; exact hemp c

/-- **The member directory made in a fresh data directory `d`** (`TouchDirAll.spec`'s `.absent` case, at the
program's file-extension instances): `d` a root of `R`, its spine, its root's call permission and its whole claim held,
none of its names an entry. The claim on `member` is split off and `TouchDirAll` runs on half of it, lending itself
the other half (`osNamesLendMk_own`); on success the new directory's halves joined are its whole claim, empty
(`bootFs.dirFresh`: `d`'s spine and call permission extended to it), and the claim on `d`'s `.touch`, split off before
the call, with a spine to the root `d` (`Fs.osPathS_root`), is `bootFs.dataLeft`. -/
theorem bootFs.touchMember_core
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [backend.FsNoErrAll]
    (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (lg : Loc) (R : Fs.Roots) (d : GoString) (jd : Fs.Ino) (h : Fs.NamesH)
    (hdR : (d, jd) ∈ R) (hcl : cleanAbsPath d) (hfits : Fs.DirFits d) (hemp : ∀ b, h.cur !! b = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) jd ∗
        Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
        (Val #(path.joinModel [d, go!"member"])))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
        ⌜err = interface.nil⌝ ∗ bootFs.dirFresh (path.joinModel [d, go!"member"]) ∗ bootFs.dataLeft d }} := by
  have hnm : NameOk go!"member" := by unfold NameOk; decide
  have hjoin := bootSnap.memberDir_child hcl
  have hclM : cleanAbsPath (Fs.child d go!"member") := by
    obtain ⟨cs, hne, hok, rfl⟩ := hcl
    refine ⟨cs ++ [go!"member"], by simp, fun c hc => ?_, by simp [Fs.child, slashB]⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact hok c hc
    · rw [List.mem_singleton.1 hc]; unfold pathElemOk; decide
  have hlM : (Fs.child d go!"member").length < 4096 := by
    have h1 := hfits.1
    have h6 : (go!"member" : GoString).length = 6 := by decide
    simp only [Fs.child, List.length_append, List.length_cons, h6]
    omega
  simp only [bootFs.dirFresh, bootFs.dataLeft, backend.onFs_eq]
  rw [hjoin]
  iintro %Φ ⟨#Hpkg, #Hlg, #Hos, #Hsh, #Hab, Hp, Hperm, Hn⟩ HΦ
  imod Fs.osNames_split R jd (.except []) [go!"member"] h CoPset.subseteq_top $$ Hsh Hn with ⟨Hm, Hn⟩
  have hb1 : (Fs.NameSet.except []).inter [go!"member"] = .only [go!"member"] := by decide
  rw [hb1]
  imod Fs.osNames_split R jd ((Fs.NameSet.except []).diff [go!"member"]) [go!".touch"] _ CoPset.subseteq_top
    $$ Hsh Hn with ⟨Ht, -⟩
  have hb2 : ((Fs.NameSet.except []).diff [go!"member"]).inter [go!".touch"] = .only [go!".touch"] := by decide
  rw [hb2]
  imod Fs.osNames_restrictCur R jd (.only [go!"member"]) _ _ CoPset.subseteq_top $$ Hsh Hm with ⟨Hm, %hrc⟩
  icases (Fs.osNames_join jd _ _ _ _ (Qp.half_add_half 1)).2 $$ Hm with ⟨Hq, Hr⟩
  ihave #HL := osNamesLendMk_own (GF := GF) jd (.only [go!"member"]) (1 : Qp).half go!"member"
    (by simp [Fs.NameSet.Mem])
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg R (Fs.child d go!"member") (.absent jd d go!"member" 0) (DFrac.own 1) 1 (.only [go!"member"])
    (1 : Qp).half (1 : Qp).half (h.restrict jd (.only [go!"member"]))
    (fun h' => iprop(Fs.osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h' ∗
      ⌜Fs.restrictN (.only [go!"member"]) h'.cur = h'.cur⌝))
    (fun J hJ => Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ) (by omega) (Qp.half_add_half 1)
    ⟨rfl, hnm, rfl, bootSnap.restrictN_none _ _ hemp _, 1, rfl⟩
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_fupd
  wp_apply hT1 $$ [Hp Hperm Hq Hr] as %err ⟨-, Hp, Hperm, %h', Hq, ⟨Hr, -⟩, Hpost⟩
  · iframe Hp Hperm Hq Hr HL; iframe #
    ipureintro; exact hrc
  icases Hpost with (⟨%hne, Hfe, -, -⟩ | ⟨%heq, %hJ, %J, %n, %hJp, HJq, HJr, -⟩)
  · imodintro
    iapply HΦ
    ileft
    iframe Hfe
    ipureintro; exact hne
  ihave Hm := (Fs.osNames_join jd _ _ _ h' (Qp.half_add_half 1)).1 $$ [Hq Hr]
  · iframe
  ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
  · iframe
  icases Fs.osCallPerm_child R d go!"member" _ jd 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  ihave HpJ := Fs.osPathS_child R d go!"member" (DFrac.own 1) jd J h' hnm hJp.1 $$ Hp Hm
  imod Fs.osPathS_root R d jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
  imodintro
  iapply HΦ
  iright
  isplitr
  · ipureintro; exact heq
  isplitl [HpJ Hperm HJ]
  · iexists R, J, hJ
    iframe HpJ Hperm HJ; iframe #
    ipureintro
    exact ⟨hclM, hlM, fun b => by rw [hJp.2.2.2.2.1]; rfl⟩
  · iexists R, jd, DFrac.own 1, _
    iframe Hpd Ht; iframe #
    ipureintro
    exact ⟨hcl, by have := hfits.1; omega, bootSnap.restrictN_none _ _ (bootSnap.restrictN_none _ _ hemp) _⟩

/-- **`bootFs.touchMember.law`** from `TouchDirAll.spec`'s `.absent` case at every file-extension instance: the slot
opened, its instances are the program's (`HasExt.sem_eq`), so its steps do not fail either, and
`bootFs.touchMember_core` runs at them; the WAL's area untouched, the data directory a root of its roots
(`bootFs.walPart`). -/
theorem bootFs.touchMember_law_holds
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG)) :
    bootFs.touchMember.law (GF := GF) := by
  intro S ok has ne cfg lg hfits
  iintro %Φ ⟨#Hpkg, #Hlg, Hb⟩ HΦ
  icases (wal.bootRes_iff cfg).1 $$ Hb with ⟨%hw, Hma⟩
  iunfold memberAreasFresh at Hma
  icases Hma with ⟨%a, Hw, %j, %h, %hp, #Hos, #Hsh, #Hab, Hp, Hperm, Hn⟩
  obtain ⟨hdR, hdr, hcl, -, hemp⟩ := hp
  have hS : S = a.ext := has.sem_eq.symm.trans a.has.sem_eq
  have hne : @backend.FsNoErrAll a.ext := hS ▸ ne
  wp_apply (@bootFs.touchMember_core _ _ _ _ _ GF hG sem package_sem a.ext a.semOk a.has hne
      (@hT a.ext a.semOk a.has) lg a.R cfg.DataDir' j h hdR hcl hfits hemp) $$ [Hp Hperm Hn] as %err Hr
  · iframe; iframe #
  iapply HΦ
  icases Hr with (Hr | ⟨%heq, Hdf, Hdl⟩)
  · ileft; iexact Hr
  iright
  iframe Hdl
  isplitr
  · ipureintro; exact heq
  iunfold bootFs.memberDir
  iframe Hdf
  iunfold bootFs.walPart
  isplitr
  · ipureintro; exact hw
  iexists a
  iframe Hw
  ipureintro; exact ⟨j, hdR, hdr⟩

/-- **An update over the WAL directory `dir`, from `dir`'s own claim of no WAL** (`walAbsent`),
committed with the state unchanged: `wal.Exist`'s update on the fresh area. -/
theorem bootFs.walAbsent_au [W : WalFs.WalGS GF] (dir : GoString) (i : Nat) :
    WalFs.walAbsentI (W := W) dir i ⊢
      AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI (W := W) dir i o }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI (W := W) dir i o, COMM ⌜o = none⌝ ∗ WalFs.walAbsentI (W := W) dir i }> := by
  iintro Ha
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists none
  iunfold WalFs.walAbsentI at Ha
  iframe Ha
  isplit
  · iintro Hd
    imod Hclose with -
    imodintro
    iunfold WalFs.walAbsentI
    iexact Hd
  · iintro Hd
    imod Hclose with -
    imodintro
    isplitr
    · ipureintro; rfl
    iunfold WalFs.walAbsentI
    iexact Hd

/-- **`bootFs.walExist.law`** from `wal.Exist.spec` at the WAL area's file-extension instances: the
area holds no WAL (`walAbsent`, committed unchanged by `bootFs.walAbsent_au`), and the file system does
not fail on the WAL directory (`FsNoErrAt`: the area's I/O set covers every inode, `a.cov`, and the
directory by path, with its no-I/O-error and no-lock-error premises, `a.sat`/`a.satL`; the directory
fits, `a.fits`), so `Exist` answers `false` (`wal.Exist.spec`'s `o = none` arm), the area as it was. -/
theorem bootFs.walExist_law_holds
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr) :
    bootFs.walExist.law (GF := GF) := by
  intro cfg
  iintro %Φ ⟨#Hpkg, Hw⟩ HΦ
  iunfold bootFs.walPart at Hw
  icases Hw with ⟨%hdd, %a, Ha, %hgeo⟩
  iunfold walAreaFreshA at Ha
  icases Ha with ⟨%ha, #Hok, Hdur, Hp, Hres, Hperm, Hu, Hc, Habs⟩
  obtain ⟨hdir, hin, hcl, hpath⟩ := ha
  have hne : @Fs.FsNoErrAt a.ext a.dir :=
    ⟨⟨a.Sio, a.cov, a.sat, a.satL, fun p hp => hp ▸ hpath⟩,
      ⟨by have := a.fits.1; omega, a.fits.2⟩⟩
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  rw [hdd, ← hdir]
  iunfold WalFs.walAbsent at Habs
  icases (WalFs.walDirIs_inc (W := a.W) a.dir none).1 $$ Habs with ⟨%ia, Habs⟩
  ihave Hau := bootFs.walAbsent_au (W := a.W) a.dir ia $$ [Habs]
  · iunfold WalFs.walAbsentI; iexact Habs
  ihave Hau := (letI := a.ext; letI := a.semOk; letI := a.has; wal.Exist.au_nc (W := a.W) a.dir ia _) $$ Hau
  wp_apply (@hE a.ext a.semOk a.has a.W a.R a.jr a.r a.dir go!"wal" 1
      (fun o => iprop(⌜o = none⌝ ∗ WalFs.walAbsentI (W := a.W) a.dir ia)) ia hin hnm)
    $$ [Hp Hres Hperm Hu Hau] as %b ⟨Hp, Hres, Hperm, Hu, %o, ⟨%ho, Habs⟩, -, %hf⟩
  · iframe; iframe #
  subst ho
  have hb : b = false := hf rfl hne
  subst hb
  iapply HΦ
  iunfold bootFs.walPart
  isplitr
  · ipureintro; exact hdd
  iexists a
  isplitl
  · iunfold walAreaFreshA
    isplitr
    · ipureintro; exact ⟨hdir, hin, hcl, hpath⟩
    iframe Hok Hdur Hp Hres Hperm Hu Hc
    iunfold WalFs.walAbsent
    iunfold WalFs.walAbsentI at Habs
    iapply WalFs.walDirIsI_dirIs (W := a.W) a.dir ia none $$ Habs
  · ipureintro; exact hgeo

end laws

end EtcdGrove
end Perennial
