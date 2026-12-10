/-
**`bootFs.touchMember.law` over `TouchDirAll.spec`'s `.absent` arm** (#85 route A, step A7, 2026-12-10): the member
directory `DataDir/member` made by `TouchDirAll(lg, cfg.MemberDir())` (`bootstrap.go:68`) on the fresh data directory
of `wal.bootRes` (`memberAreasFresh`), the call lent the data directory's claim on `member` by the caller itself
(`osNamesLendMk_own`), as `bootstrapSnapshot.spec_fresh` lends `snap` (`BootSnapFresh.lean`).

The law's post is at the program's file-extension instances (`bootFs.dirFresh`, `bootFs.dataLeft`: `backend.onFs`,
`False` when the program has none, `backend.theFs GF = none`), its pre at the WAL area's (`memberAreasFresh`'s
`a.ext`). Nothing in `wal.bootRes` says the program has them (`FsNoErrAll`: the file system fails on no path), so the
law is proved under that environment fact, `bootFs.fsCtx.law` (a pure premise of the deployment: the top-level
statements' `FsNoErrAll`); given it, `HasExt.sem_eq` makes the area's instances the program's (`bootFs.theFs_area`).
Defs tier. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Proof.os.NamesLend
public import GooseLang.Ext.Fs.TreeSharedRoots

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

/-- **The program has the file extension's instances, and its file system fails on no path** (`backend.theFs`:
`FsNoErrAll`, the environment premise of the top-level statements): what turns the WAL area's instances of
`wal.bootRes` into the program's, at which `bootFs.touchMember.law`'s post (`bootFs.dirFresh`, `bootFs.dataLeft`) is
stated. A pure fact of the deployment, not of `bootstrap`. -/
abbrev bootFs.fsCtx.law : Prop := ∃ c, backend.theFs GF = some c

/-- Given the program's instances, any instances of the file extension are them (`HasExt.sem_eq`). -/
theorem bootFs.theFs_area (hC : bootFs.fsCtx.law (GF := GF)) (S : ExtSemantics Fs.fsExt)
    (ok : Fs.FsSemOk (S := S)) (has : HasExt Fs.fsExt) :
    ∃ ne, backend.theFs GF = some ⟨S, ok, has, ne⟩ := by
  obtain ⟨⟨S2, ok2, h2, ne2⟩, hc⟩ := hC
  have hS : S = S2 := has.sem_eq.symm.trans h2.sem_eq
  subst hS
  exact ⟨ne2, hc⟩

theorem bootFs.cleanAbsPath_child {d b : GoString} (hd : cleanAbsPath d) (hb : pathElemOk b) :
    cleanAbsPath (Fs.child d b) := by
  obtain ⟨cs, hne, hok, rfl⟩ := hd
  refine ⟨cs ++ [b], by simp, fun c hc => ?_, ?_⟩
  · rcases List.mem_append.1 hc with h | h
    · exact hok c h
    · simp only [List.mem_singleton] at h; subst h; exact hb
  · simp [Fs.child, slashB, List.map_append, List.flatten_append]

theorem bootFs.pathElemOk_member : pathElemOk go!"member" := by unfold pathElemOk; decide

theorem bootFs.nameOk_member : NameOk go!"member" := by unfold NameOk; decide

/-- The member directory fits (`PATH_MAX`), from the WAL directory's bound (`DirFits`, the area's `fits`). -/
theorem bootFs.memberDir_len {d : GoString} (hcl : cleanAbsPath d) (hf : (srvWalDirOf d).length < 3800) :
    (path.joinModel [d, go!"member"]).length < 4096 := by
  rw [bootSnap.memberDir_child hcl]
  simp [Fs.child, srvWalDirOf, walAreaOf, walBase, dataBase] at hf ⊢
  omega

/-- **`bootFs.touchMember.law`** from `TouchDirAll.spec`'s `.absent` arm at every file-extension instance, given the
program's instances (`bootFs.fsCtx.law`): the data directory's whole claim split at `member` (the call's, lent by the
caller itself: `osNamesLendMk_own`) and at `.touch` (`bootFs.dataLeft`'s); on success the new directory's two halves
and the claim on `member` joined, the spine extended to it (`osPathS_child`) with the call permission
(`osCallPerm_child`), the data directory's spine taken afresh from its root (`osPathS_root`). -/
theorem bootFs.touchMember_law_holds
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF)) :
    bootFs.touchMember.law (GF := GF) := by
  intro cfg lg
  iintro %Φ ⟨#Hpkg, #Hlg, Hb⟩ HΦ
  icases (wal.bootRes_iff cfg).1 $$ Hb with ⟨%hw, Hma⟩
  iunfold memberAreasFresh at Hma
  icases Hma with ⟨%a, Hw, %jd, %h, %hp, #Hos, #Hsh, #Hab, Hp, Hperm, Hn⟩
  obtain ⟨hdR, hdr, hcl, hlen, hemp⟩ := hp
  obtain ⟨ne, hfs⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  icases walAreaFreshA_facts a _ $$ Hw with ⟨%hfa, Hw⟩
  have hfits : (srvWalDirOf cfg.DataDir').length < 3800 := by
    have := a.fits.1; rw [hfa.1] at this; exact this
  have hmlen := bootFs.memberDir_len hcl hfits
  have hmch := bootSnap.memberDir_child hcl
  letI := a.ext; letI := a.semOk; letI := a.has
  -- the data directory's claim split at `member` (the call's) and at `.touch` (`bootFs.dataLeft`'s)
  imod Fs.osNames_split a.R jd (.except []) [go!"member"] h CoPset.subseteq_top $$ Hsh Hn with ⟨Hm, Hn⟩
  have hb : (Fs.NameSet.except []).inter [go!"member"] = .only [go!"member"] := by
    simp [Fs.NameSet.inter]
  rw [hb]
  imod Fs.osNames_split a.R jd ((Fs.NameSet.except []).diff [go!"member"]) [go!".touch"]
    (h.restrict jd ((Fs.NameSet.except []).diff [go!"member"])) CoPset.subseteq_top $$ Hsh Hn with ⟨Ht, -⟩
  have hb2 : ((Fs.NameSet.except []).diff [go!"member"]).inter [go!".touch"] = .only [go!".touch"] := by
    decide
  rw [hb2]
  -- the call lends itself the other half of `member`'s claim
  imod Fs.osNames_restrictCur a.R jd (.only [go!"member"]) _ _ CoPset.subseteq_top $$ Hsh Hm with ⟨Hm, %hrc⟩
  icases (Fs.osNames_join jd _ _ _ _ (Qp.half_add_half 1)).2 $$ Hm with ⟨Hmq, Hmr⟩
  ihave #HLm := osNamesLendMk_own (GF := GF) jd (.only [go!"member"]) (1 : Qp).half go!"member"
    (by simp [Fs.NameSet.Mem])
  have hT1 := hT lg a.R (path.joinModel [cfg.DataDir', go!"member"]) (.absent jd cfg.DataDir' go!"member")
    (DFrac.own 1) 1 (.only [go!"member"]) (1 : Qp).half (1 : Qp).half (h.restrict jd (.only [go!"member"]))
    (fun h' => iprop(Fs.osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h' ∗
      ⌜Fs.restrictN (.only [go!"member"]) h'.cur = h'.cur⌝))
    (fun J hJ => Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ)
    (by omega) (Qp.half_add_half 1)
    ⟨hmch, bootFs.nameOk_member, rfl, bootSnap.restrictN_none _ _ hemp _, 1, rfl⟩
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_fupd
  wp_apply hT1 $$ [Hp Hperm Hmq Hmr] as %err ⟨#Hfe, Hp, Hperm, %h', Hmq, ⟨Hmr, -⟩, Hr⟩
  · iframe Hp Hperm Hmq Hmr; iframe #
    ipureintro; exact hrc
  icases Hr with (⟨%Hne, Hfo, -⟩ | ⟨%Heq, %hJ, %J, %n, ⟨%hJ1, -, -, %hJ3, -⟩, HJq, HJr, -⟩)
  · imodintro
    iapply HΦ
    ileft
    iframe Hfo
    ipureintro; exact Hne
  subst Heq
  ihave Hm := (Fs.osNames_join jd _ _ _ h' (Qp.half_add_half 1)).1 $$ [Hmq Hmr]
  · iframe
  ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
  · iframe
  icases Fs.osCallPerm_child a.R cfg.DataDir' go!"member" _ jd 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  ihave HpJ := Fs.osPathS_child a.R cfg.DataDir' go!"member" (DFrac.own 1) jd J h' bootFs.nameOk_member hJ1
    $$ Hp Hm
  imod Fs.osPathS_root a.R cfg.DataDir' jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
  imodintro
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iunfold bootFs.memberDir
  iunfold bootFs.walPart
  iunfold bootFs.dirFresh
  iunfold bootFs.dataLeft
  rw [backend.onFs_some hfs, backend.onFs_some hfs]
  isplitl [Hw HpJ Hperm HJ]
  · isplitl [Hw]
    · isplitr
      · ipureintro; exact hw
      iexists a
      iframe Hw
      ipureintro; exact ⟨jd, hdR, hdr⟩
    iexists a.R, J, hJ
    rw [hmch]
    iframe HpJ Hperm HJ; iframe #
    ipureintro
    refine ⟨bootFs.cleanAbsPath_child hcl bootFs.pathElemOk_member, hmch ▸ hmlen, fun b => ?_⟩
    rw [hJ3]; rfl
  iexists a.R, jd, DFrac.own 1,
    ((h.restrict jd ((Fs.NameSet.except []).diff [go!"member"])).restrict jd (.only [go!".touch"]))
  iframe Hpd Ht; iframe #
  ipureintro
  refine ⟨hcl, by omega, ?_⟩
  exact bootSnap.restrictN_none _ _ (bootSnap.restrictN_none _ _ hemp) _

end laws

end EtcdGrove
end Perennial
