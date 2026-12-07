/-
Lean-first (no Rocq counterpart).

`server.defrag`: a **DRAFT** proof (W5, helper H68, 2026-12-07), over its callees' specs and the server's
laws (`srvLend`, `srvUnlend`, `srvClose`, `srvRename`, `srvReopenAU`, `srvOpened`), to find exactly what is
still missing. Not linked (`etc/link-lean-first-etcdapi.txt` still lists `etcdapi_server__defrag` with no
callees, for the interim axiom this file replaced): it does not land as is.

The proof: `s.mu` write-locked (`RWMutex.wp_Lock_guard`, `srvMuR … 1`); the writer borrows the directory's
whole call permission from `keyInv` (`keyInv_wborrow`: the writer's half of the key token turns `true`) and
lends the live phase (`srvLend.law`: the cell at `lent c evs`, `srvXcl`, half of the data, `dataFits`).
`os.Remove(db.tmp)` (`wp_rmName`, by what `db.tmp` holds: R7), `etcdOptions()` with `NoSync` set, `bolt.Open`
of `db.tmp` at the caller's holder (`.caller false`: a fresh empty database, or an error, or a directory left
there, which `Open` refuses), `defragdb` (`dataFits` from the lend: R5; R6 is `defragdb`'s own proof). A
failure so far: `tmpdb.Close()` (`.tok`), `os.Remove(db.tmp)`, `srvUnlend.law`, `codeErr`. Then `s.db.Close()`
at bbolt's crash record (`.inv true`, `srvClose.law`: `lent → closed`), `tmpdb.Sync()` and `tmpdb.Close()`
(**the gaps R4**, below), `os.Rename(db.tmp, db)` (`os.Rename.specFileSnc` over `srvRename.law`), `syncDir`
(the rename's entry committed: `dbNameCrash_logged`), `bolt.Open(db)` at the crash invariant's holder
(`.inv (some ½) ½`, `srvReopenAU.law`: `closed → opening`), `srvOpened.law` (`opening → live`), `s.db = db`,
the permission back (`keyInv_wreturn`), `Unlock`. Every panic is unreachable under `FsNoErr` and `srvMu`'s
`PathFits (dir/db.tmp)` (R2).

**The gaps** (one `sorry` each, nothing else is assumed):
- `gap_R4_dbSync`: `DB.Sync` has no spec at all in bbolt's API (no `Spec/go_etcd_io/bbolt/DB__Sync.lean`).
- `gap_R4_closeDurable`: `DB.Close.spec` at the caller's holder gives only `fileHoldsM i D`, while
  `srvRename.law` needs `fileHoldsMDurC i D` (the axiom's R4).
R3 (a crash between the rename and `syncDir`) is not a gap of this proof: `srvRename.law` (proved) adds the
copy to the closed phase's files `I` at the rename's commit, and `srvCrash.law` covers `closed`. R5 is
`srvLend.law`'s `dataFits`; R6 is `defragdb.wp_proof` (H67); R7 is `wp_rmName` with `tmpDirClaim` and
`Open`'s directory case.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__defrag
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.defragdb
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.syncDir
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.etcdOptions
public import Spec.go_etcd_io.bbolt.Open
public import Spec.go_etcd_io.bbolt.DB__Close
public import Spec.os.RemoveDirS
public import Spec.os.RemoveAbsentS
public import Spec.os.RenameS
public import Perennial.Proof.sync.Results
public import Proof.go_etcd_io.bbolt.Options
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SnapLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLaws

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## Pure facts -/

theorem defrag_tmpName_ok : NameOk tmpName := by unfold tmpName; decide
theorem defrag_dbName_ok : NameOk dbName := by unfold dbName; decide
theorem defrag_tmpName_mem : (Fs.NameSet.only [tmpName]).Mem tmpName := by simp [Fs.NameSet.Mem]
theorem defrag_dbName_mem : (Fs.NameSet.only [dbName]).Mem dbName := by simp [Fs.NameSet.Mem]

theorem defrag_dbN_osN : (↑dbN : CoPset) ## ↑Fs.osN := by
  unfold dbN Fs.osN; exact ndot_ne_disjoint nroot (by decide)

theorem defrag_claims_ne (j : Fs.Ino) :
    (j, Fs.NameSet.only [tmpName]) ≠ (j, Fs.NameSet.only [dbName]) := by
  intro h
  have h2 : Fs.NameSet.only [tmpName] = Fs.NameSet.only [dbName] := congrArg Prod.snd h
  revert h2
  unfold tmpName dbName
  decide

/-- `dir/db` fits when `dir/db.tmp` does (a prefix). -/
theorem defrag_pathFits_db {dir : GoString} (h : Fs.PathFits (Fs.child dir tmpName)) :
    Fs.PathFits (Fs.child dir dbName) :=
  have hp : Fs.child dir dbName <+: Fs.child dir tmpName :=
    ⟨[46#8, 116#8, 109#8, 112#8], by
      simp only [Fs.child, List.append_assoc, List.cons_append]; rfl⟩
  ⟨Nat.lt_of_le_of_lt hp.length_le h.1, fun s hs hl => h.2 s (hs.trans hp.isInfix) hl⟩

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **The writer borrows the directory's whole call permission** (`keyInv`'s free state): the writer's half
of the key token (`srvShare 1`'s) and the invariant's turn `true`. The borrowed states disagree: a writer's
(`true`, but the writer holds `false`), a snapshot's (with the writer's half, more than the whole token). -/
theorem keyInv_wborrow (E : CoPset) (hE : ↑keyN ⊆ E) (sn : SrvNames) (R : Fs.Roots) (dir : GoString)
    (γs : GName) :
    keyInv (GF := GF) sn R dir γs ∗ ghostVar sn.key (1 : Qp).half false ⊢ |={E}=>
      Fs.osCallPerm (Fs.callKey R dir) 1 ∗ ghostVar sn.key (1 : Qp).half true := by
  iintro ⟨#Hinv, Hk⟩
  unfold keyInv
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  icases Hi with (⟨Hp, Hk', Hg'⟩ | ⟨Hk', -⟩ | ⟨%r', Hk', Hkr, -⟩)
  · imod ghostVar_update_halves true sn.key _ _ $$ Hk' Hk with ⟨Hk', Hk⟩
    imod Hclose $$ [Hk' Hg'] with -
    · inext; iright; ileft; iframe
    imodintro
    iframe
  · icombine Hk Hk' gives %h
    cases h.2
  · ihave Hk2 := (ghostVar_split_half sn.key 1 false).2 $$ [$Hk $Hk']
    icombine Hk2 Hkr gives %h
    exfalso
    have h1 := h.1
    have hp : (0 : Rat) < r'.val := r'.2
    simp only [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind

/-- **The writer gives the permission back** (only the writer's state agrees with its `true`). -/
theorem keyInv_wreturn (E : CoPset) (hE : ↑keyN ⊆ E) (sn : SrvNames) (R : Fs.Roots) (dir : GoString)
    (γs : GName) :
    keyInv (GF := GF) sn R dir γs ∗ Fs.osCallPerm (Fs.callKey R dir) 1 ∗
        ghostVar sn.key (1 : Qp).half true ⊢ |={E}=> ghostVar sn.key (1 : Qp).half false := by
  iintro ⟨#Hinv, Hp, Hk⟩
  unfold keyInv
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  icases Hi with (⟨-, Hk', -⟩ | ⟨Hk', Hg'⟩ | ⟨%r', Hk', -, -⟩)
  · icombine Hk Hk' gives %h
    cases h.2
  · imod ghostVar_update_halves false sn.key _ _ $$ Hk' Hk with ⟨Hk', Hk⟩
    imod Hclose $$ [Hp Hk' Hg'] with -
    · inext; ileft; iframe
    imodintro
    iframe
  · icombine Hk Hk' gives %h
    cases h.2

/-- `etcdOptions`' options with `NoSync` set: `Open`'s plain-mode options at the sync index `false`. -/
theorem optsAtSyncs_noSync (l : Loc) (o : bbolt.OptsM) :
    bbolt.optsAtSyncs (GF := GF) l (DFrac.own 1) o ⊢
      ∃ x : Bool, structFieldRef go_etcd_io.bbolt.Options go!"NoSync" l ↦ x ∗
        (∀ y : Bool, structFieldRef go_etcd_io.bbolt.Options go!"NoSync" l ↦ y -∗
          bbolt.optsAtNoErrS l (DFrac.own 1) o false) := by
  unfold bbolt.optsAtSyncs bbolt.optsAtNoErrS bbolt.optsSyncs
  iintro ⟨%v, Hv, %hv⟩
  obtain ⟨hval, hne, -, -⟩ := hv
  icases (bbolt.optsPt_eq l v _).1 $$ Hv with
    ⟨⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, -⟩, %Hnn⟩
  iexists _; iframe H11; iintro %y H11; iexists { v with NoSync' := y }
  isplitl
  · iapply (bbolt.optsPt_eq l _ _).2; iframe; ipureintro; exact Hnn
  ipureintro; exact ⟨hval, hne, fun h => absurd h (by decide)⟩

/-- `bolt.Open`'s claim back from a name with `dirClaimAt`: still with it (nothing created), or a file there. -/
theorem crOut_dirClaim (j : Fs.Ino) (b : GoString) (h : Fs.NamesH) (dq : DFrac)
    (oc : Option (Nat × Nat × Fs.Ino)) :
    crOut (GF := GF) j b h dq oc ∗ dirClaimAt b h ⊢
      ∃ h', Fs.osNames j (.only [b]) dq h' ∗ dirClaimAt b h' := by
  rcases oc with _ | ⟨x, s0, i⟩
  · unfold crOut
    iintro ⟨Hn, Hd⟩
    iexists h
    iframe
  · unfold crOut
    iintro ⟨⟨-, -, Hn⟩, -⟩
    iexists _
    iframe Hn
    iapply dirClaimAt_notDir
    intro J hJ
    simp [Fs.NamesH.log] at hJ

/-- `bolt.Open`'s claim back on success: the name holds the database's file. -/
theorem crOut_file (j : Fs.Ino) (b : GoString) (h : Fs.NamesH) (dq : DFrac)
    (oc : Option (Nat × Nat × Fs.Ino)) (i : Fs.Ino) (hc : crIno b h oc i) :
    crOut (GF := GF) j b h dq oc ⊢
      ∃ h', Fs.osNames j (.only [b]) dq h' ∗ ⌜h'.cur !! b = some (.file i)⌝ := by
  rcases oc with _ | ⟨x, s0, i0⟩
  · unfold crOut
    iintro Hn
    iexists h
    iframe Hn
    ipureintro; exact hc
  · unfold crOut
    simp only [crIno] at hc
    subst hc
    iintro ⟨-, -, Hn⟩
    iexists _
    iframe Hn
    ipureintro; simp [Fs.NamesH.log]

/-! ## The gaps -/

/-- **GAP R4 (a): `DB.Sync` has no spec.** bbolt's API (`Spec/go_etcd_io/bbolt/`) states no triple for
`db.Sync()` (`fdatasync` of the database file, `db.go:1310`), which `defrag` calls on the `NoSync` copy
before closing it. What this proof needs is only that it is safe and keeps the committed data, its error
witnessing `¬ FsNoErr` (an `fdatasync` on a covered inode does not fail under `NoIoErr`); durability is
asked of `Close` below (`gap_R4_closeDurable`), but a `DB.Sync.spec` giving a durable-file token that
`Close` turns into `fileHoldsMDurC` is the other way to split it. Supplied by: bbolt's `DB.Sync.spec`
(R4-A, the bbolt writer right `boltWr`, another lead's work, or a separate bbolt spec). -/
theorem gap_R4_dbSync (db : Loc) (γ : bbolt.BoltName) (D : Data) :
    {{ bbolt.isBolt (GF := GF) db γ ∗ bbolt.boltState γ 1 D }}
      (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Sync")) (Val #()))
    {{ (err : GoInterface), RET #err; bbolt.boltState γ 1 D ∗
        ⌜err = GoInterface.nil ∨ ¬ Fs.FsNoErr⌝ }} := by
  sorry

/-- **GAP R4 (b): the non-crash `Close` of a `NoSync` database gives no durable file.** `DB.Close.spec` at
the caller's holder (`.caller`: the database opened `.caller false`, outside bbolt's crash invariant) gives
`fileHoldsM i D` on `nil`; `srvRename.law` takes `fileHoldsMDurC i D` (every byte durable, the size settled,
no sync cut, the crash sizes known: what the crash-mode `Open` takes after a crash). `Close` does sync the
file first (the fork's `f55d3ca`, `DB.Close.spec`'s docstring), and `defrag` also calls `tmpdb.Sync()` just
before, so the fact is true of the code; what is missing is bbolt's statement of it at the caller's holder.
Supplied by: R4-A (bbolt's writer right `boltWr`: a caller-mode `Close` after `Sync` gives `fileHoldsMDurC`),
another lead's work. -/
theorem gap_R4_closeDurable (db : Loc) (γ : bbolt.BoltName) (i : Fs.Ino) (D : Data) :
    {{ bbolt.isBolt (GF := GF) db γ ∗ bbolt.boltIno γ i ∗ bbolt.boltCloser γ ∗ bbolt.boltState γ 1 D }}
      (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ bbolt.fileHoldsMDurC i D) ∨ ⌜¬ Fs.FsNoErr⌝ }} := by
  sorry

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem server.defrag.wp_proof
    (hRmAbs : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Remove.specAbsentS (GF := GF) (hG := hG))
    (hRmFile : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Remove.specFileS (GF := GF) (hG := hG))
    (hRmDir : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Remove.specDirS (GF := GF) (hG := hG))
    (hRename : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Rename.specFileSnc (GF := GF) (hG := hG))
    (wp_opts : etcdOptions.spec (GF := GF) (hG := hG))
    (hOpen : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
      [ReceiptBoundLe GF (2 ^ 63)], bbolt.Open.spec (GF := GF) (hG := hG))
    (hDBClose : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Close.spec (GF := GF) (hG := hG))
    (wp_defragdb : defragdb.spec (GF := GF) (hG := hG))
    (wp_syncDir : syncDir.spec (GF := GF) (hG := hG))
    (hLend : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvLend.law (GF := GF) (hG := hG))
    (hUnlend : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvUnlend.law (GF := GF) (hG := hG))
    (hCloseLaw : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvClose.law (GF := GF) (hG := hG))
    (hRenLaw : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRename.law (GF := GF) (hG := hG))
    (hReopen : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvReopenAU.law (GF := GF) (hG := hG))
    (hOpened : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvOpened.law (GF := GF) (hG := hG)) :
    server.defrag.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s g sn limit hne
  wp_start as ⟨#Hmu, #Hsnap, Hl1⟩
  try simp only [codeOK, codeErr]
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Pbolt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  iunfold srvMu at Hmu
  icases Hmu with ⟨%R, %dir, %j, %γs, #Hdir, #Hsi, %hfits, #Hguard, -, #Hsa⟩
  ihave #Hsa' := Hsa
  iunfold srvSnapAt at Hsa'
  icases Hsa' with ⟨-, #Hos, -, #Hkey, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply sync.RWMutex.wp_Lock_guard (sMu s) (srvMuR (GF := GF) s g sn R dir) $$ [$Psync $Hguard]
    as ⟨Hlocked, HR⟩
  iunfold srvMuR at HR
  icases HR with ⟨%c, Hsh, Hpath⟩
  iunfold srvShare at Hsh
  icases Hsh with ⟨%odb, Hdbp, #Hodb, #Hgen, Hcell, Hkh, %R2, %dir2, %j2, %γs2, #Hsa2⟩
  ihave #Hgen' := Hgen
  iunfold srvGenCtx at Hgen'
  icases Hgen' with ⟨#Hsrv, #Hlog, #Hclk, %hγ, #Hsyncs, #Hino⟩
  have htmp : (dir ++ [47#8, 100#8, 98#8, 46#8, 116#8, 109#8, 112#8] : GoString) =
      Fs.child dir tmpName := rfl
  have hdbp : (dir ++ [47#8, 100#8, 98#8] : GoString) = Fs.child dir dbName := rfl
  rw [htmp, hdbp]
  -- the writer borrows the directory's call permission and lends the live phase
  iapply fupd_wp
  imod keyInv_wborrow ⊤ CoPset.subseteq_top sn R dir γs $$ [$Hkey $Hkh] with ⟨Hperm, Hkt⟩
  imodintro
  iapply (wp_ncfupd _ _ (by rfl))
  unfold ncfupd
  iintro Hnc
  ihave Hlend := hLend g sn c $$ [$Hsrv $Hlog $Hcell]
  imod Hlend $$ Hnc with ⟨Hnc, %evs, Hcell, Hxcl, HstV, %hfitsD⟩
  imodintro
  iframe Hnc
  iunfold srvXcl at Hxcl
  icases Hxcl with ⟨Hcl, %hd, %ht, Hdq, Htn, Htdc⟩
  -- `os.Remove(db.tmp)`
  wp_apply (wp_rmName hRmAbs hRmFile hRmDir tmpName defrag_tmpName_ok R dir sn.dir 1 ht)
    $$ [$Pos $Hos $Hsi $Hpath $Hperm $Htn $Htdc] as %e0 ⟨Hpath, Hperm, %h1, Htn, Htdc, %hnf⟩
  try wp_auto
  -- `etcdOptions()`, `NoSync`
  wp_apply wp_opts as %opts ⟨Hopts, %hok⟩
  icases optsAtSyncs_noSync opts etcdOptsM $$ Hopts with ⟨%x0, Hf, Hback⟩
  try wp_auto
  ihave Hopts := Hback $$ Hf
  ihave Hopts : bbolt.openOpts (GF := GF) (.caller false) opts (DFrac.own 1) etcdOptsM $$ [Hopts]
  · unfold bbolt.openOpts; iexact Hopts
  -- `bolt.Open(db.tmp)`, the caller's: absent (a fresh database) or a directory (an error)
  have hnameH : h1.cur !! tmpName = none ∨ ∃ J, h1.cur !! tmpName = some (.dir J) := by
    rcases hh : h1.cur !! tmpName with _ | nd
    · exact .inl rfl
    · rcases nd with i | J
      · exact absurd hh (hnf ⟨hne.on, hfits⟩ i)
      · exact .inr ⟨J, rfl⟩
  ihave Hhold : bbolt.openHold (GF := GF) (.caller false) dbN sn.dir tmpName h1 ∅ $$ [Htn]
  · simp only [bbolt.openHold]
    iframe Htn
    rcases hnameH with hn | hdir
    · ileft; unfold bbolt.nameHolds; iright; ipureintro; exact ⟨hn, rfl⟩
    · iright; ipureintro; exact hdir
  wp_apply (hOpen (.caller false) dbN 2 R dir tmpName (DFrac.own 1) sn.dir 1 h1 (W32 384) opts
      (DFrac.own 1) etcdOptsM ∅ defrag_tmpName_ok (by decide) trivial)
    $$ [$Pbolt $Hos $Hsi $Hpath $Hperm $Hhold $Hopts]
    as %tdb %oerr ⟨-, Hpath, Hperm, %oc, Hco, Hor⟩
  · iframe
    isplitr
    · ipureintro; exact defrag_dbN_osN
    isplitr
    · ipureintro; exact hok
    ileft; ipureintro; rfl
  ihave Hco : crOut sn.dir tmpName h1 (DFrac.own 1) oc $$ [Hco]
  · simp only [bbolt.openOut]; iexact Hco
  icases Hor with (⟨%hoe, %γt, %i', ⟨%hns, %hlvl, %hci⟩, #Htdb, #Htino, Hgot, -⟩ | %hoe)
  rotate_left
  · -- `bolt.Open` of `db.tmp` failed: `os.Remove(db.tmp)`, the lend undone, `codeErr`
    obtain ⟨hne', -⟩ := hoe
    obtain ⟨oei, rfl⟩ : ∃ e, oerr = GoInterface.ok e := by
      cases oerr with
      | nil => exact absurd rfl hne'
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    icases crOut_dirClaim sn.dir tmpName h1 (DFrac.own 1) oc $$ [$Hco $Htdc] with ⟨%h2, Htn, Htdc⟩
    wp_apply (wp_rmName hRmAbs hRmFile hRmDir tmpName defrag_tmpName_ok R dir sn.dir 1 h2)
      $$ [$Pos $Hos $Hsi $Hpath $Hperm $Htn $Htdc] as %e1 ⟨Hpath, Hperm, %h3, Htn, Htdc, -⟩
    try wp_auto
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    ihave Hun := hUnlend g sn c evs $$ [$Hsrv $Hcell Hcl Hdq Htn Htdc $HstV]
    · iunfold srvXcl; iframe Hcl; iexists hd, h3; iframe
    imod Hun $$ Hnc with ⟨Hnc, Hcell⟩
    imod keyInv_wreturn ⊤ CoPset.subseteq_top sn R dir γs $$ [$Hkey $Hperm $Hkt] with Hkh
    imodintro
    iframe Hnc
    wp_apply sync.RWMutex.wp_Unlock_guard (sMu s) (srvMuR (GF := GF) s g sn R dir)
      $$ [$Psync $Hlocked Hdbp Hcell Hkh Hpath]
    · iunfold srvMuR
      iexists c
      iframe Hpath
      iunfold srvShare
      iexists odb
      iframe Hdbp Hodb Hgen Hcell Hkh
      iexists R2, dir2, j2, γs2
      iexact Hsa2
    try wp_auto
    iapply HΦ
    iframe Hl1
    ipureintro; right; rfl
  sorry

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
