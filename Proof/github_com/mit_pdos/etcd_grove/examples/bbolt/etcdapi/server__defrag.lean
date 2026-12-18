/-
Lean-first (no Rocq counterpart).

`server.defrag`: its proof (W5; helpers H68, H74, 2026-12-07), over its callees' specs and the server's
laws (`srvLend`, `srvUnlend`, `srvClose`, `srvRename`, `srvReopenAU`, `srvOpened`). It retires the interim
axiom `server.defrag.wp_proof` (W3e, coordinator-E #88 7454673781): linked in `Link.lean` as
`etcdapi_server__defrag`.

The proof: `s.mu` write-locked (`RWMutex.wp_Lock_guard`, `srvMuR … 1`); the writer borrows the directory's
whole call permission from `keyInv` (`keyInv_wborrow`: the writer's half of the key token turns `true`) and
lends the live phase (`srvLend.law`: the cell at `lent c evs`, `srvXcl`, half of the data, `dataFits`).
`os.Remove(db.tmp)` (`wp_rmName`, by what `db.tmp` holds: R7), `etcdOptions()` with `NoSync` set, `bolt.Open`
of `db.tmp` at the caller's holder (`.caller false`: a fresh empty database with the whole writer right
`boltWr γt 1 false` and `PathFits (dir/db.tmp)`, `openFits`; or an error: a directory left there, or a path that
does not fit, both of which `Open` refuses, #88 option (e)), `defragdb` (`dataFits`
from the lend: R5; R6 is `defragdb`'s own proof; the writer right lent and given back). A failure so far:
`tmpdb.Close()` (`.tok`), `os.Remove(db.tmp)`, `srvUnlend.law`, `codeErr`. Then `s.db.Close()` at bbolt's
crash record (`.inv true`, `srvClose.law`: `lent → closed`), `tmpdb.Sync()` (`DB.Sync.spec`: the writer right
synced, `boltWr γt 1 true`) and `tmpdb.Close()` at `.caller true` (`DB.Close.spec`: the copy durable,
`fileHoldsMDurC`; R4), `os.Rename(db.tmp, db)` (`os.Rename.specFileSnc` over `srvRename.law`), `syncDir`
(the rename's entry committed: `dbNameCrash_logged`), `bolt.Open(db)` at the crash invariant's holder
(`.inv (some ½) ½`, `srvReopenAU.law`: `closed → opening`), `srvOpened.law` (`opening → live`, with `Open`'s
writer right), `s.db = db`, the permission back (`keyInv_wreturn`), `Unlock`. Every panic is unreachable
under `FsNoErr` and the `PathFits (dir/db.tmp)` that `bolt.Open(db.tmp)`'s success gives (R2; then `dir/db` and
`dir` fit too, its prefixes).

The interim axiom's obligations, discharged: R1 by `srvXcl`; R2 by `Open`'s `openFits` (#88 option (e), change 3: no longer a premise of `srvMu`); R3 (a crash between the
rename and `syncDir`) by `srvRename.law`, which adds the copy to the closed phase's files `I` at the rename's
commit, and `srvCrash.law`, which covers `closed`; R4 by bbolt R4-A (`DB.Sync.spec`, `Close` at
`caller true`); R5 by `srvLend.law`'s `dataFits`; R6 by `defragdb.wp_proof` (H67, with `Bucket.Put`'s
`putLoan`); R7 by `wp_rmName` with `tmpDirClaim` and `Open`'s directory case.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__defrag
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.defragdb
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.syncDir
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.etcdOptions
public import Spec.go_etcd_io.bbolt.Open
public import Spec.go_etcd_io.bbolt.DB__Close
public import Spec.go_etcd_io.bbolt.DB__Sync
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

/-- `dir` fits when `dir/db.tmp` does (a prefix). -/
theorem defrag_pathFits_dir {dir : GoString} (h : Fs.PathFits (Fs.child dir tmpName)) : Fs.PathFits dir :=
  have hp : dir <+: Fs.child dir tmpName := ⟨_ :: tmpName, rfl⟩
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

/-- The directory's path as two halves. -/
theorem defrag_osPathS_halves (R : Fs.Roots) (d : GoString) (j : Fs.Ino) :
    Fs.osPathS (GF := GF) R d (DFrac.own 1) j ⊣⊢
      Fs.osPathS R d (DFrac.own (1 : Qp).half) j ∗ Fs.osPathS R d (DFrac.own (1 : Qp).half) j := by
  have h := Fs.osPathS_frac (GF := GF) R d (1 : Qp).half (1 : Qp).half j
  rw [Qp.half_add_half] at h
  exact h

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
    crOut (GF := GF) j (.only [b]) b h dq oc ∗ dirClaimAt b h ⊢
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
    crOut (GF := GF) j (.only [b]) b h dq oc ⊢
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
    (hSync : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Sync.spec (GF := GF) (hG := hG))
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
  icases Hmu with ⟨%R, %dir, %j, %γs, #Hdir, #Hsi, #Hguard, -, #Hsa⟩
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
  -- `bolt.Open(db.tmp)`, the caller's: absent (a fresh database), a directory (an error), or at a path that
  -- does not fit (an error with no effect: #88 option (e))
  ihave Hhold : bbolt.openHold (GF := GF) (.caller false) dbN dir sn.dir tmpName h1 ∅ $$ [Htn]
  · simp only [bbolt.openHold]
    iframe Htn
    by_cases hpf : Fs.PathFits (Fs.child dir tmpName)
    · have hnameH : h1.cur !! tmpName = none ∨ ∃ J, h1.cur !! tmpName = some (.dir J) := by
        rcases hh : h1.cur !! tmpName with _ | nd
        · exact .inl rfl
        · rcases nd with i | J
          · exact absurd hh (hnf ⟨hne.on, hpf⟩ i)
          · exact .inr ⟨J, rfl⟩
      rcases hnameH with hn | hdir
      · ileft; unfold bbolt.nameHolds; iright; ipureintro; exact ⟨hn, rfl⟩
      · iright; ileft; ipureintro; exact hdir
    · iright; iright; ipureintro; exact hpf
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
  ihave Hco : crOut sn.dir (.only [tmpName]) tmpName h1 (DFrac.own 1) oc $$ [Hco]
  · simp only [bbolt.openOut]; iexact Hco
  icases Hor with (⟨%hoe, %γt, %i', ⟨%hns, %hlvl, %hci, %hfits⟩, #Htdb, #Htino, Hgot⟩ | %hoe)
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
  subst hoe
  -- the path fits (`Open`'s success at the caller's holder), and so do its prefixes `dir/db` and `dir`
  replace hfits : Fs.PathFits (Fs.child dir tmpName) := hfits.1
  try wp_auto
  ihave Hgot : iprop(bbolt.boltState γt 1 ∅ ∗ bbolt.boltCloser γt ∗ bbolt.boltWr γt 1 false) $$ [Hgot]
  · simp only [bbolt.openGot]
    icases Hgot with ⟨Hst, Hcl, Hwr, -⟩
    iframe
  icases Hgot with ⟨Htst, Htcl, Htwr⟩
  icases crOut_file sn.dir tmpName h1 (DFrac.own 1) oc i' hci $$ Hco with ⟨%ht', Htn, %hti⟩
  -- `defragdb(s.db, tmpdb, limit)` (R5: `dataFits` from the lend)
  ihave Hl1 : levelTok c.γ.lvl $$ [Hl1]
  · rw [hγ.2]; iexact Hl1
  wp_apply (wp_defragdb odb tdb c.γ γt (1 : Qp).half (stEnd evs) (c.ν0 + (nCommits evs - c.n0)) limit hfitsD)
    $$ [$Hpkg $Hodb $HstV $Hl1 $Htdb $Htst $Htwr] as %derr ⟨HstV, Hl1, Htwr, Hdr⟩
  ihave Hl1 : levelTok 1 $$ [Hl1]
  · rw [← hγ.2]; iexact Hl1
  icases Hdr with (⟨%hde, Htst⟩ | ⟨%hde, %Dt, Htst⟩)
  rotate_left
  · -- `defragdb` failed: `tmpdb.Close()`, `os.Remove(db.tmp)`, the lend undone, `codeErr`
    obtain ⟨dei, rfl⟩ : ∃ e, derr = GoInterface.ok e := by
      cases derr with
      | nil => exact absurd rfl hde
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    ihave Hch : bbolt.closeHold (GF := GF) .tok γt i' Dt $$ []
    · simp only [bbolt.closeHold]; iempintro
    wp_apply (hDBClose .tok tdb γt i' Dt) $$ [$Htdb $Htino $Htcl $Hch] as %ce -
    try wp_auto
    ihave Htdc := dirClaimAt_notDir (GF := GF) tmpName ht' (fun J hJ => by rw [hti] at hJ; cases hJ)
    wp_apply (wp_rmName hRmAbs hRmFile hRmDir tmpName defrag_tmpName_ok R dir sn.dir 1 ht')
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
  subst hde
  try wp_auto
  -- `s.db.Close()` at bbolt's crash record: lent → closed (`srvClose.law`)
  ihave Hst : bbolt.boltState c.γ (1 : Qp).half (stEnd evs) $$ [HstV]
  · iapply (bbolt.boltState_eq_V _ _ _).2; iexists _; iexact HstV
  ihave Hau := hCloseLaw g sn c evs hd hγ.1 $$ [$Hsrv $Hcell $Hdq]
  ihave Hch : bbolt.closeHold (GF := GF) (.inv true iprop(srvCell sn (1 : Qp).half (.closed evs hd) ∗
      Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) hd ∗
      ⌜hd.cur !! dbName = some (.file c.i)⌝)) c.γ c.i (stEnd evs) $$ [Hst Hau]
  · simp only [bbolt.closeHold]; iframe
  wp_apply (hDBClose _ odb c.γ c.i (stEnd evs)) $$ [$Hodb $Hino $Hch $Hcl] as %ce ⟨-, Hcr⟩
  simp only [bbolt.closeGot, bbolt.closeErr]
  icases Hcr with (⟨%hce, Hcell, Hdq, %hdc⟩ | %hbad)
  rotate_left
  · exfalso; exact hbad hne
  subst hce
  try wp_auto
  -- `tmpdb.Sync()` (R4): the writer right synced
  wp_apply (hSync tdb γt false) $$ [$Htdb $Htcl $Htwr] as %se ⟨Htcl, Hsr⟩
  icases Hsr with (⟨%hse, Htwr⟩ | ⟨⟨-, %hbad⟩, -, -⟩)
  rotate_left
  · exfalso; exact hbad hne
  subst hse
  try wp_auto
  -- `tmpdb.Close()` at the caller's holder with the synced writer right (R4): the copy durable
  ihave Hch2 : bbolt.closeHold (GF := GF) (.caller true) γt i' (stEnd evs) $$ [Htst Htwr]
  · simp only [bbolt.closeHold, ↓reduceIte]; iframe
  wp_apply (hDBClose (.caller true) tdb γt i' (stEnd evs)) $$ [$Htdb $Htino $Htcl $Hch2] as %ce2 ⟨-, Hcr2⟩
  simp only [bbolt.closeGot, bbolt.closeErr, ↓reduceIte]
  icases Hcr2 with (⟨%hce2, Hdur⟩ | %hbad)
  rotate_left
  · exfalso; exact hbad hne
  subst hce2
  try wp_auto
  -- `os.Rename(db.tmp, db)` over `srvRename.law`: closed → closed, the copy among the files `db` may name
  icases (Fs.osNames_join sn.dir _ _ _ ht' (Qp.half_add_half 1)).2 $$ Htn with ⟨Htn1, Htn2⟩
  ihave Hau := hRenLaw g sn evs hd ht' i' $$ [$Hsrv $Hcell $Htn2 $Hdur]
  icases Fs.osPathS_sameRoot R dir tmpName dbName _ sn.dir $$ Hpath with ⟨Hpath, %hsr⟩
  icases (defrag_osPathS_halves R dir sn.dir).1 $$ Hpath with ⟨Hp1, Hp2⟩
  have hdnd : ∀ J, hd.cur !! dbName ≠ some (.dir J) := fun J hJ => by rw [hdc] at hJ; cases hJ
  simp only [dbClaim]
  wp_apply (hRename dir tmpName dir dbName sn.dir sn.dir i' (.only [tmpName]) (.only [dbName]) R
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) ht' hd (1 : Qp).half (1 : Qp).half
      (1 : Qp).half (1 : Qp).half 1 _ defrag_tmpName_ok defrag_dbName_ok defrag_tmpName_mem defrag_dbName_mem
      (defrag_claims_ne sn.dir) hti hdnd (Qp.half_add_half 1) (Qp.half_add_half 1) hsr)
    $$ [$Hos $Hsi $Hp1 $Hp2 $Hperm $Htn1 $Hdq $Hau] as %rerr ⟨Hp1, Hp2, Hperm, %o, %ho, HQ, Hout⟩
  by_cases hre : rerr = GoInterface.nil
  rotate_left
  · exfalso
    exact ho.2 hre ⟨hne.on, hfits, defrag_pathFits_db hfits⟩
  subst hre
  obtain ⟨⟨x, s0⟩, rfl⟩ : ∃ xs, o = some xs := Option.isSome_iff_exists.mp (ho.1 rfl)
  ihave Hpath : Fs.osPathS R dir (DFrac.own 1) sn.dir $$ [Hp1 Hp2]
  · iapply (defrag_osPathS_halves R dir sn.dir).2; iframe
  icases HQ with ⟨Hcell, Htn2⟩
  unfold renFileOut
  icases Hout with ⟨-, Htn1, Hdq⟩
  ihave Hdq : Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half)
      (renDbH sn.dir i' hd (some (x, s0))) $$ [Hdq]
  · iapply (claimOut_renDbH sn.dir i' hd _ (some (x, s0))).1; iexact Hdq
  ihave Htn : Fs.osNames sn.dir (.only [tmpName]) (DFrac.own 1)
      (ht'.log x (renFileEnt sn.dir tmpName sn.dir dbName i' hd s0) (GMap.delete tmpName ht'.cur))
      $$ [Htn1 Htn2]
  · iapply (Fs.osNames_join sn.dir _ _ _ _ (Qp.half_add_half 1)).1
    simp only [Fs.claimOut]
    iframe
  try wp_auto
  -- `syncDir(s.dir)`: the rename's entry committed, so `db` names the copy after every crash
  have hnext : (renDbH sn.dir i' hd (some (x, s0))).next = x + 1 := by
    simp [renDbH, Fs.NamesH.next, Fs.NamesH.log]
  iapply fupd_wp
  imod Fs.osNames_next R sn.dir _ _ _ CoPset.subseteq_top $$ Hsi Hdq with ⟨Hdq, #Hlb⟩
  imodintro
  ihave #Hlb' : Fs.osLogLb (GF := GF) (x + 1) $$ [Hlb]
  · rw [← hnext]; iexact Hlb
  wp_apply (wp_syncDir dir R sn.dir (DFrac.own 1) 1 (x + 1) hne.on)
    $$ [$Hpkg $Hos $Hsi $Hpath $Hperm $Hlb'] as %serr ⟨Hpath, Hperm, Hsr⟩
  icases Hsr with (⟨%hserr, #Hc⟩ | %hserr)
  rotate_left
  · exact absurd (defrag_pathFits_dir hfits) hserr.2
  subst hserr
  have hw : (renFileEnt sn.dir tmpName sn.dir dbName i' hd s0).op.Writes sn.dir dbName :=
    Or.inl (by simp [renFileEnt, Fs.MetaOp.slots])
  ihave #Hdnc := dbNameCrash_logged sn.dir hd x (renFileEnt sn.dir tmpName sn.dir dbName i' hd s0)
    (<[dbName := Fs.Node.file i']> hd.cur) (x + 1) (Nat.lt_succ_self x) hw $$ Hc
  have hcur : (renDbH sn.dir i' hd (some (x, s0))).cur !! dbName = some (.file i') := by
    simp [renDbH, Fs.NamesH.log]
  ihave #Hdnc' : dbNameCrash (GF := GF) sn.dir (renDbH sn.dir i' hd (some (x, s0)))
      (· = some (.file i')) $$ [Hdnc]
  · have hc : (<[dbName := Fs.Node.file i']> hd.cur) !! dbName = some (.file i') := by simp
    simp only [renDbH]
    rw [← hc]; iexact Hdnc
  try wp_auto
  -- `bolt.Open(db)` at the crash invariant's holder (`srvReopenAU.law`): closed → opening
  wp_apply wp_opts as %opts2 ⟨Hopts2, %hok2⟩
  ihave Hau := hReopen g sn evs _ i' hcur $$ [$Hsrv $Hlog $Hcell $Hdnc']
  ihave Hhold : bbolt.openHold (GF := GF) (.inv (.only [dbName]) (some (1 : Qp).half) (1 : Qp).half
      (fun γ i => srvCell sn (1 : Qp).half (.opening γ i))) dbN dir sn.dir dbName
      (renDbH sn.dir i' hd (some (x, s0))) (stEnd evs) $$ [Hdq Hau]
  · simp only [bbolt.openHold]
    isplitl [Hdq]
    · iexact Hdq
    iexact Hau
  ihave Hopts2 : bbolt.openOpts (GF := GF) (.inv (.only [dbName]) (some (1 : Qp).half) (1 : Qp).half
      (fun γ i => srvCell sn (1 : Qp).half (.opening γ i))) opts2 (DFrac.own 1) etcdOptsM $$ [Hopts2]
  · unfold bbolt.openOpts; iexact Hopts2
  wp_apply (hOpen (.inv (.only [dbName]) (some (1 : Qp).half) (1 : Qp).half
        (fun γ i => srvCell sn (1 : Qp).half (.opening γ i)))
      dbN 1 R dir dbName (DFrac.own 1) sn.dir 1 _ (W32 384) opts2 (DFrac.own 1) etcdOptsM (stEnd evs)
      defrag_dbName_ok (by decide)
      (by simp only [bbolt.openPrem]
          exact ⟨hne, (show (Fs.NameSet.only [dbName]).Mem dbName by simp [Fs.NameSet.Mem]), (fun J hJ => by rw [hcur] at hJ; cases hJ), Qp.half_add_half 1⟩))
    $$ [$Pbolt $Hos $Hsi $Hpath $Hperm $Hhold $Hopts2]
    as %ndb %nerr ⟨-, Hpath, Hperm, %oc2, Hco2, Hor2⟩
  · iframe
    isplitr
    · ipureintro; exact defrag_dbN_osN
    isplitr
    · ipureintro; exact hok2
    ileft; ipureintro; rfl
  icases Hor2 with (⟨%hne2, %γ, %i, ⟨%hns2, %hlvl2, %hci2, -⟩, #Hndb, #Hnino, Hgot2⟩ | %hbad)
  rotate_left
  · exfalso
    exact (hbad.2 (fun J hJ => by simp at hJ)).elim (fun h => h hne)
      (fun h => h (defrag_pathFits_db hfits))
  subst hne2
  ihave Hco2 : crOut sn.dir (.only [dbName]) dbName (renDbH sn.dir i' hd (some (x, s0))) (DFrac.own (1 : Qp).half) oc2
    $$ [Hco2]
  · simp only [bbolt.openOut]; iexact Hco2
  rcases oc2 with _ | ⟨x2, s2, i2⟩
  rotate_left
  · unfold crOut
    icases Hco2 with ⟨%hbad, -, -⟩
    exfalso; rw [hcur] at hbad; cases hbad.1
  simp only [crIno] at hci2
  have hii : i = i' := by rw [hcur] at hci2; cases hci2; rfl
  subst hii
  unfold crOut
  ihave Hgot2 : iprop(bbolt.boltState γ (1 : Qp).half (stEnd evs) ∗ bbolt.boltCloser γ ∗ bbolt.boltWr γ 1 false ∗
      bbolt.boltSyncs γ ∗ srvCell sn (1 : Qp).half (.opening γ i)) $$ [Hgot2]
  · simp only [bbolt.openGot]; iexact Hgot2
  icases Hgot2 with ⟨Hst2, Hcl2, Hwr2, #Hsy2, Hcell⟩
  ihave Htdc := dirClaimAt_notDir (GF := GF) tmpName
    (ht'.log x (renFileEnt sn.dir tmpName sn.dir dbName i hd s0) (GMap.delete tmpName ht'.cur))
    (fun J hJ => by simp [Fs.NamesH.log] at hJ)
  try wp_auto
  -- opening → live (`srvOpened.law`), the permission back, `Unlock`, `codeOK`
  iapply (wp_ncfupd _ _ (by rfl))
  unfold ncfupd
  iintro Hnc
  ihave Hop := hOpened g sn γ i (stEnd evs) _ _ hlvl2 hcur
    $$ [$Hsrv $Hcell $Hco2 $Hdnc' $Htn $Htdc $Hnino $Hst2 $Hcl2 $Hsy2 $Hwr2]
  imod Hop $$ Hnc with ⟨Hnc, %c', %hc', Hcell⟩
  imod keyInv_wreturn ⊤ CoPset.subseteq_top sn R dir γs $$ [$Hkey $Hperm $Hkt] with Hkh
  imodintro
  iframe Hnc
  obtain ⟨hcγ, hci⟩ := hc'
  wp_apply sync.RWMutex.wp_Unlock_guard (sMu s) (srvMuR (GF := GF) s g sn R dir)
    $$ [$Psync $Hlocked Hdbp Hcell Hkh Hpath]
  · iunfold srvMuR
    iexists c'
    iframe Hpath
    iunfold srvShare
    iexists ndb
    iframe Hdbp Hcell Hkh
    isplitr
    · rw [hcγ]; iexact Hndb
    isplitr
    · iunfold srvGenCtx
      iframe Hsrv Hlog Hclk
      rw [hcγ, hci]
      isplitr
      · ipureintro; exact ⟨hns2, hlvl2⟩
      iframe Hsy2 Hnino
    iexists R2, dir2, j2, γs2
    iexact Hsa2
  try wp_auto
  iapply HΦ
  iframe Hl1
  ipureintro; left; rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
