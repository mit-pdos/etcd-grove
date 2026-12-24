/-
The proof of `Spec/go_etcd_io/bbolt/Open.lean` (U11g, `notes/bbolt-proof-plan.md`; design §3.11
"Open"): the fields `Open` sets, the file opened and locked, initialized when empty (`DB.init`)
or its page size read (`getPageSize`), unless `NoSync` the whole file synced with its bytes
(`fdatasync.wp_S`; bbolt `c5a6065`, before the mapping since `2f6fcff`:
issues/bbolt-open-unsynced-meta-kill-then-power-loss.md; on an error, `db.close()`), the page pool,
the mapping (`mmapUnlocked`, owned), the freelist loaded (`DB.loadFreelist.spec_open`: the core
phase, `Open/Core`), the writer phase (`Open/Core.open_writer`), and, for a file with no synced
freelist, a write transaction committed unchanged (`Begin`, `Commit`, over the client's
`boltState` it then returns).

Every error exit closes the database (`DB.close.spec_owned`, or `DB.Close` once the transaction
began), logs, and returns through the deferred log (`Hdef`, the deferred function's spec).
The page pool's `New` reads the named result `db`, which the returns write: it borrows the cell
from the protocol `Open/PoolNew.dpProt` against its caller's lease (U11j).
`fs.FileMode.String.spec` (`Spec/io/fs/FileMode__String.lean`) is a hypothesis, linked to its proof.
-/
module

public import Spec.go_etcd_io.bbolt.Open
public import Proof.go_etcd_io.bbolt.ViewPrivate
public import Spec.go_etcd_io.bbolt.Options__String
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.bbolt.DB__Close
public import Proof.go_etcd_io.bbolt.Tx__Commit_err
public import Proof.go_etcd_io.bbolt.Open.CloseTok
public import Spec.go_etcd_io.bbolt.fdatasync
public import Proof.go_etcd_io.bbolt.Inv.SyncUses
public import Spec.os.File__Stat
public import Spec.os.OpenFileS
public import Spec.os.OpenFileDirS
public import Proof.os.WriteFileLemmas
public import Spec.os.File__Name
public import Proof.go_etcd_io.bbolt.Options
public import Proof.go_etcd_io.bbolt.DB__loadFreelist
public import Proof.go_etcd_io.bbolt.DB__init
public import Proof.go_etcd_io.bbolt.Open.MmapOwn
public import Proof.go_etcd_io.bbolt.Open.FileFacts
public import Proof.go_etcd_io.bbolt.Open.Close
public import Proof.go_etcd_io.bbolt.Open.Flock
public import Proof.go_etcd_io.bbolt.Open.Logger
public import Proof.go_etcd_io.bbolt.Open.PageSize
public import Spec.go_etcd_io.bbolt.DB__needsInit
public import Spec.go_etcd_io.bbolt.DB__poisonInvalidMeta
public import Proof.go_etcd_io.bbolt.Open.InitPartial
public import Proof.go_etcd_io.bbolt.Open.FileModeString
public import Proof.go_etcd_io.bbolt.Open.LogFmt
public import Proof.go_etcd_io.bbolt.Open.SyncAcc
public import Proof.go_etcd_io.bbolt.Inv.LoggerOk
public import Proof.go_etcd_io.bbolt.Open.PoolNew
public import Proof.ReceiptTactics
public import Proof.go_etcd_io.bbolt.Open.Congr
public import Proof.go_etcd_io.bbolt.Open.Mode
public import Proof.go_etcd_io.bbolt.Open.Commit
public import Proof.go_etcd_io.bbolt.Open.PoisonNames
public import Spec.go_etcd_io.bbolt.DB__poisonInvalidMetaC
public import Spec.go_etcd_io.bbolt.DB__initC
public import Proof.go_etcd_io.bbolt.Open.CommitInit
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`lg != discardLogger`** (as `DB__Begin_err.wp_logger_ne_discard`, which `Open` does not
import: `DB__Begin_err` is a proof module of another unit). -/
theorem wp_logger_ne_discard_open (lg : GoInterface) (hty : logPtrTyped lg) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ boltLogger lg }}
      (App (Val (GoInstruction (Convert go.untypedBool go.bool)))
        (App (Val (GoInstruction (GoUnOp GoNot go.bool)))
          (App (Val (GoInstruction (GoOp GoEquals Logger.ty)))
            (Pair (Val #lg) (App (Val (GoInstruction (GoLoad Logger.ty)))
              (Val #(globalAddr discardLogger)))))))
    {{ (b : Bool), RET #b; True }} := by
  wp_start as -
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  icases bboltRootInit_discard $$ Hpkg with ⟨%l, #Hd⟩
  wp_auto
  cases lg with
  | nil =>
    simp only [interface.mkOk]
    wp_auto
    iapply HΦ; itrivial
  | ok ii =>
    simp only [interface.mkOk]
    by_cases h : ii.ty = go.GoType.PointerType nopLogger.ty
    · obtain ⟨l', hl⟩ := hty ii rfl _ h
      rw [if_pos h, h, hl]
      wp_auto
      iapply HΦ; itrivial
    · rw [if_neg h]
      wp_auto
      iapply HΦ; itrivial

end proof

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

set_option hygiene false in
/-- Read an untracked field of the options (`optsAt_*_rd`), giving `optsAt` back. -/
macro "opt_rd" ax:term : tactic => `(tactic| (
  icases ($ax) $$ Hopts with ⟨%dqx, %x, Hx, Hback⟩
  try wp_auto
  ihave Hopts := Hback $$ Hx))

set_option hygiene false in
/-- Read a tracked field of the options (`optsAt_*_rd`), giving `optsAt` back. -/
macro "opt_rdt" ax:term : tactic => `(tactic| (
  icases ($ax) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  try wp_auto
  ihave Hopts := Hback $$ Hx))

/-- The arguments of `Open`'s log calls: strings, a `bool`, errors (`fmtErrorOk` in the context). -/
macro "open_args" : tactic => `(tactic| (
  try simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
    Iris.BI.BigSepL.bigSepL_cons, Iris.BI.BigSepL.bigSepL_nil]
  repeat' (first
    | isplitr
    | itrivial
    | iapply Perennial.EtcdGrove.bbolt.logArgOk_bool
    | (simp only [Perennial.EtcdGrove.bbolt.logArgOk]; itrivial)
    | (iapply Perennial.EtcdGrove.bbolt.logArgOk_of_argWf
       apply Perennial.EtcdGrove.fmt.argWf_of_argsWf
       exact .cons_string _ _ .nil)
    | (iapply Iris.BI.BigSepL.bigSepL_nil.2; iempintro)
    | (iapply Perennial.EtcdGrove.bbolt.logArgOk_of_fmtErrorOk
       · simp [Perennial.EtcdGrove.bbolt.methodVerbs]
       iassumption))))

set_option hygiene false in
/-- An error exit after `db.close()`: `lg.Errorf(fmtS, …)` (`hv` its verbs), the `return nil, err`,
the deferred log (`Hdef`), and `Open`'s error post. -/
macro "open_exit" hv:term:max xs:term:max : tactic => `(tactic| (
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl,
    show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, List.set]
  try wp_auto
  wp_apply wp_boltLog li _ _ _ _ $xs _ iprop(True) _ errorf_mem' $hv rfl $$ Hlgok [Hsl] [] []
    as Hsl -
  · iexact Hsl
  · open_args
  try wp_auto
  wp_bind (App (Val #dv) (Val #()))
  iapply Hdef $$ [err]
  · iexact err
  · first | iassumption | (simp only [fmtErrorOkOrNil]; iassumption)
  iintro err
  try wp_auto
  iapply HΦ
  iframe Hopts HW
  iexists V'
  iframe Ht
  iright; ipureintro; exact ⟨(fun h => by cases h), by assumption⟩))

set_option hygiene false in
/-- An error exit inside the joined branch (`init`/`getPageSize`): log, `return nil, err`, and the
join's error case (`err` an `ok ei` with `Hek : fmtErrorOk`). -/
macro "open_exit_j" hv:term:max xs:term:max : tactic => `(tactic| (
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl,
    show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, List.set]
  try wp_auto
  wp_apply wp_boltLog li _ _ _ _ $xs _ iprop(True) _ errorf_mem' $hv rfl $$ Hlgok [Hsl] [] []
    as Hsl -
  · iexact Hsl
  · open_args
  try wp_auto
  iright
  iexists (GoInterface.ok ei)
  simp only [fmtErrorOkOrNil]
  iframe; iframe #
  ipureintro
  first | exact ⟨rfl, (fun h => nomatch h), by assumption⟩ | exact ⟨trivial, (fun h => nomatch h), by assumption⟩))

/-- **`Open`'s last write of `db` begins** (U11i, U11j; `Open/PoolNew.dp_lock`): the validity token's
share `q` of the client's `boltState γ q` (all of it, `q = 1`; in the crash-mode `Open`, the client's
half: W6) lent to the protocol, which gives back the cell's other half around one step of `Open`'s
(`open_step`). -/
theorem open_lock [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace) (γs : GName)
    (q : Qp) (D : Data) (dp db : Loc) (pth : GoString) :
    dpProt (GF := GF) N γs B.bq q dp db ∗ ghostVar γs (1 : Qp).half 0 ∗
      boltState (GF := GF) ⟨mkGs B, N, B.lvl, pth⟩ q D ⊢
    (∃ ν : Nat, ghostVar B.st q.half (D, ν) ∗ crashPart B q D ν) ∗
      (|={⊤, ⊤ \ ↑(dpN N)}=> ▷ |NC={⊤ \ ↑(dpN N), ⊤}=>
      ghostVar γs (1 : Qp).half 1 ∗ dp ↦{DFrac.own (1 : Qp).half} db) := by
  iintro ⟨#Hinv, Hs, Hst⟩
  unfold boltState boltStateDef boltStateVDef
  rw [bnsOf_mkGs]
  icases Hst with ⟨%ν, Hst, Hbq, Hcp⟩
  isplitl [Hst Hcp]
  · iexists ν; iframe
  iapply dp_lock N γs B.bq q dp db $$ [Hinv Hs Hbq]
  iframe; iframe #

/-- **`Open`'s last write of `db` done, on success**: the token's share back, `db` persistent. -/
theorem open_unlock [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace) (γs : GName)
    (q : Qp) (D : Data) (dp db : Loc) (pth : GoString) :
    dpProt (GF := GF) N γs B.bq q dp db ∗ ghostVar γs (1 : Qp).half 1 ∗ dp ↦ db ∗
      (∃ ν : Nat, ghostVar B.st q.half (D, ν) ∗ crashPart B q D ν) ⊢
    |={⊤}=> dp ↦□ db ∗ boltState (GF := GF) ⟨mkGs B, N, B.lvl, pth⟩ q D := by
  iintro ⟨#Hinv, Hs, Hdp, ⟨%ν, Hst, Hcp⟩⟩
  imod dp_unlock N γs B.bq q dp db $$ [Hinv Hs Hdp] with ⟨Hbq, #Hdp⟩
  · iframe; iframe #
  imodintro
  iframe Hdp
  unfold boltState boltStateDef boltStateVDef
  rw [bnsOf_mkGs]
  iexists ν
  iframe

set_option hygiene false in
/-- `Open`'s next operation (before its write of `db`) with the page pool's lock `Hlk`
(`open_lock`) taken around it (`wp_step_ncfupd`: the lock's closing may use `notCrashed`): the cell's other half back, joined to `Open`'s
(`db`), and the protocol's tag `Hs` at `1`. -/
macro "open_step" : tactic => `(tactic| (
  try wp_pures
  wp_bind
  iapply (wp_step_ncfupd (E2 := ⊤ \ ↑(dpN N)) _ _ _ rfl CoPset.subseteq_top) $$ Hlk
  try wp_auto
  iintro ⟨Hs, Hdp'⟩
  ihave db := (typedPointsto_half_split db_ptr dbl 1).2 $$ [db Hdp']
  · iframe
  imodintro))

set_option hygiene false in
/-- `Open`'s success exit (`return db, nil`) with the client's state `Hst'`: `db` written under
the page pool's protocol (`open_lock`, `open_unlock`), the deferred log (`Hdef`), and the
database. -/
macro "open_ret" : tactic => `(tactic| (
  ihave ⟨Hstq, Hlk⟩ := open_lock B N γs 1 _ db_ptr dbl p.path $$ [Hdpi Hs Hst']
  · iframe; iframe #
  open_step
  try wp_auto
  wp_bind (App (Val #dv) (Val #()))
  iapply Hdef $$ [err]
  · iexact err
  · iexact Herrok
  iintro err
  imod open_unlock B N γs 1 _ db_ptr dbl p.path $$ [Hdpi Hs db Hstq] with ⟨#db, Hst'⟩
  · iframe; iframe #
  try wp_auto
  iapply HΦ
  iframe Hopts HW
  iexists V'
  iframe Ht
  ileft
  isplitr
  · ipureintro; rfl
  ihave Hclo := open_closer B N dbl { p with cs := cs } sp C.txid $$ [Hcore Hclo pathC]
  · iframe; iframe #
  iexists ⟨mkGs B, N, B.lvl, p.path⟩, p.ino
  isplitr
  · ipureintro; exact ⟨rfl, hBl, hl, rfl⟩
  iframe Hst' Hclo
  unfold isBolt boltIno boltWrM
  rw [bnsOf_mkGs]
  iframe Hbwr
  isplitr
  · iexact Hbolt
  isplitr
  · iexists _
    iapply isBoltCoreP_t0At $$ Hcore
  -- (KC-15) the database syncs when the options do (`Sy`: `NoSync`, `NoGrowSync` read off)
  iintro %hSy
  obtain rfl := hnos hSy
  obtain rfl := hngs hSy
  iapply open_boltSyncs $$ [Hcore NoSync NoGrowSync]
  iframe #))

set_option hygiene false in
/-- `Open`'s success exit from the core phase's state `Hstate`. -/
macro "open_ok" : tactic => `(tactic| (
  ihave Hst' : boltState (GF := GF) ⟨mkGs B, N, B.lvl, p.path⟩ 1 D $$ [Hstate]
  · unfold boltState; rw [bnsOf_mkGs, ← hCD]; iexact Hstate
  open_ret))

set_option hygiene false in
/-- The transaction's error exit (`Begin` or `Commit` failed with `ok ei`, `Hek`): log, `db.Close()`,
`return nil, txErr`, the deferred log. -/
macro "open_tx_exit" : tactic => `(tactic| (
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  try wp_auto
  wp_apply wp_boltLog li _ _ [W8 118] _ [GoInterface.ok ei] _ iprop(True) _ errorf_mem'
    fmtVerbs_txErr rfl $$ Hlgok [Hsl] [] [] as Hsl -
  · iexact Hsl
  · open_args
  try wp_auto
  ihave Hclo := open_closer B N dbl { p with cs := cs } sp C.txid $$ [Hcore Hclo pathC]
  · iframe; iframe #
  wp_apply hClose CloseHold.tok dbl ⟨mkGs B, N, B.lvl, p.path⟩ p.ino D $$ [Hclo]
  · simp only [closeTok, closeHold]; unfold isBolt boltIno; rw [bnsOf_mkGs]; iframe Hclo
    isplitr
    · iexact Hbolt
    iexists _; iapply isBoltCoreP_t0At $$ Hcore
  iintro %cerr -
  ihave ⟨-, Hlk⟩ := open_lock B N γs 1 _ db_ptr dbl p.path $$ [Hdpi Hs Hst']
  · iframe; iframe #
  open_step
  try wp_auto
  wp_bind (App (Val #dv) (Val #()))
  iapply Hdef $$ [err]
  · iexact err
  · simp only [fmtErrorOkOrNil]; iexact Hek
  iintro err
  try wp_auto
  iapply HΦ
  iframe Hopts HW
  iexists V'
  iframe Ht
  iright; ipureintro; exact ⟨(fun h => by cases h), by assumption⟩))

/-- **`Open`, generic in how the file is opened** (S3a: the tree's `os.OpenFile` for `Open.spec`,
the shared mode's `os.OpenFile.specCreateS` for `Open.specS`): the opening's resources `Pre`, given
back as `Back x` for some `x` (the tree, or the claim on the name, after the open) on every exit,
and on success the file's inode `i` with `Good x i` (it is the file at the path in `x`) and its
contents `openedF i D`. Everything after the open is this proof's. (#92 2a-bis) The function called, `fv`:
`os.OpenFile`, or the options' own `OpenFile` (`ofFn`). -/
private abbrev openFileDb.spec [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] {X : Type} (Ek : Prop)
    (B : Nat → Prop) (Pre : IProp GF)
    (Back : X → IProp GF) (Good : X → Ino → Prop) (path : GoString) (perm : w32) (D : Data) (fv : GoFunc) : Prop :=
  {{ osInv (GF := GF) ∗ Pre }}
    (App (App (App (Val #fv) (Val #path)) (Val #(W64 0x42))) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); ∃ x : X, Back x ∗
      ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ Good x i⌝ ∗
          os.ownFile f fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) ⟨i, true, true, none, none⟩ ∗
          openedF i D B) ∨
       ⌜err ≠ interface.nil ∧ f = null ∧ Ek⌝) ∗
      fmtErrorOkOrNil err }}

/-- (#92 2a-bis) **The function `Open` opens its file with**: `os.OpenFile` for the default (nil) `OpenFile`, else
the options' own (`dflt`: `os.OpenFile`). -/
private noncomputable def ofFn (o : OptsM) (dflt : GoFunc) : GoFunc :=
  if o.openFile = func.nil then dflt else o.openFile

/-- (#92 2a-bis) `OptsM.ok` but any `OpenFile` (what `Open.wp_proofG` needs; `ofFn` calls the options' own). -/
private def optsOkF (o : OptsM) : Prop :=
  o.readOnly = false ∧ o.pageSize = W64 0 ∧ True ∧ o.mlock = false ∧
    (o.mmapFlags.toNat = 0 ∨ o.mmapFlags.toNat = mapPopulate) ∧ loggerPtrOk o.logger

private theorem optsOkF_of_ok {o : OptsM} (h : o.ok) (f : GoFunc) : optsOkF { o with openFile := f } :=
  ⟨h.1, h.2.1, trivial, h.2.2.2⟩

/-- An opened file's facts hold of it synced: a sync changes no byte's value (each becomes
`durB` of it) and not the size. -/
theorem openOK_synced [ExtSemantics fsExt] [FsSemOk] (C : CommitSt) (D : Data) (m : OsMeta)
    (xs : List ByteG) (h : openOK C D m xs) : openOK C D m.synced (xs.map fun x => durB x.1) := by
  have e : (xs.map fun x => durB x.1).map Prod.fst = xs.map Prod.fst := by
    rw [List.map_map]; rfl
  unfold openOK at *
  rw [e]
  exact h

/-- (2026-12-18, #92 landing 2a) **The closer token** (`boltCloser`): the closer ghost, and half of the
`path` field (the writer side's `dbPathLk` holds the other half) at the database's path, which the
core's `dblAt` names. -/
private theorem open_closer [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace)
    (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) :
    isBoltCoreP (GF := GF) B N db p sp t0 ∗ ghostVar B.clo 1 () ∗
      db.[DB, go!"path"] ↦{DFrac.own (1 : Qp).half} p.path ⊢ boltCloser ⟨mkGs B, N, B.lvl, p.path⟩ := by
  unfold boltCloser isBoltCoreP
  rw [bnsOf_mkGs]
  iintro ⟨⟨#Hd, -⟩, Hc, Hp⟩
  iframe Hc
  iexists db
  iframe Hd Hp

/-- (KC-15) **The database syncs** (`boltSyncs`) from its core (`dblAt`) and the two fields stored off. -/
private theorem open_boltSyncs [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace)
    (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (pth : GoString) :
    isBoltCoreP (GF := GF) B N db p sp t0 ∗ db.[DB, go!"NoSync"] ↦□ false ∗
      db.[DB, go!"NoGrowSync"] ↦□ false ⊢ boltSyncs ⟨mkGs B, N, B.lvl, pth⟩ := by
  unfold boltSyncs isBoltCoreP
  rw [bnsOf_mkGs]
  iintro ⟨⟨Hd, -⟩, #H1, #H2⟩
  iexists db
  iframe Hd H1 H2

set_option maxHeartbeats 4000000 in
private theorem Open.wp_proofG [sync.Assumptions] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    [ThreadBoundLe GF (2 ^ 30 - 1)] [ReceiptBoundLe GF (2 ^ 63)]
    (hName : os.File.Name.spec (GF := GF) (hG := hG))
    (hFlock : flock.spec (GF := GF) (hG := hG))
    (hStat : os.File.Stat.spec (GF := GF) (hG := hG))
    (hSize : os.fileStat.Size.spec (GF := GF) (hG := hG))
    (hNI : DB.needsInit.spec (GF := GF) (hG := hG))
    (hInit : DB.init.spec (GF := GF) (hG := hG))
    (hGPS : DB.getPageSize.spec_own (GF := GF) (hG := hG))
    (hMmap : DB.mmapUnlocked.spec_own (GF := GF) (hG := hG))
    (hLoad : DB.loadFreelist.spec_open (GF := GF) (hG := hG))
    (hSync : DB.hasSyncedFreelist.spec (GF := GF) (hG := hG))
    (hFds : fdatasync.spec (GF := GF) (hG := hG))
    (hPoison : DB.poisonInvalidMeta.spec (GF := GF) (hG := hG))
    (hBegin : DB.Begin.spec (GF := GF) (hG := hG))
    (hCommit : Tx.Commit_err.spec (GF := GF) (hG := hG))
    (hClose : DB.Close.spec (GF := GF) (hG := hG))
    (hclose : DB.close.spec_owned (GF := GF) (hG := hG))
    (hLogger : DB.Logger.spec (GF := GF) (hG := hG))
    (hOptStr : Options.String.spec (GF := GF) (hG := hG))
    (hModeStr : fs.FileMode.String.spec (GF := GF) (hG := hG))
    {X : Type} (Pre : IProp GF) (Back : X → IProp GF) (Good : X → Ino → Prop)
    (N : Namespace) (lv : Nat) (path : GoString) (mode : w32) (opts : Loc) (dq : DFrac) (o : OptsM) (D : Data)
    (Ek : Prop) (B : Nat → Prop) (W : IProp GF)
    (hFs : ¬ FsNoErr → Ek) (hB : ∀ n, B n → Ek ∨ n ≤ 0xFFFFFFFFFFFF)
    (hWto : ∀ dqx (x : time.Duration),
      W ∗ opts.[Options, go!"Timeout"] ↦{dqx} x ⊢ ⌜Ek ∨ x = W64 0⌝)
    (hWnf : ∀ dqx (x : Bool),
      W ∗ opts.[Options, go!"NoFreelistSync"] ↦{dqx} x ⊢ ⌜x = true⌝)
    (hWms : ∀ dqx (x : w64),
      W ∗ opts.[Options, go!"InitialMmapSize"] ↦{dqx} x ⊢ ⌜Ek ∨ sint.Z x ≤ 0xFFFFFFFFFFFF⌝)
    -- (KC-15) when `Sy`, the options sync (`NoSync`, `NoGrowSync` off)
    (Sy : Prop)
    (hWsy : ∀ dqx (x : Bool), W ∗ opts.[Options, go!"NoSync"] ↦{dqx} x ⊢ ⌜Sy → x = false⌝)
    (hWsyg : ∀ dqx (x : Bool), W ∗ opts.[Options, go!"NoGrowSync"] ↦{dqx} x ⊢ ⌜Sy → x = false⌝)
    (hOF : openFileDb.spec (GF := GF) (hG := hG) Ek B Pre Back Good path mode D (ofFn o (functions os.OpenFile []))) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv ∗ ⌜↑N ## ↑osN⌝ ∗ Pre ∗
        optsAt opts dq o ∗ W ∗ ⌜optsOkF o⌝ ∗ (⌜o.logger = GoInterface.nil⌝ ∨ boltLogger o.logger) }}
      (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #path)) (Val #mode)) (Val #opts))
    {{ (db : Loc) (err : GoInterface), RET (PairV #db #err); optsAt opts dq o ∗ W ∗
        (∃ x : X, Back x ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : BoltName) (i : Ino),
              ⌜γ.ns = N ∧ γ.lvl = lv ∧ Good x i ∧ γ.path = path⌝ ∗ isBolt db γ ∗ boltIno γ i ∗ boltState γ 1 D ∗
              boltCloser γ ∗ boltWrM γ 1 false true ∗ (⌜Sy⌝ -∗ boltSyncs γ)) ∨
           ⌜err ≠ GoInterface.nil ∧ Ek⌝)) }} := by
  wp_start as ⟨#Hos, %HN, Hph, Hopts, HW, %Hok, Hlgr⟩
  ihave %Hoptnn := optsAt_nonnull _ _ _ $$ Hopts
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hdbnn⟩
  irename path => Hpathv
  irename mode => Hmodev
  irename options => Hoptsv
  iStructNamed «$r0»
  generalize «$r0_ptr» = dbl at *
  ipersist Hoptsv
  ipersist Hmodev
  ipersist Hpathv
  rw [decide_eq_false Hoptnn]
  try wp_auto
  icases (optsAt_bool_rd opts dq o go!"NoSync" (by decide)) $$ Hopts with
    ⟨%dqx, %nos, Hx, Hback⟩
  icases persistent_entails_left (hWsy dqx nos) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hnos⟩
  · iframe
  try wp_auto
  ihave Hopts := Hback $$ Hx
  icases (optsAt_bool_rd opts dq o go!"NoGrowSync" (by decide)) $$ Hopts with
    ⟨%dqx, %ngs0, Hx, Hback⟩
  icases persistent_entails_left (hWsyg dqx ngs0) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hngs⟩
  · iframe
  try wp_auto
  ihave Hopts := Hback $$ Hx
  opt_rdt (optsAt_mmapFlags_rd opts dq o)
  icases (optsAt_bool_rd opts dq o go!"NoFreelistSync" (by decide)) $$ Hopts with
    ⟨%dqx, %nfs, Hx, Hback⟩
  icases persistent_entails_left (hWnf dqx nfs) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hnfs⟩
  · iframe
  try wp_auto
  ihave Hopts := Hback $$ Hx
  opt_rd (optsAt_bool_rd opts dq o go!"PreLoadFreelist" (by decide))
  opt_rd (optsAt_freelist_rd opts dq o)
  opt_rdt (optsAt_mlock_rd opts dq o)
  opt_rd (optsAt_int_rd opts dq o go!"MaxSize" (by decide))
  try simp only [internal.common.DefaultMaxBatchSize, internal.common.DefaultMaxBatchDelay,
    internal.common.DefaultAllocSize]
  try wp_auto
  -- the statistics
  icases (optsAt_bool_rd opts dq o go!"NoStatistics" (by decide)) $$ Hopts with
    ⟨%dqx, %nst, Hx, Hback⟩
  wp_join iprop((∃ sp : Loc, dbl.[DB, go!"stats"] ↦ sp ∗ Ps sp 1) ∗
      opts.[Options, go!"NoStatistics"] ↦{dqx} nst ∗ db_ptr ↦ dbl) at next with [stats Hx db]
      as ⟨⟨%sp, stats, Hps⟩, Hx, db⟩
  · cases nst
    · wp_auto
      icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hspnn⟩
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists «$r0_ptr»
      iframe stats
      unfold Ps; rw [if_neg Hspnn]; iexists _; iexact «$r0»
    · wp_auto
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists null
      iframe stats
      unfold Ps; simp only [↓reduceIte]; iempintro
  ihave Hopts := Hback $$ Hx
  -- the logger
  icases (optsAt_logger_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  wp_join iprop((∃ lg : GoInterface, dbl.[DB, go!"logger"] ↦ lg ∗ boltLogger lg ∗
      ⌜logPtrTyped lg⌝) ∗ opts.[Options, go!"Logger"] ↦{dqx} (o.logger : Logger) ∗ db_ptr ↦ dbl)
      at next with [logger Hx Hlgr db] as ⟨⟨%lg, logger, #Hlgok, %Hlgty⟩, Hx, db⟩
  · have hpt : logPtrTyped o.logger := loggerPtrOk_logPtrTyped _ Hok.2.2.2.2.2
    rcases hlo : o.logger with li | _
    · simp only [hlo] at hpt ⊢
      icases Hlgr with (%h | #Hb)
      · cases h
      wp_auto
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists _
      iframe logger
      iframe Hb
      ipureintro; exact hpt
    · simp only [hlo] at hpt ⊢
      wp_auto
      wp_apply getDiscardLogger.wp_proofSpec as %lg ⟨#Hd, #Hb, %Ht⟩
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists lg
      iframe logger Hb
      ipureintro; exact Ht
  ihave Hopts := Hback $$ Hx
  ipersist logger
  wp_apply hLogger dbl lg Hdbnn $$ []
  · iframe #
  try wp_auto
  rcases lg with li | _
  rotate_left
  · unfold boltLogger; iexfalso; iexact Hlgok
  ipersist lg
  -- `lg != discardLogger`: the deferred log call, as a deferred function `dv` that logs the result
  wp_apply wp_logger_ne_discard_open (.ok li) Hlgty $$ [] as %b -
  · iframe #
  wp_join iprop((∃ dv : GoFunc, defer ↦ dv ∗ □ (∀ (e : GoInterface) (Ψ : val → IProp GF),
      err_ptr ↦ e -∗ fmtErrorOkOrNil e -∗ (err_ptr ↦ e -∗ Ψ #()) -∗
      WP (App (Val #dv) (Val #())) {{ Ψ }})) ∗ optsAt opts dq o)
      at next with [Hdefer Hopts] as ⟨⟨%dv, Hdefer, #Hdef⟩, Hopts⟩
  · cases b
    · wp_auto
      isplitr
      · ipureintro; rfl
      iframe Hopts
      iexists _; iframe Hdefer
      imodintro; iintro %e %Ψ Herr #Hek HΨ; wp_auto; iapply HΨ $$ Herr
    · wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl,
        show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, List.set]
      try wp_auto
      wp_apply wp_boltLog li _ _ [W8 115, W8 115, W8 115] _
        [interface.mkOk go.string #path, interface.mkOk os.FileMode.ty #mode,
          interface.mkOk (go.GoType.PointerType Options.ty) #opts] _ (optsAt opts dq o) _
        infof_mem fmtVerbs_opening rfl $$ Hlgok [Hsl] [] [Hopts] as Hsl Hopts
      · iexact Hsl
      · simp only [List.zip_cons_cons, List.zip_nil_left]
        isplitr
        · iapply logArgOk_of_argWf
          apply fmt.argWf_of_argsWf
          exact .cons_string _ _ .nil
        isplitr
        · iapply fileMode_logArgOk hModeStr _ _ (by simp [methodVerbs])
        isplitr
        · iapply (options_logArgOk hOptStr opts dq o Hok.2.2.2.2.2) $$ Hpkg
        iempintro
      · iexact Hopts
      isplitr
      · ipureintro; rfl
      iframe Hopts
      iexists _; iframe Hdefer
      imodintro
      iintro %e %Ψ Herr #Hek HΨ
      wp_auto
      cases e with
      | ok ei =>
        ihave #Hek' := fmtErrorOkOrNil_ne (GF := GF) (.ok ei) (by simp) $$ Hek
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨Hsl, -⟩
        simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, List.set]
        try wp_auto
        wp_apply wp_boltLog li _ _ [W8 115, W8 118] _
          [interface.mkOk go.string #path, GoInterface.ok ei] _ iprop(True) _
          errorf_mem' fmtVerbs_failed rfl $$ Hlgok [Hsl] [] [] as Hsl -
        · iexact Hsl
        · log_args_ok
        iapply HΨ $$ Herr
      | nil =>
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨Hsl, -⟩
        try wp_auto
        wp_apply wp_boltLog li _ _ [W8 115] _
          [interface.mkOk go.string #path] _ iprop(True) _
          infof_mem fmtVerbs_success rfl $$ Hlgok [Hsl] [] [] as Hsl -
        · iexact Hsl
        · log_args_ok
        iapply HΨ $$ Herr
  -- the file
  obtain ⟨hro, hps0, hof, hml0, hmf0, hlp⟩ := Hok
  icases (optsAt_readOnly_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  simp only [hro, _root_.Perennial.os.O_RDWR, _root_.Perennial.os.O_RDONLY,
    _root_.Perennial.os.O_CREATE]
  try wp_auto
  ihave Hopts := Hback $$ Hx
  icases (optsAt_openFile_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  try wp_auto
  ihave Hopts := Hback $$ Hx
  -- (#92 2a-bis) `if db.openFile == nil { db.openFile = os.OpenFile }`: the field holds `ofFn o`
  wp_join iprop(dbl.[DB, go!"openFile"] ↦ ofFn o (functions os.OpenFile []) ∗ db_ptr ↦ dbl) with [openFile db]
    as ⟨openFile, db⟩
  all_goals first
    | (rw [ofFn, if_pos Hif]; (try wp_auto); first | (wp_join_done; done) | (iframe; done))
    | (rw [ofFn, if_neg Hif]; first | (wp_join_done; done) | (iframe; done))
    | skip
  try rw [show (W64 2 ||| W64 64 : w64) = W64 0x42 from rfl]
  iStructNamed ops
  ihave Hmf : mapFields (GF := GF) dbl (DFrac.own 1) none $$ [dataref data meta0 meta1]
  · simp only [mapFields]; iframe
  wp_apply hOF $$ [Hph] as %f %err
    ⟨%V', Ht, (⟨%fd, %i, %Hfd, Hf, Hfdo, Hop⟩ | %Herr), #Herrok⟩
  · iframe; iframe #
  rotate_left
  · -- the file did not open
    obtain ⟨Herr, rfl, hk⟩ := Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
    ihave #Hek := fmtErrorOkOrNil_ne (GF := GF) (.ok ei) (by simp) $$ Herrok
    try wp_auto
    wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil func.nil _ none { path := path, ino := 0 } null Hdbnn $$
      [readOnly opened freelist writeAt path Hmf datasz file] as %cerr ⟨readOnly, -⟩
    · iframe; iframe #
      isplitr
      · unfold closeMapRes; iempintro
      ileft; ipureintro; rfl
    open_exit fmtVerbs_openErr [interface.mkOk go.string #path, GoInterface.ok ei]
  -- the file opened
  obtain ⟨rfl, hfd0, hl⟩ := Hfd
  -- the database's file: its path and inode
  obtain ⟨p, rfl, rfl, hpcs⟩ : ∃ p : BFile, p.path = path ∧ p.ino = i ∧ p.cs = none :=
    ⟨{ path := path, ino := i }, rfl, rfl, rfl⟩
  -- (outside a crash invariant until `Open/Mode` chooses the file's mode, before `loadFreelist`)
  unfold openedF
  icases Hop with ⟨%m, %xs, Hfm, Hxs, %Hm, %HBm, #Hrcf⟩
  have hBm := hB _ HBm
  try wp_auto
  wp_apply +noauto hName f fd p.path (DFrac.own 1) $$ [Hf] as Hf
  · iexact Hf
  icases (optsAt_timeout_rd opts dq o) $$ Hopts with ⟨%dqx, %tmo, Hx, Hback⟩
  icases persistent_entails_left (hWto dqx tmo) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %htmo⟩
  · iframe
  -- a persistent receipt of one step (session bbolt-inv: an initialized file's txid, 1, is
  -- `metaR`'s `⧖`), from `flock`'s resolution
  imod preceipt_zero (GF := GF) with #Hrc1
  wp_raise_receipt Hrc1
  ihave Hopts := Hback $$ Hx
  rw [← fileOwn_eq] at *
  wp_apply hFlock dbl f fd p ⟨p.ino, true, true, none, none⟩ (DFrac.own 1) true tmo rfl $$ [file Hf Hfdo] as %ferr
    ⟨file, Hf, #Hfe, Hlk⟩
  · iframe; iframe #
  cases ferr with
  | ok ei =>
    icases Hlk with (⟨%hn, -⟩ | ⟨%hfl, Hfdo⟩)
    · exact absurd hn (by simp)
    have hk : Ek := by
      rcases hfl.2 with h | h
      · exact hFs h
      · rcases htmo with h' | h'
        · exact h'
        · exact absurd h' h
    ihave #Hek := fmtErrorOkOrNil_ne (GF := GF) (.ok ei) (by simp) $$ Hfe
    try wp_auto
    wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil func.nil _ none p f Hdbnn $$
      [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo] as %cerr ⟨readOnly, -⟩
    · iframe; iframe #
      isplitr
      · unfold closeMapRes; iempintro
      iright; iexists fd, p.path, _; iframe; iapply lockToks_unlocked <;> rfl
    open_exit fmtVerbs_lockErr
      [interface.mkOk go.string #(p.path), interface.mkOk go.bool #false, GoInterface.ok ei]
  | nil =>
  icases Hlk with (⟨-, Hfdo, Htok⟩ | ⟨%hn, -⟩)
  rotate_left
  · exact absurd rfl hn.1
  -- (the file-lock semantics, 2026-11-15) the descriptor holds `flock`'s exclusive lock: its token
  -- rides with the `path` field (`dbPathLk`) until `close`
  have hsl : (⟨p.ino, true, true, none, none⟩ : OsFd).setLk .flock (some true) = dbFd p.ino := rfl
  ihave Hfdo : osFd fd (DFrac.own 1) (dbFd p.ino) $$ [Hfdo]
  · rw [← hsl]; iexact Hfdo
  ihave Htok : lockTok .flock fd (dbFd p.ino) $$ [Htok]
  · rw [← hsl]; iexact Htok
  ihave Htok : osLock .flock p.ino fd $$ [Htok]
  · iapply (lockTok_some .flock fd (dbFd p.ino) rfl).1 $$ Htok
  ihave path : dbPathLkW dbl p fd $$ [path Htok]
  · unfold dbPathLkW; iframe; iapply bSyncs_none hpcs
  try wp_auto
  -- the page size
  icases (optsAt_pageSize_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  simp only [hps0]
  try wp_auto
  ihave Hopts := Hback $$ Hx
  ihave #Hcom : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  ihave #Hdps : globalAddr internal.common.DefaultPageSize ↦□ (W64 4096) $$ [Hcom]
  · ihave #H := isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ Hcom
    iexact H
  try wp_auto
  -- the file's size
  obtain ⟨hmaps, hxl, hsz, hbr⟩ := Hm
  wp_apply hStat f fd p.path (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (dbFd p.ino) m $$
    [Hf Hfdo Hfm] as %fi %serr ⟨Hf, Hfdo, Hfm, Hfi, #Hse, -⟩
  · rw [← fileOwn_eq]; iframe; iframe #
  rw [← fileOwn_eq]
  icases Hfi with (⟨%fs, %Hfi, Hfs⟩ | %Hfi)
  rotate_left
  · obtain ⟨Herr, rfl, hfs⟩ := Hfi
    have hk : Ek := hFs (fun h => hfs h.on)
    cases serr with
    | nil => exact absurd rfl Herr
    | ok ei =>
    try wp_auto
    iunfold dbPathLkW at path
    icases path with ⟨path, Htok, -⟩
    wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil _ _ none p f Hdbnn $$
      [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo Htok] as %cerr ⟨readOnly, -⟩
    · iframe; iframe #
      isplitr
      · unfold closeMapRes; iempintro
      iright; iexists fd, p.path, _; iframe; iapply dbFd_lockToks $$ Htok
    open_exit fmtVerbs_statErr [interface.mkOk go.string #(p.path), GoInterface.nil]
  obtain ⟨rfl, rfl⟩ := Hfi
  try wp_auto
  wp_apply hSize fs (W64 m.size) $$ [Hfs] as Hfs
  · iexact Hfs
  try wp_auto
  rw [← hxl]
  wp_apply hNI dbl f fd p (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
    (dbFd p.ino) false xs rfl rfl (by omega) $$ [file pageSize readOnly Hf Hfdo Hxs]
    as %z %zerr ⟨file, pageSize, readOnly, Hf, Hfdo, Hxs, Hz⟩
  · iframe; iframe #
  icases Hz with (%Hz | ⟨%Hzerr, #Hze⟩)
  rotate_left
  · have hk : Ek := hFs Hzerr.2
    cases zerr with
    | nil => exact absurd rfl Hzerr.1
    | ok ei =>
    try wp_auto
    iunfold dbPathLkW at path
    icases path with ⟨path, Htok, -⟩
    wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil _ _ none p f Hdbnn $$
      [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo Htok] as %cerr ⟨readOnly, -⟩
    · iframe; iframe #
      isplitr
      · unfold closeMapRes; iempintro
      iright; iexists fd, p.path, _; iframe; iapply dbFd_lockToks $$ Htok
    open_exit fmtVerbs_metaErr [interface.mkOk go.string #(p.path), GoInterface.ok ei]
  obtain ⟨rfl, hz0, hzi⟩ := Hz
  try wp_auto
  -- a new file, or one an interrupted `init` left, is initialized; an existing one's page size
  -- read
  wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗
      ∃ (m' : OsMeta) (xs' : List ByteG) (C : CommitSt),
        osMeta p.ino (DFrac.own 1) m' ∗ osBytes p.ino 0 (DFrac.own 1) xs' ∗
        ⌜m'.maps = ∅ ∧ xs'.length = m'.size ∧ (m'.size < 2 ^ 62 ∧ m'.size % 4096 = 0) ∧
          openOK C D m' xs' ∧ (Ek ∨ m'.size ≤ 0xFFFFFFFFFFFF)⌝ ∗ ⧖ C.txid ∗
        dbl.[DB, go!"file"] ↦ f ∗ (∃ dqp, dbl.[DB, go!"pageSize"] ↦{dqp} W64 4096) ∗
        (dbl.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦
          methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
        fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
        dbl.[DB, go!"readOnly"] ↦ false ∗ dbl.[DB, go!"opened"] ↦ true ∗
        dbl.[DB, go!"freelist"] ↦ GoInterface.nil ∗ dbPathLkW dbl p fd ∗
        mapFields dbl (DFrac.own 1) none ∗ dbl.[DB, go!"datasz"] ↦ W64 0 ∗
        err_ptr ↦ GoInterface.nil ∗ db_ptr ↦ dbl ∗ defer ↦ dv) ∨
    (∃ e : GoInterface, ⌜v = returnVal #() ∧ e ≠ GoInterface.nil ∧ Ek⌝ ∗ err_ptr ↦ e ∗
      fmtErrorOkOrNil e ∗ db_ptr ↦ null ∗ defer ↦ dv)))
    at next with [Hfm Hxs Hfs file pageSize writeAt Hf Hfdo readOnly opened freelist path Hmf
      datasz err db Hdefer]
  · try wp_auto
    cases z
    · -- an existing file: its page size
      have hne : xs.length ≠ 0 := fun h => absurd (hz0 h) Bool.false_ne_true
      have h0 : m.size ≠ 0 := by omega
      obtain ⟨C, hC⟩ : ∃ C, openOK C D m xs := by
        rcases hbr with h | h
        · exact absurd h.1 h0
        · exact h
      try wp_auto
      have h8 := openOK_size C D m xs hC
      wp_apply hGPS dbl f fd p (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
        (DFrac.own 1) (dbFd p.ino) m xs C rfl rfl hxl (by omega) hsz.1 hC.2.1 hC.1.1 hC.1.2.1
        $$ [file pageSize Hf Hfdo Hfm Hxs] as %gsz %gerr ⟨file, pageSize, Hf, Hfdo, Hfm, Hxs, Hg⟩
      · iframe; iframe #
      icases Hg with (%Hg | ⟨%Hge, #Hek⟩)
      · obtain ⟨rfl, rfl⟩ := Hg
        try wp_auto
        ileft
        isplitr
        · ipureintro; rfl
        iexists m, xs, C
        ihave #HrcC := fileRcpt_get _ C hC.1 hC.2.1 $$ Hrcf
        iframe HrcC
        iframe
        ipureintro
        exact ⟨hmaps, hxl, hsz, hC, hBm⟩
      · have hk : Ek := hFs Hge.2
        cases gerr with
        | nil => exact absurd rfl Hge.1
        | ok ei =>
        try wp_auto
        iunfold dbPathLkW at path
        icases path with ⟨path, Htok, -⟩
        wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil _ _ none p f Hdbnn $$
          [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo Htok] as %cerr ⟨readOnly, -⟩
        · iframe; iframe #
          isplitr
          · unfold closeMapRes; iempintro
          iright; iexists fd, p.path, _; iframe; iapply dbFd_lockToks $$ Htok
        open_exit_j fmtVerbs_psErr [interface.mkOk go.string #(p.path), GoInterface.ok ei]
    · -- a new file, or one an interrupted `init` left (`initPartial`): `init`; a well-formed
      -- one holds no data (`openOK_initPartial`)
      have hD : D = ∅ := by
        rcases hbr with h | ⟨C, hC⟩
        · exact h.2
        · rcases hzi.1 rfl with h | h
          · have := openOK_size C D m xs hC; omega
          · exact openOK_initPartial C D m xs hC hxl h
      subst hD
      have hm16 : m.size ≤ 16384 := by
        rcases hzi.1 rfl with h | h
        · omega
        · have := h.1; rw [List.length_map] at this; omega
      try wp_auto
      ipersist pageSize
      wp_apply hInit dbl f fd p (.ok li) m xs (DFrac.own 1) (DFrac.own 1) Hdbnn hm16 hxl hmaps $$
        [writeAt file Hf Hfdo Hfm Hxs] as %ierr ⟨writeAt, file, Hf, Hfdo, Hir⟩
      · iframe; iframe #
      icases Hir with (⟨%Hie, %m', %xs', Hfm, Hxs, %Hx'⟩ | ⟨%Hie2, #Hek, %m', Hfm⟩)
      · subst Hie
        try wp_auto
        ileft
        isplitr
        · ipureintro; rfl
        iexists m', xs', initC
        obtain ⟨hm1, hm2, hm3⟩ := Hx'
        have hl : xs'.length = 16384 := by rw [← List.length_map Prod.fst, hm3, initImg_length]
        ihave #Hrci : ⧖ initC.txid $$ []
        · iapply (preceipt_mono (GF := GF) (show initC.txid ≤ 0 + 1 by simp [initC])) $$ Hrc1
        iframe Hrci
        iframe; iframe #
        ipureintro
        exact ⟨hm1, hm2, ⟨by omega, by omega⟩, openOK_init m' xs' hm3 hm2, Or.inr (by omega)⟩
      · have hk : Ek := hFs Hie2.2
        cases ierr with
        | nil => exact absurd rfl Hie2.1
        | ok ei =>
        try wp_auto
        iunfold dbPathLkW at path
        icases path with ⟨path, Htok, -⟩
        wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil _ _ none p f Hdbnn $$
          [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo Htok] as %cerr ⟨readOnly, -⟩
        · iframe; iframe #
          isplitr
          · unfold closeMapRes; iempintro
          iright; iexists fd, p.path, _; iframe; iapply dbFd_lockToks $$ Htok
        open_exit_j fmtVerbs_initErr [interface.mkOk go.string #(p.path), GoInterface.ok ei]
  iintro (⟨%Hv, %m', %xs', %C, Hfm, Hxs, %HC, #HrcC, file, ⟨%dqp, pageSize⟩, writeAt, Hf, Hfdo, readOnly,
    opened, freelist, path, Hmf, datasz, err, db, Hdefer⟩ | ⟨%e, %He, err, #Hek, db, Hdefer⟩)
  rotate_left
  · obtain ⟨rfl, hne, hk⟩ := He
    try wp_auto
    wp_bind (App (Val #dv) (Val #()))
    iapply Hdef $$ [err]
    · iexact err
    · iexact Hek
    iintro err
    try wp_auto
    iapply HΦ
    iframe Hopts HW
    iexists V'
    iframe Ht
    iright; ipureintro; exact ⟨hne, hk⟩
  subst Hv
  ipersist pageSize
  ipersist NoSync
  try wp_auto
  -- `if !db.readOnly && !db.NoSync { poisonInvalidMeta(); fdatasync(db) }` (bbolt `c5a6065`,
  -- moved before the mapping by `2f6fcff`; the poisoning since the fork's c7bf5a9, T1b): an
  -- invalid meta slot poisoned when the other is valid (`DB.poisonInvalidMeta.spec`, the file an
  -- image of `D` with `C`'s current slot, `openOK_poison`), then the whole file synced, its bytes
  -- with it (`fdatasync.wp_S`); on an error, `db.close()` (no lock or mapping is held yet)
  obtain ⟨hmaps', hxl', hsz', hC, hBm'⟩ := HC
  wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗
      ∃ (C2 : CommitSt) (m2 : OsMeta) (xs2 : List ByteG),
        osMeta p.ino (DFrac.own 1) m2 ∗ osBytes p.ino 0 (DFrac.own 1) xs2 ∗
        ⌜m2.maps = ∅ ∧ xs2.length = m2.size ∧ (m2.size < 2 ^ 62 ∧ m2.size % 4096 = 0) ∧
          openOK C2 D m2 xs2 ∧ C2.txid = C.txid ∧ (Ek ∨ m2.size ≤ 0xFFFFFFFFFFFF) ∧
          (nos = false → ∃ (m0 : OsMeta) (xs0 : List ByteG),
            m2 = m0.synced ∧ xs2 = xs0.map (fun x => durB x.1))⌝ ∗
        dbl.[DB, go!"file"] ↦ f ∗
        (dbl.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦
          methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
        fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
        dbl.[DB, go!"readOnly"] ↦ false ∗ dbl.[DB, go!"opened"] ↦ true ∗
        dbl.[DB, go!"freelist"] ↦ GoInterface.nil ∗ dbPathLkW dbl p fd ∗
        mapFields dbl (DFrac.own 1) none ∗ dbl.[DB, go!"datasz"] ↦ W64 0 ∗
        err_ptr ↦ GoInterface.nil ∗ db_ptr ↦ dbl ∗ defer ↦ dv) ∨
    (∃ e : GoInterface, ⌜v = returnVal #() ∧ e ≠ GoInterface.nil ∧ Ek⌝ ∗ err_ptr ↦ e ∗
      fmtErrorOkOrNil e ∗ db_ptr ↦ null ∗ defer ↦ dv)))
    at next with [Hfm Hxs file writeAt Hf Hfdo readOnly opened freelist path Hmf datasz err db
      Hdefer]
  · try wp_auto
    cases nos
    · -- `NoSync` false: the poisoning, then the sync
      try wp_auto
      wp_apply hPoison dbl f fd p (DFrac.own 1) DFrac.discard (DFrac.own 1) m' xs'
        (by have := openOK_size C D m' xs' hC; omega) hxl' hsz'.1 hmaps'
        $$ [file writeAt Hf Hfdo Hfm Hxs] as %perr ⟨file, -, writeAt, Hf, Hfdo, Hpr⟩
      · iframe file writeAt Hf Hfdo Hfm Hxs; iframe #
      icases Hpr with (⟨%Hpe, %m'', %xs'', Hfm, Hxs, %Hp⟩ | ⟨%Hpe, #Hek, %m'', Hfm⟩)
      rotate_left
      · have hk : Ek := hFs Hpe.2
        cases perr with
        | nil => exact absurd rfl Hpe.1
        | ok ei =>
        try wp_auto
        iunfold dbPathLkW at path
        icases path with ⟨path, Htok, -⟩
        wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil _ _ none p f Hdbnn $$
          [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo Htok] as %cerr ⟨readOnly, -⟩
        · iframe; iframe #
          isplitr
          · unfold closeMapRes; iempintro
          iright; iexists fd, p.path, _; iframe; iapply dbFd_lockToks $$ Htok
        open_exit_j fmtVerbs_poisonErr [interface.mkOk go.string #(p.path), GoInterface.ok ei]
      subst Hpe
      obtain ⟨hpm, hpl, hps, hpx⟩ := Hp
      obtain ⟨C', hCp, hCtx⟩ : ∃ C' : CommitSt, openOK C' D m'' xs'' ∧ C'.txid = C.txid :=
        ⟨_, openOK_poison C D m' m'' xs' xs'' hC hxl' hpx hps, rfl⟩
      try wp_auto
      wp_apply fdatasync.wp_S hFds dbl f fd p p.ino m'' xs'' (DFrac.own 1) (DFrac.own 1)
        (OsMeta.covers_whole m'' hpl) $$ [file Hf Hfdo Hfm Hxs]
        as %serr ⟨file, Hf, Hfdo, Hsr⟩
      · iframe file Hf Hfdo Hfm Hxs; iframe #
      icases Hsr with (⟨%Hse, Hfm, Hxs⟩ | ⟨%Hse, #Hek, Hfm, Hxs⟩)
      · subst Hse
        try wp_auto
        ileft
        isplitr
        · ipureintro; rfl
        iexists C', m''.synced, xs''.map (fun x => durB x.1)
        iframe Hfm Hxs file writeAt Hf Hfdo readOnly opened freelist path Hmf datasz err db Hdefer
        ipureintro
        refine ⟨hpm, by simp only [List.length_map]; exact hpl,
          by show m''.size < 2 ^ 62 ∧ m''.size % 4096 = 0; rw [hps]; exact hsz',
          openOK_synced C' D m'' xs'' hCp, hCtx,
          by show Ek ∨ m''.size ≤ 0xFFFFFFFFFFFF; rw [hps]; exact hBm',
          fun _ => ⟨m'', xs'', rfl, rfl⟩⟩
      · have hk : Ek := hFs Hse.2
        cases serr with
        | nil => exact absurd rfl Hse.1
        | ok ei =>
        try wp_auto
        iunfold dbPathLkW at path
        icases path with ⟨path, Htok, -⟩
        wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil _ _ none p f Hdbnn $$
          [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo Htok] as %cerr ⟨readOnly, -⟩
        · iframe; iframe #
          isplitr
          · unfold closeMapRes; iempintro
          iright; iexists fd, p.path, _; iframe; iapply dbFd_lockToks $$ Htok
        open_exit_j fmtVerbs_syncErr [interface.mkOk go.string #(p.path), GoInterface.ok ei]
    · -- `NoSync` true: no poisoning, no sync
      try wp_auto
      ileft
      isplitr
      · ipureintro; rfl
      iexists C, m', xs'
      iframe Hfm Hxs file writeAt Hf Hfdo readOnly opened freelist path Hmf datasz err db Hdefer
      ipureintro
      exact ⟨hmaps', hxl', hsz', hC, rfl, hBm', fun h => nomatch h⟩
  -- **the file synced** (unless `NoSync`): `Hfm`/`Hxs` the whole file, with `hsync` (`m'.synced`,
  -- every byte `durB`, when `nos = false`); nothing has carved it yet (W1 allocates its crash
  -- invariant here)
  iintro (⟨%Hv, %C, %m', %xs', Hfm, Hxs, %HC, file, writeAt, Hf, Hfdo, readOnly, opened, freelist,
    path, Hmf, datasz, err, db, Hdefer⟩ | ⟨%e, %He, err, #Hek, db, Hdefer⟩)
  rotate_left
  · obtain ⟨rfl, hne, hk⟩ := He
    try wp_auto
    wp_bind (App (Val #dv) (Val #()))
    iapply Hdef $$ [err]
    · iexact err
    · iexact Hek
    iintro err
    try wp_auto
    iapply HΦ
    iframe Hopts HW
    iexists V'
    iframe Ht
    iright; ipureintro; exact ⟨hne, hk⟩
  subst Hv
  obtain ⟨hmaps', hxl', hsz', hC, htx, hBm', hsync⟩ := HC
  -- the receipt of the poisoned file's txid (the old one's)
  rw [← htx]
  try wp_auto
  rw [recv_eq_func_mk BAnon BAnon]
  try wp_auto
  -- the mapping
  icases (optsAt_int_rd opts dq o go!"InitialMmapSize" (by decide)) $$ Hopts with
    ⟨%dqx, %minsz, Hx, Hback⟩
  icases persistent_entails_left (hWms dqx minsz) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hms⟩
  · iframe
  try wp_auto
  ihave Hopts := Hback $$ Hx
  simp only [hml0]
  ipersist Mlock
  ipersist MmapFlags
  have hmf' : o.mmapFlags = W64 0 ∨ o.mmapFlags = W64 0x8000 := by
    unfold mapPopulate at hmf0
    rcases hmf0 with h | h
    · left; apply BitVec.eq_of_toNat_eq; simpa using h
    · right; apply BitVec.eq_of_toNat_eq; simpa using h
  wp_apply hMmap dbl f fd p (.ok li) o.mmapFlags _ (DFrac.own 1) m' xs' minsz Hdbnn hmaps' hxl'
    (by omega) hmf' (fun _ => openOK_meta C D m' xs' hC) $$
    [MaxSize rwtx file Hf Hfdo Hfm Hxs Hmf datasz] as %merr ⟨Hfix, file, Hf, Hfdo, Hxs, Hmr⟩
  · unfold mmapOwnFix; iframe; iframe #
  unfold mmapOwnFix
  icases Hfix with ⟨-, -, -, MaxSize, -, -, rwtx⟩
  icases Hmr with (⟨%Hme, %base, %L, %HL, Hmf, datasz, Hfm, Hbp, %vf, Hcells⟩ |
    ⟨%Hme, #Hek, Hmf, datasz, %m'', Hfm⟩)
  rotate_left
  · have hk : Ek := by
      rcases Hme.2 with h | h | h
      · exact hFs h
      · have := openOK_size C D m' xs' hC; omega
      · rcases hBm' with h1 | h1
        · exact h1
        rcases hms with h2 | h2
        · exact h2
        exfalso
        have h3 := mmapSizeOf_none_gt _ h
        have e2 : sint.nat minsz = (sint.Z minsz).toNat := rfl
        omega
    cases merr with
    | nil => exact absurd rfl Hme.1
    | ok ei =>
    try wp_auto
    iunfold dbPathLkW at path
    icases path with ⟨path, Htok, -⟩
    wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil _ _ none p f Hdbnn $$
      [readOnly opened freelist writeAt path Hmf datasz file Hf Hfdo Htok] as %cerr ⟨readOnly, -⟩
    · iframe; iframe #
      isplitr
      · unfold closeMapRes; iempintro
      iright; iexists fd, p.path, _; iframe; iapply dbFd_lockToks $$ Htok
    open_exit fmtVerbs_mapErr [interface.mkOk go.string #(p.path), GoInterface.ok ei]
  subst Hme
  try wp_auto
  -- the database's fixed fields
  ipersist stats
  ipersist readOnly
  ipersist StrictMode
  ipersist NoGrowSync
  ipersist NoFreelistSync
  ipersist PreLoadFreelist
  ipersist FreelistType
  ipersist MaxBatchSize
  ipersist MaxBatchDelay
  ipersist AllocSize
  ipersist MaxSize
  ipersist openFile
  ipersist batch
  imod sync.init_Mutex iprop(True) ⊤ _ $$ batchMu [] with #HbatchMu
  · inext; itrivial
  -- the page pool (U11i, `Open/PoolNew`): its `New` reads `Open`'s named result `db`, which
  -- every `return` writes; a `Get` caller lends it a `poolR γbq N P` (the whole `boltState`
  -- validity token `γbq` excluded), and `Open`'s writes hold that token (`dp_lock`)
  imod ghostVar_alloc (GF := GF) () with ⟨%γbq, Hbq⟩
  imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γs, Hs⟩
  icases (ghostVar_split_half γs 1 (0 : Nat)).1 $$ Hs with ⟨Hs, Hs'⟩
  icases (typedPointsto_half_split db_ptr dbl 1).1 $$ db with ⟨db, Hdp⟩
  imod dp_init ⊤ N γs γbq 1 db_ptr dbl $$ [Hs' Hdp] with #Hdpi
  · iframe
  imod init_Pool_all _ _ (poolR γbq N) pageBuf ⊤ $$ [pagePool] with #Hp
  · iframe pagePool
    isplitl
    · iintro !> %P
      unfold sync.newSpec
      iright
      wp_start as HR
      wp_auto
      -- the read `![*DB] #db_ptr` (non-atomic) on a loan of the protocol's (U11j,
      -- `dp_borrow`): the persistent cell (state 2), or a fraction against the lease `P`,
      -- given back after the read (`wp_load_loan`, `P` under two laters the next steps take off)
      unfold poolR
      icases HR with ⟨HP, #Href⟩
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      imod dp_borrow N γs γbq 1 db_ptr dbl P $$ [HP] Hnc with ⟨Hnc, Hb⟩
      · iframe; iframe #
      imodintro
      iframe Hnc
      icases Hb with (⟨#Hdp, HP⟩ | ⟨%q, Hdp, Hloan⟩)
      · wp_auto
        wp_apply wp_slice_make2 (V := w8) $$ [] as %sl ⟨Hsl, -⟩
        · ipureintro; decide
        try wp_auto
        iapply HΦ
        iframe HP; iframe #
        unfold pageBuf
        iexists sl
        rw [show (zero_val w8 : w8) = W8 0 from rfl] at *
        iframe Hsl
        ipureintro; rfl
      · wp_apply (wp_load_loan N γs γbq 1 db_ptr dbl P q) $$ [Hdp Hloan] as HP
        · iframe
        wp_apply wp_slice_make2 (V := w8) $$ [] as %sl ⟨Hsl, -⟩
        · ipureintro; decide
        try wp_auto
        iapply HΦ
        iframe HP; iframe #
        unfold pageBuf
        iexists sl
        rw [show (zero_val w8 : w8) = W8 0 from rfl] at *
        iframe Hsl
        ipureintro; rfl
    · ipureintro; rfl
  ihave #Hpool : (∃ pf : GoFunc,
      (∀ P : IProp GF, sync.isPool dbl.[DB, go!"pagePool"] pf (poolR γbq N P) pageBuf) ∗
      ⌜pf ≠ func.nil⌝) $$ []
  · iexists _
    iframe Hp
    ipureintro; intro h; injection h with _ _ h3; cases h3
  ihave #HNFS : dbl.[DB, go!"NoFreelistSync"] ↦□ true $$ []
  · rw [← hnfs]; iexact NoFreelistSync
  ihave #Hfix : dbFixed (GF := GF) γbq N dbl sp $$ []
  · unfold dbFixed dbLogger
    iframe #
    isplitr
    · ipureintro; exact hmf'
    ipureintro; exact Hlgty
  iclear HNFS
  -- the file's mode (W1, `Open/Mode`): crash mode iff `NoSync` and `NoGrowSync` are off and the
  -- file system does not fail; the file's bytes as bbolt's invariants hold them
  ihave #Hngs0 : (∃ b : Bool, dbl.[DB, go!"NoGrowSync"] ↦□ b) $$ []
  · iexists _; iexact NoGrowSync
  icases Hngs0 with ⟨%ngs, #Hngs⟩
  iapply wp_open_mode _ _ _ _ rfl γbq N dbl p fd C { m' with maps := GMap.singleton base L } xs'
    nos ngs hxl' (fun hfs hnos hngs => by
      obtain ⟨m0, xs0, hms, hxss⟩ := hsync hnos
      have hone : XsOne m' := by rw [hms]; exact xsOne_synced _
      have hdur : ∀ y ∈ xs', y = durB y.1 := by
        rw [hxss]; intro y hy; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; rfl
      refine ⟨by show m'.dhi ≤ m'.dlo; rw [hms]; exact Nat.le_refl _, hdur,
        fun l hl x hx => hone l hl x hx, ?_⟩
      exact open_bDur C D m' _ xs' hC rfl hxl' HL.2.2.2.1 hdur
        (by show m'.lo = m'.size; rw [hms]; rfl) (by show m'.hi = m'.size; rw [hms]; rfl)
        (by show m'.xs = some [m'.size]; rw [hms]; rfl) hsz'.2)
  iframe NoSync Hngs path Hfm Hxs HrcC
  iintro %cs %gcn %m'' %Hm'' #Hmode Hseed path Hfm Hxs
  -- the database's names (W6: allocated here, ahead of the core phase, `openNames`)
  imod openNames_alloc (GF := GF) γbq gcn lv C ⊤ with ⟨%B, %HB, Hnames, Hst1⟩
  obtain ⟨hBbq, hBcn, hBl⟩ := HB
  rw [← hBbq, ← hBcn]
  -- the freelist, the core and the writer phase (`DB.loadFreelist.spec_open`)
  icases dbPathLkW_split _ _ _ $$ path with ⟨path, pathC⟩
  wp_apply hLoad B N dbl sp f fd { p with cs := cs } C base L m'' xs'
    (lfOK_congr (openOK_lfOK N dbl C D m' xs' base L hC hxl' hsz' HL.2.1 HL.2.2.2.2 HN Hdbnn)
      Hm''.1 Hm''.2) hfd0 $$
    [metalock mmaplock statlock opened freelist writeAt rwtx file path datasz Hmf Hfm Hf Hfdo Hps
      Hxs Hbp Hcells freelistLoad Hnames HrcC Hmode] as Hlf
  · unfold lfPre
    rw [← hxl']
    iframe; iframe #
    done
  iunfold lfPost at Hlf
  icases Hlf with ⟨%fl, %fli, #Hcore, #Hpl, Hw, Hst, Hflo, Hsp, Hcls, Hopn, Hclo, Hwro, Hrwh, %Hwok⟩
  -- the client's committed data (`st`'s other half, the token, the crash part)
  ihave Hstate : boltStateDef (GF := GF) B 1 (treeData C) $$ [Hst1 Hbq Hseed]
  · unfold boltStateDef boltStateVDef; iexists C.txid; iframe
    unfold crashPart
    iexists (cs.map CsN.cg)
    iframe Hseed
    iapply bMode_cnReg B N dbl { p with cs := cs } $$ Hmode
  have hCD : treeData C = D := hC.2.2.2.2.2.2.2
  -- the writer side `W`: `loadFreelist`'s, or with the file's metadata after the sync below
  have hWC : (lfW C base L m'' xs' f fd fl fli).C = C := rfl
  have hWms : (lfW C base L m'' xs' f fd fl fli).ms = some (base, L) := rfl
  have hWfl : (lfW C base L m'' xs' f fd fl fli).fl = fl := rfl
  have hWfli : (lfW C base L m'' xs' f fd fl fli).fli = fli := rfl
  generalize lfW C base L m'' xs' f fd fl fli = W
    at Hwok hWC hWms hWfl hWfli ⊢
  try wp_auto
  -- the writer side `W`
  try wp_auto
  cases nfs
  · exact absurd hnfs (by decide)
  · -- `NoFreelistSync` (`Open.spec`'s options): done, no `hasSyncedFreelist()` call
    have hOW := open_writer (GF := GF) ⊤ B N dbl { p with cs := cs } sp _ Hwok (by rw [hWms]; simp)
    rw [hWC, hWfl, hWfli] at hOW
    imod hOW $$ [Hcore Hpl rwlock Hw Hst Hflo Hsp Hcls Hopn Hwro Hrwh] with ⟨#Hbolt, Hbwr⟩
    · iframe; iframe #
    open_ok

/-! ## The crash-mode `Open` (W6, `Open.spec` at the holder `inv`): the existing-file path, its commit point right after
`OpenFile` (`Open/CommitInit.open_commitC`) -/

/-- **The crash-mode open of the database file** (`Open.spec`'s at the holder `inv`; `openFileDb.spec` with no contents:
on success the inode `i` with `Good x i`, and what `Open` holds of it, `Opened i` (`openedC`: the
caller's update over an existing file, or the created file, its update committed at the create)). -/
private abbrev openFileDbC.spec [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] {X : Type} (Ek : Prop)
    (Pre : IProp GF) (Back : X → IProp GF) (Good : X → Ino → Prop)
    (Opened : Ino → IProp GF) (path : GoString) (perm : w32) : Prop :=
  {{ osInv (GF := GF) ∗ ⧖ initC.txid ∗ Pre }}
    (App (App (App (Val (@! os.OpenFile)) (Val #path)) (Val #(W64 0x42))) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); ∃ x : X, Back x ∗
      ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ Good x i⌝ ∗
          os.ownFile f fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) ⟨i, true, true, none, none⟩ ∗
          Opened i) ∨
       ⌜err ≠ interface.nil ∧ f = null ∧ Ek⌝) ∗
      fmtErrorOkOrNil err }}

/-- `openOK` reads the `OsMeta`'s size only. -/
private theorem openOK_congr [ExtSemantics fsExt] [FsSemOk] {C : CommitSt} {D : Data} {m m' : OsMeta}
    {xs : List ByteG} (h : openOK C D m xs) (hs : m'.size = m.size) : openOK C D m' xs := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨a1, a2, a3, a4, by rw [hs]; exact a5, a6, a7, a8⟩

/-- The sync options of crash mode (`bSyncs`), from the fields. -/
private theorem bSyncs_of_some [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (db : Loc) {p : BFile}
    {c : CsN} (h : p.cs = some c) :
    (db.[DB, go!"NoSync"] ↦□ false ∗ db.[DB, go!"NoGrowSync"] ↦□ false : IProp GF) ⊢
      bSyncs db p := by
  unfold bSyncs; rw [h]

/-- **The crash mode `open_commitC` chose** (`bMode`'s crash branch). -/
private theorem bMode_of_some [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace)
    (db : Loc) {p : BFile} {c : CsN} (h : p.cs = some c) (hgc : c.gc = B.bq) (hN : c.N = crashN N)
    (hfs : FsNoErr) :
    bCsInv (GF := GF) p ∗ bSyncs db p ∗ cnReg B (some c.cg) ⊢ bMode B.bq B.cn N db p := by
  unfold bMode cnReg
  rw [h]
  dsimp only
  iintro ⟨#H1, #H2, #H3⟩
  iframe H1 H2 H3
  ipureintro; exact ⟨hgc, hN, hfs⟩

/-- The crash invariant's namespace `crashN N` is disjoint from OsFs's. -/
private theorem bNsOk_crash {p : BFile} {c : CsN} {N : Namespace} (h : p.cs = some c)
    (hN : c.N = crashN N) (hd : (↑N : CoPset) ## ↑osN) : bNsOk p := by
  have hN' : c.N = N .@ "crash" := hN
  intro c' hc' x hx
  rw [h] at hc'; cases hc'
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    hd x ⟨nclose_subseteq N "crash" x (hN' ▸ hp), hx⟩⟩

/-- `initC`'s txid is one step's. -/
private theorem initC_txid_le : initC.txid ≤ 0 + 1 := Nat.le_of_eq rfl

set_option maxHeartbeats 4000000 in
/-- **`Open` of an existing file in crash mode, generic in how the file is opened**
(`Open.wp_proofG`'s shape): right after `OpenFile` the atomic update commits (`open_commitC`), so
the file is in its crash invariant from then on and every later error is refuted (crash mode records
`FsNoErr`); the reads (`Stat`, `needsInit`, `getPageSize`) take fractions of bbolt's shares,
a file `needsInit` keeps is not re-initialized (its condition `initRedo` refuted at the commit, or
`openOK_metaOverPages`), one it re-initializes is initialized in crash mode (`DB.init.specC`), the sync is `fdatasync.wp_R`'s
(or `wp_Pz`'s), the mapping `mmapUnlocked.spec_ownB`'s,
and the core phase starts from the names the commit allocated. -/
private theorem Open.wp_proofGC [sync.Assumptions] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    [ThreadBoundLe GF (2 ^ 30 - 1)] [ReceiptBoundLe GF (2 ^ 63)]
    (hName : os.File.Name.spec (GF := GF) (hG := hG))
    (hFlock : flock.spec (GF := GF) (hG := hG))
    (hStat : os.File.Stat.spec (GF := GF) (hG := hG))
    (hSize : os.fileStat.Size.spec (GF := GF) (hG := hG))
    (hNI : DB.needsInit.spec (GF := GF) (hG := hG))
    (hGPS : DB.getPageSize.spec_own (GF := GF) (hG := hG))
    (hMmapB : DB.mmapUnlocked.spec_ownB (GF := GF) (hG := hG))
    (hLoad : DB.loadFreelist.spec_open (GF := GF) (hG := hG))
    (hFds : fdatasync.spec (GF := GF) (hG := hG))
    (hPzC : DB.poisonInvalidMeta.spec_ownC (GF := GF) (hG := hG))
    (hclose : DB.close.spec_owned (GF := GF) (hG := hG))
    (hLogger : DB.Logger.spec (GF := GF) (hG := hG))
    (hOptStr : Options.String.spec (GF := GF) (hG := hG))
    (hModeStr : fs.FileMode.String.spec (GF := GF) (hG := hG))
    (hInitC : DB.init.specC (GF := GF) (hG := hG))
    {X : Type} (Pre : IProp GF) (Back : X → IProp GF) (Good : X → Ino → Prop)
    (N : Namespace) (lv : Nat) (path : GoString) (mode : w32) (opts : Loc) (dq : DFrac) (o : OptsM) (D : Data)
    (Q : BoltName → Ino → IProp GF) (Ek : Prop) (W : IProp GF) (hfs : FsNoErr)
    (hWto : ∀ dqx (x : time.Duration),
      W ∗ opts.[Options, go!"Timeout"] ↦{dqx} x ⊢ ⌜False ∨ x = W64 0⌝)
    (hWnf : ∀ dqx (x : Bool),
      W ∗ opts.[Options, go!"NoFreelistSync"] ↦{dqx} x ⊢ ⌜x = true⌝)
    (hWms : ∀ dqx (x : w64),
      W ∗ opts.[Options, go!"InitialMmapSize"] ↦{dqx} x ⊢ ⌜False ∨ sint.Z x ≤ 0xFFFFFFFFFFFF⌝)
    (hWns : ∀ dqx (x : Bool), W ∗ opts.[Options, go!"NoSync"] ↦{dqx} x ⊢ ⌜x = false⌝)
    (hWngs : ∀ dqx (x : Bool), W ∗ opts.[Options, go!"NoGrowSync"] ↦{dqx} x ⊢ ⌜x = false⌝)
    (hOF : openFileDbC.spec (GF := GF) (hG := hG) Ek Pre Back Good (openedC N lv path D Q) path mode) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv ∗ ⌜↑N ## ↑osN⌝ ∗ Pre ∗
        optsAt opts dq o ∗ W ∗ ⌜o.ok⌝ ∗ (⌜o.logger = GoInterface.nil⌝ ∨ boltLogger o.logger) }}
      (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #path)) (Val #mode)) (Val #opts))
    {{ (db : Loc) (err : GoInterface), RET (PairV #db #err); optsAt opts dq o ∗ W ∗
        (∃ x : X, Back x ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : BoltName) (i : Ino), ⌜γ.ns = N ∧ γ.lvl = lv ∧ Good x i ∧ γ.path = path⌝ ∗
              isBolt db γ ∗ boltIno γ i ∗ boltState γ (1 : Qp).half D ∗ boltCloser γ ∗ boltWr γ 1 false ∗
              boltSyncs γ ∗ Q γ i) ∨
           ⌜err ≠ GoInterface.nil ∧ Ek⌝)) }} := by
  wp_start as ⟨#Hos, %HN, Hph, Hopts, HW, %Hok, Hlgr⟩
  ihave %Hoptnn := optsAt_nonnull _ _ _ $$ Hopts
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hdbnn⟩
  irename path => Hpathv
  irename mode => Hmodev
  irename options => Hoptsv
  iStructNamed «$r0»
  generalize «$r0_ptr» = dbl at *
  ipersist Hoptsv
  ipersist Hmodev
  ipersist Hpathv
  rw [decide_eq_false Hoptnn]
  try wp_auto
  icases (optsAt_bool_rd opts dq o go!"NoSync" (by decide)) $$ Hopts with
    ⟨%dqx, %nos, Hx, Hback⟩
  icases persistent_entails_left (hWns dqx nos) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hnos⟩
  · iframe
  subst hnos
  try wp_auto
  ihave Hopts := Hback $$ Hx
  icases (optsAt_bool_rd opts dq o go!"NoGrowSync" (by decide)) $$ Hopts with
    ⟨%dqx, %ngs, Hx, Hback⟩
  icases persistent_entails_left (hWngs dqx ngs) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hngs⟩
  · iframe
  subst hngs
  try wp_auto
  ihave Hopts := Hback $$ Hx
  opt_rdt (optsAt_mmapFlags_rd opts dq o)
  icases (optsAt_bool_rd opts dq o go!"NoFreelistSync" (by decide)) $$ Hopts with
    ⟨%dqx, %nfs, Hx, Hback⟩
  icases persistent_entails_left (hWnf dqx nfs) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hnfs⟩
  · iframe
  try wp_auto
  ihave Hopts := Hback $$ Hx
  opt_rd (optsAt_bool_rd opts dq o go!"PreLoadFreelist" (by decide))
  opt_rd (optsAt_freelist_rd opts dq o)
  opt_rdt (optsAt_mlock_rd opts dq o)
  opt_rd (optsAt_int_rd opts dq o go!"MaxSize" (by decide))
  try simp only [internal.common.DefaultMaxBatchSize, internal.common.DefaultMaxBatchDelay,
    internal.common.DefaultAllocSize]
  try wp_auto
  -- the statistics
  icases (optsAt_bool_rd opts dq o go!"NoStatistics" (by decide)) $$ Hopts with
    ⟨%dqx, %nst, Hx, Hback⟩
  wp_join iprop((∃ sp : Loc, dbl.[DB, go!"stats"] ↦ sp ∗ Ps sp 1) ∗
      opts.[Options, go!"NoStatistics"] ↦{dqx} nst ∗ db_ptr ↦ dbl) at next with [stats Hx db]
      as ⟨⟨%sp, stats, Hps⟩, Hx, db⟩
  · cases nst
    · wp_auto
      icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hspnn⟩
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists «$r0_ptr»
      iframe stats
      unfold Ps; rw [if_neg Hspnn]; iexists _; iexact «$r0»
    · wp_auto
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists null
      iframe stats
      unfold Ps; simp only [↓reduceIte]; iempintro
  ihave Hopts := Hback $$ Hx
  -- the logger
  icases (optsAt_logger_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  wp_join iprop((∃ lg : GoInterface, dbl.[DB, go!"logger"] ↦ lg ∗ boltLogger lg ∗
      ⌜logPtrTyped lg⌝) ∗ opts.[Options, go!"Logger"] ↦{dqx} (o.logger : Logger) ∗ db_ptr ↦ dbl)
      at next with [logger Hx Hlgr db] as ⟨⟨%lg, logger, #Hlgok, %Hlgty⟩, Hx, db⟩
  · have hpt := OptsM.ok_logPtrTyped o Hok
    rcases hlo : o.logger with li | _
    · simp only [hlo] at hpt ⊢
      icases Hlgr with (%h | #Hb)
      · cases h
      wp_auto
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists _
      iframe logger
      iframe Hb
      ipureintro; exact hpt
    · simp only [hlo] at hpt ⊢
      wp_auto
      wp_apply getDiscardLogger.wp_proofSpec as %lg ⟨#Hd, #Hb, %Ht⟩
      isplitr
      · ipureintro; rfl
      iframe Hx db
      iexists lg
      iframe logger Hb
      ipureintro; exact Ht
  ihave Hopts := Hback $$ Hx
  ipersist logger
  wp_apply +noauto hLogger dbl lg Hdbnn $$ []
  · iframe #
  -- a persistent receipt of one step (`initC.txid`: a created file's record, `open_au_create`),
  -- from the step of `lg`'s zero value
  imod preceipt_zero (GF := GF) with #Hrc1
  -- (two explicit steps, `$r0`'s and `lg`'s `let`s: a `repeat (fail_if_success wp_bind …; wp_pure)`
  -- here made the declaration time out at `whnf`)
  wp_pure
  wp_pure
  wp_bind (App (Val (GoInstruction (GoZeroVal _))) (Val _))
  iapply wp_go_step_preceipt'
  case hv => exact isPanic_intoVal _
  isplitr
  · iexact Hrc1
  iclear Hrc1
  inext
  iintro - #Hrc1 -
  iapply wp_value'
  ihave #Hrci : ⧖ initC.txid $$ []
  · iapply (preceipt_mono (GF := GF) initC_txid_le) $$ Hrc1
  try wp_auto
  rcases lg with li | _
  rotate_left
  · unfold boltLogger; iexfalso; iexact Hlgok
  ipersist lg
  -- `lg != discardLogger`: the deferred log call, as a deferred function `dv` that logs the result
  wp_apply wp_logger_ne_discard_open (.ok li) Hlgty $$ [] as %b -
  · iframe #
  wp_join iprop((∃ dv : GoFunc, defer ↦ dv ∗ □ (∀ (e : GoInterface) (Ψ : val → IProp GF),
      err_ptr ↦ e -∗ fmtErrorOkOrNil e -∗ (err_ptr ↦ e -∗ Ψ #()) -∗
      WP (App (Val #dv) (Val #())) {{ Ψ }})) ∗ optsAt opts dq o)
      at next with [Hdefer Hopts] as ⟨⟨%dv, Hdefer, #Hdef⟩, Hopts⟩
  · cases b
    · wp_auto
      isplitr
      · ipureintro; rfl
      iframe Hopts
      iexists _; iframe Hdefer
      imodintro; iintro %e %Ψ Herr #Hek HΨ; wp_auto; iapply HΨ $$ Herr
    · wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl,
        show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, List.set]
      try wp_auto
      wp_apply wp_boltLog li _ _ [W8 115, W8 115, W8 115] _
        [interface.mkOk go.string #path, interface.mkOk os.FileMode.ty #mode,
          interface.mkOk (go.GoType.PointerType Options.ty) #opts] _ (optsAt opts dq o) _
        infof_mem fmtVerbs_opening rfl $$ Hlgok [Hsl] [] [Hopts] as Hsl Hopts
      · iexact Hsl
      · simp only [List.zip_cons_cons, List.zip_nil_left]
        isplitr
        · iapply logArgOk_of_argWf
          apply fmt.argWf_of_argsWf
          exact .cons_string _ _ .nil
        isplitr
        · iapply fileMode_logArgOk hModeStr _ _ (by simp [methodVerbs])
        isplitr
        · iapply (options_logArgOk hOptStr opts dq o Hok.2.2.2.2.2) $$ Hpkg
        iempintro
      · iexact Hopts
      isplitr
      · ipureintro; rfl
      iframe Hopts
      iexists _; iframe Hdefer
      imodintro
      iintro %e %Ψ Herr #Hek HΨ
      wp_auto
      cases e with
      | ok ei =>
        ihave #Hek' := fmtErrorOkOrNil_ne (GF := GF) (.ok ei) (by simp) $$ Hek
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨Hsl, -⟩
        simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, List.set]
        try wp_auto
        wp_apply wp_boltLog li _ _ [W8 115, W8 118] _
          [interface.mkOk go.string #path, GoInterface.ok ei] _ iprop(True) _
          errorf_mem' fmtVerbs_failed rfl $$ Hlgok [Hsl] [] [] as Hsl -
        · iexact Hsl
        · log_args_ok
        iapply HΨ $$ Herr
      | nil =>
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨Hsl, -⟩
        try wp_auto
        wp_apply wp_boltLog li _ _ [W8 115] _
          [interface.mkOk go.string #path] _ iprop(True) _
          infof_mem fmtVerbs_success rfl $$ Hlgok [Hsl] [] [] as Hsl -
        · iexact Hsl
        · log_args_ok
        iapply HΨ $$ Herr
  -- the file
  obtain ⟨hro, hps0, hof, hml0, hmf0, hlp⟩ := Hok
  icases (optsAt_readOnly_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  simp only [hro, _root_.Perennial.os.O_RDWR, _root_.Perennial.os.O_RDONLY,
    _root_.Perennial.os.O_CREATE]
  try wp_auto
  ihave Hopts := Hback $$ Hx
  icases (optsAt_openFile_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  simp only [hof]
  try wp_auto
  ihave Hopts := Hback $$ Hx
  rw [show (W64 2 ||| W64 64 : w64) = W64 0x42 from rfl]
  iStructNamed ops
  ihave Hmf : mapFields (GF := GF) dbl (DFrac.own 1) none $$ [dataref data meta0 meta1]
  · simp only [mapFields]; iframe
  wp_apply hOF $$ [Hph] as %f %err ⟨%x, Ht, (⟨%fd, %i, %Hfd, Hf, Hfdo, Hop⟩ | %Herr), #Herrok⟩
  · iframe; iframe #
  rotate_left
  · -- the file did not open (the update not fired)
    obtain ⟨Herr, rfl, hk⟩ := Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
    ihave #Hek := fmtErrorOkOrNil_ne (GF := GF) (.ok ei) (by simp) $$ Herrok
    try wp_auto
    wp_apply hclose dbl (.ok li) (DFrac.own 1) GoInterface.nil func.nil _ none { path := path, ino := 0 } null Hdbnn $$
      [readOnly opened freelist writeAt path Hmf datasz file] as %cerr ⟨readOnly, -⟩
    · iframe; iframe #
      isplitr
      · unfold closeMapRes; iempintro
      ileft; ipureintro; rfl
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl,
      show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, List.set]
    try wp_auto
    wp_apply wp_boltLog li _ _ _ _ [interface.mkOk go.string #path, GoInterface.ok ei] _ iprop(True) _
      errorf_mem' fmtVerbs_openErr rfl $$ Hlgok [Hsl] [] [] as Hsl -
    · iexact Hsl
    · open_args
    try wp_auto
    wp_bind (App (Val #dv) (Val #()))
    iapply Hdef $$ [err]
    · iexact err
    · iexact Herrok
    iintro err
    try wp_auto
    iapply HΦ
    iframe Hopts HW
    iexists x
    iframe Ht
    iright; ipureintro; exact ⟨(fun h => by cases h), hk⟩
  -- the file opened: **the commit point**. An existing file: the update fires now (`open_commitC`;
  -- B4-R (C1′): opened with the generation's token, `wp_ncfupd`, `osAUnc_au`),
  -- the file goes into its crash invariant idle at its committed state, the database's names are
  -- allocated; a created file: the update fired at the create (`open_au_create`), the file in its
  -- crash invariant at phase `init`
  obtain ⟨rfl, hfd0, hgood⟩ := Hfd
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hst : |={⊤}=> notCrashed (GF := GF) ∗ ∃ (B : BNs) (c : CsN) (m : OsMeta) (xs : List ByteG),
      ⌜c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ xs.length = m.size ∧ m.size < 2 ^ 62 ∧ B.lvl = lv⌝ ∗
      bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
      Q ⟨mkGs B, N, B.lvl, path⟩ i ∗ openStC D { path := path, ino := i, cs := some c } c B m xs $$ [Hop Hnc]
  · unfold openedC
    icases Hop with (⟨%P, %Xf, %E, %hE, %hP, Hau⟩ | Hcr)
    · ihave Hau := osAUnc_au _ _ _ E $$ [Hnc Hau]
      · iframe
      imod open_commitC (GF := GF) N lv E hE Xf path i D (fun γ => iprop(notCrashed (GF := GF) ∗ Q γ i)) hfs P hP
          $$ [Hau] with ⟨%B, %c, %m, %xs, %Hcm, #Hci, #Hreg, ⟨Hnc, HQ⟩, Hcst⟩
      · iframe Hau; iexact Hrci
      imodintro
      iframe Hnc
      iexists B, c, m, xs
      iframe Hci Hreg HQ Hcst
      ipureintro; exact Hcm
    · unfold openCreatedI
      icases Hcr with ⟨%B, %c, %Hc, #Hci, #Hreg, Hfi, Hnames, Hcst, HQ⟩
      imodintro
      iframe Hnc
      iexists B, c, newMeta, []
      iframe Hci Hreg HQ
      isplitr
      · have hsz0 : newMeta.size = 0 := rfl
        ipureintro; exact ⟨Hc.1, Hc.2.1, rfl, rfl, by rw [hsz0]; omega, Hc.2.2.2⟩
      unfold openStC
      iright
      iframe Hfi Hnames Hcst
      have hsz0 : newMeta.size = 0 := rfl
      ipureintro; exact ⟨Hc.2.2.1, Or.inl rfl, by rw [hsz0]; omega⟩
  imod Hst with ⟨Hnc, %B, %c, %m, %xs, %Hcm, #Hci, #Hreg, HQ, Hdisj⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  obtain ⟨hcgc, hcN, hmaps, hxl, hlt, hBl⟩ := Hcm
  generalize hp : ({ path := path, ino := i, cs := some c } : BFile) = p
  obtain ⟨hpp, hpi, hpc⟩ : p.path = path ∧ p.ino = i ∧ p.cs = some c := by
    subst hp; exact ⟨rfl, rfl, rfl⟩
  subst hpp hpi
  clear hp
  have hns : bNsOk p := bNsOk_crash hpc hcN HN
  ipersist NoSync
  ipersist NoGrowSync
  ihave #Hsy : bSyncs (GF := GF) dbl p $$ []
  · iapply bSyncs_of_some dbl hpc; iframe #
  try wp_auto
  wp_apply +noauto hName f fd p.path (DFrac.own 1) $$ [Hf] as Hf
  · iexact Hf
  icases (optsAt_timeout_rd opts dq o) $$ Hopts with ⟨%dqx, %tmo, Hx, Hback⟩
  icases persistent_entails_left (hWto dqx tmo) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %htmo⟩
  · iframe
  have htmo0 : tmo = W64 0 := htmo.resolve_left id
  try wp_auto
  ihave Hopts := Hback $$ Hx
  rw [← fileOwn_eq] at *
  wp_apply hFlock dbl f fd p ⟨p.ino, true, true, none, none⟩ (DFrac.own 1) true tmo rfl $$
    [file Hf Hfdo] as %ferr ⟨file, Hf, #Hfe, Hlk⟩
  · iframe; iframe #
  cases ferr with
  | ok ei =>
    icases Hlk with (⟨%hn, -⟩ | ⟨%hfl, -⟩)
    · exact absurd hn (by simp)
    exfalso
    rcases hfl.2 with h | h
    · exact h hfs
    · exact h htmo0
  | nil =>
  icases Hlk with (⟨-, Hfdo, Htok⟩ | ⟨%hn, -⟩)
  rotate_left
  · exact absurd rfl hn.1
  have hsl : (⟨p.ino, true, true, none, none⟩ : OsFd).setLk .flock (some true) = dbFd p.ino := rfl
  ihave Hfdo : osFd fd (DFrac.own 1) (dbFd p.ino) $$ [Hfdo]
  · rw [← hsl]; iexact Hfdo
  ihave Htok : lockTok .flock fd (dbFd p.ino) $$ [Htok]
  · rw [← hsl]; iexact Htok
  ihave Htok : osLock .flock p.ino fd $$ [Htok]
  · iapply (lockTok_some .flock fd (dbFd p.ino) rfl).1 $$ Htok
  ihave path : dbPathLkW dbl p fd $$ [path Htok]
  · unfold dbPathLkW; iframe; iframe #
  try wp_auto
  -- the page size
  icases (optsAt_pageSize_rd opts dq o) $$ Hopts with ⟨%dqx, Hx, Hback⟩
  simp only [hps0]
  try wp_auto
  ihave Hopts := Hback $$ Hx
  ihave #Hcom : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  ihave #Hdps : globalAddr internal.common.DefaultPageSize ↦□ (W64 4096) $$ [Hcom]
  · ihave #H := isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ Hcom
    iexact H
  try wp_auto
  -- the file's size (a fraction of bbolt's share of the `OsMeta`)
  icases openStC_acc D p c hpc B m xs $$ Hdisj with ⟨%qm, Hfm, Hxs, Hdback⟩
  wp_apply hStat f fd p.path (DFrac.own 1) (DFrac.own 1) (DFrac.own qm) (dbFd p.ino) m $$
    [Hf Hfdo Hfm] as %fi %serr ⟨Hf, Hfdo, Hfm, Hfi, #Hse, -⟩
  · rw [← fileOwn_eq]; iframe; iframe #
  rw [← fileOwn_eq]
  icases Hfi with (⟨%fs, %Hfi, Hfs⟩ | %Hfi)
  rotate_left
  · exact absurd hfs.on Hfi.2.2
  obtain ⟨rfl, rfl⟩ := Hfi
  try wp_auto
  wp_apply hSize fs (W64 m.size) $$ [Hfs] as Hfs
  · iexact Hfs
  try wp_auto
  rw [← hxl]
  -- `needsInit` (bbolt's share of the bytes): an existing file's valid meta over its pages refutes
  -- its re-initialization; a created one is empty, initialized
  wp_apply hNI dbl f fd p (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (p.dq (DFrac.own 1))
    (dbFd p.ino) false xs rfl rfl (by omega) $$ [file pageSize readOnly Hf Hfdo Hxs]
    as %z %zerr ⟨file, pageSize, readOnly, Hf, Hfdo, Hxs, Hz⟩
  · iframe; iframe #
  icases Hz with (%Hz | ⟨%Hzerr, #Hze⟩)
  rotate_left
  · exact absurd hfs Hzerr.2
  obtain ⟨rfl, hz0, hzp, hzm, hzr⟩ := Hz
  ihave Hdisj := Hdback $$ Hfm Hxs
  try wp_auto
  wp_join (Q := fun v => iprop(⌜v = executeVal⌝ ∗
      ∃ (C : CommitSt) (m : OsMeta) (xs : List ByteG),
        ⌜openOK C D m xs ∧ m.maps = ∅ ∧ xs.length = m.size ∧ 8192 ≤ m.size ∧ m.size < 2 ^ 62 ∧
          m.size % 4096 = 0 ∧ m.size ≤ 0xFFFFFFFFFFFF ∧ m.lo = m.size ∧ m.hi = m.size ∧
          treeData C = D⌝ ∗
        bMeta p C [] m ∗ bBytes p 0 (DFrac.own 1) xs ∗ ⧖ C.txid ∗ openNames B C ∗
        boltStateDef B (1 : Qp).half (treeData C) ∗ dbl.[DB, go!"pageSize"] ↦□ W64 4096 ∗
        dbl.[DB, go!"file"] ↦ f ∗
        (dbl.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦
          methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
        fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
        err_ptr ↦ GoInterface.nil ∗ db_ptr ↦ dbl)) at next with [Hdisj file pageSize writeAt Hf Hfdo err db]
  · try wp_auto
    unfold openStC
    icases Hdisj with (⟨%C, %Hc, Hm, Hb, #HrcC, Hnames, Hcst⟩ | ⟨%Hc, Hfi, Hnames, Hcst⟩)
    · -- a file `needsInit` keeps: not initialized; its page size
      obtain ⟨hok, h8, hlt, hal, hmx, hmlo, hmhi, hnr⟩ := Hc
      cases z
      rotate_left
      · exfalso
        rcases hzm rfl with ⟨j, hj, hjn⟩ | hall
        · rcases hzp rfl with h0 | hp
          · omega
          · exact hnr (.inr ⟨hp, j, hj, hjn⟩)
        · exact hall _ (Nat.mod_lt _ (by decide)) (openOK_metaOverPages C D m xs hok hxl)
      try wp_auto
      icases bMeta_osMeta p C [] m $$ Hm with ⟨%qm, Hfm, Hmback⟩
      icases (bBytes_os p 0 (DFrac.own 1) xs).1 $$ Hb with ⟨Hxs, Hgh⟩
      wp_apply hGPS dbl f fd p (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (DFrac.own qm)
        (p.dq (DFrac.own 1)) (dbFd p.ino) m xs C rfl rfl hxl (by omega) (by omega) hok.2.1 hok.1.1
        hok.1.2.1 $$ [file pageSize Hf Hfdo Hfm Hxs] as %gsz %gerr ⟨file, pageSize, Hf, Hfdo, Hfm, Hxs, Hg⟩
      · iframe; iframe #
      ihave Hm := Hmback $$ Hfm
      ihave Hb := (bBytes_os p 0 (DFrac.own 1) xs).2 $$ [Hxs Hgh]
      · iframe
      icases Hg with (%Hg | ⟨%Hge, #Hek⟩)
      rotate_left
      · exact absurd hfs Hge.2
      obtain ⟨rfl, rfl⟩ := Hg
      ipersist pageSize
      try wp_auto
      wp_join_done
      iexists C, m, xs
      iframe
      iframe #
      ipureintro
      exact ⟨hok, hmaps, hxl, h8, hlt, hal, hmx, hmlo, hmhi, hok.2.2.2.2.2.2.2⟩
    · -- a file `needsInit` re-initializes (the created one, or a partly initialized one): `init`
      -- (crash mode: in its crash invariant at phase `init`, `DB.init.specC`)
      obtain ⟨hD, hr, hm16⟩ := Hc
      subst hD
      have hz : z = true := by
        rcases hr with h0 | h
        · simp only [List.length_map] at h0; exact hz0 h0
        · exact hzr trivial (.inr h)
      subst hz
      try wp_auto
      ipersist pageSize
      wp_apply hInitC dbl f fd p c m xs (DFrac.own 1) (DFrac.own 1) Hdbnn hpc hns
        hm16 hmaps $$ [writeAt file Hf Hfdo Hfi] as %ierr
        ⟨writeAt, file, Hf, Hfdo, %Hie, %m', %xs', Hm, Hb, %Hx'⟩
      · iframe; iframe #
      subst Hie
      try wp_auto
      wp_join_done
      obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := Hx'
      have hl : xs'.length = 16384 := by rw [← List.length_map Prod.fst, hm3, initImg_length]
      iexists initC, m', xs'
      iframe
      iframe #
      ipureintro
      exact ⟨openOK_init m' xs' hm3 hm2, hm1, hm2, by omega, by omega, by omega, by omega, hm4, hm5,
        initC_treeData⟩
  iintro ⟨%Hv, %C, %m, %xs, %Hj, Hm, Hb, #HrcC, Hnames, Hcst, #pageSize, file, writeAt, Hf, Hfdo,
    err, db⟩
  subst Hv
  obtain ⟨hok, hmaps, hxl, h8, hlt, hal, hmx, hmlo, hmhi, hCD⟩ := Hj
  try wp_auto
  -- `poisonInvalidMeta` (bbolt `c7bf5a9`, T1b), then `fdatasync` (`NoSync` off): either nothing
  -- was written since the last sync (`fdatasync.wp_R`, `L = []`), or the poisoned slot's page alone
  -- (`fdatasync.wp_Pz`); either way idle at a committed state `C2` of the same data and txid
  wp_join (Q := fun v => iprop(⌜v = executeVal⌝ ∗
      ∃ (C2 : CommitSt) (m2 : OsMeta) (xs2 : List ByteG),
        bMeta p C2 [] m2 ∗ bBytes p 0 (DFrac.own 1) xs2 ∗ openNames B C2 ∗ ⧖ C2.txid ∗
        ⌜openOK C2 D m2 xs2 ∧ xs2.length = m2.size ∧ m2.size = m.size ∧ m2.maps = ∅⌝ ∗
        dbl.[DB, go!"file"] ↦ f ∗
        (dbl.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦
          methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
        fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
        err_ptr ↦ GoInterface.nil ∗ db_ptr ↦ dbl)) at next 2
    with [file writeAt Hf Hfdo Hm Hb Hnames err db]
  · try wp_auto
    wp_apply hPzC dbl f fd p c C m xs hpc hns hfs hok.1 hok.2.1 hxl (openOK_size C D m xs hok) hlt
      hmaps hmlo hmhi $$ [file writeAt Hf Hfdo Hm Hb] as %perr ⟨%hpe, file, writeAt, Hf, Hfdo, Hr⟩
    · iframe; iframe #
    subst hpe
    try wp_auto
    icases Hr with (⟨Hm, Hb⟩ | ⟨%pg, %m', %ys, %Hpz, Hm, Hys, Hb0, Hb2⟩)
    · -- both metas valid, nothing written: nothing to sync but what was (`L = []`)
      wp_apply fdatasync.wp_R hFds dbl f fd p C [] m [] (fun _ => []) (DFrac.own 1) (DFrac.own 1)
          hns (fun _ => ⟨List.nodup_nil, (fun s hs => by cases hs), (fun r hr => by cases hr)⟩)
        $$ [file Hf Hfdo Hm] as %serr ⟨file, Hf, Hfdo, -, Hsr⟩
      · iframe; iframe #
        try (iapply BigSepL.bigSepL_nil.2; iempintro)
      icases Hsr with (⟨%Hse, %m2, Hm, %Hm2⟩ | ⟨%Hse, -, -⟩)
      rotate_left
      · exact absurd hfs Hse.2
      subst Hse
      obtain ⟨hsz2, hmp2, -⟩ := Hm2
      try wp_auto
      wp_join_done
      iexists C, m2, xs
      iframe
      iframe #
      ipureintro
      exact ⟨openOK_congr hok hsz2, hxl.trans hsz2.symm, hsz2, hmp2.trans hmaps⟩
    · -- slot `pzSlot C` poisoned: `Open`'s sync after it, to `C.setSlot (pzSlot C) pg`
      obtain ⟨hpgz, hsz', hmp', hys⟩ := Hpz
      imod openNames_cur B C (C.setSlot (pzSlot C) pg) (treeData_setSlot _ _ _) (setSlot_txid _ _ _)
        $$ Hnames with Hnames
      wp_apply fdatasync.wp_Pz hFds dbl f fd p c C pg m' (4096 * pzSlot C) ys (DFrac.own 1) (DFrac.own 1)
        hpc hns rfl hys $$ [file Hf Hfdo Hm Hys] as %serr ⟨file, Hf, Hfdo, %hse, %m2, %ys', Hm, Hys, %Hm2⟩
      · iframe; iframe #
      subst hse
      obtain ⟨hsz2, hmp2, hys'⟩ := Hm2
      try wp_auto
      -- the file's bytes, whole again
      have h12 := openOK_size C D m xs hok
      have hj2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
      have hyl : ys'.length = 4096 := by
        have e := congrArg List.length hys'
        simp only [List.length_map] at e
        rw [e, ← List.length_map (f := Prod.fst), hys, hpgz.1]
      have htl : (xs.take (4096 * pzSlot C)).length = 4096 * pzSlot C := by
        simp only [List.length_take]; omega
      ihave Hb2' : bBytes p (4096 * pzSlot C + ys'.length) (DFrac.own 1)
          (xs.drop (4096 * pzSlot C + 4096)) $$ [Hb2]
      · rw [hyl]; iexact Hb2
      ihave Hb1 := (bBytes_append p (4096 * pzSlot C) (DFrac.own 1) ys' _).2 $$ [Hys Hb2']
      · iframe
      ihave Hb1' : bBytes p (0 + (xs.take (4096 * pzSlot C)).length) (DFrac.own 1)
          (ys' ++ xs.drop (4096 * pzSlot C + 4096)) $$ [Hb1]
      · rw [htl, Nat.zero_add (4096 * pzSlot C)]; iexact Hb1
      ihave Hb := (bBytes_append p 0 (DFrac.own 1) _ _).2 $$ [Hb0 Hb1']
      · iframe
      have hx : (xs.take (4096 * pzSlot C) ++ (ys' ++ xs.drop (4096 * pzSlot C + 4096))).map
          Prod.fst = replaceBytes (xs.map Prod.fst) (4096 * pzSlot C) pg := by
        simp only [List.map_append, replaceBytes, List.map_take, List.map_drop, hys', hys,
          hpgz.1, List.append_assoc]
      wp_join_done
      iexists C.setSlot (pzSlot C) pg, m2,
        xs.take (4096 * pzSlot C) ++ (ys' ++ xs.drop (4096 * pzSlot C + 4096))
      iframe
      isplitr
      · rw [setSlot_txid]; iexact HrcC
      ipureintro
      refine ⟨openOK_setSlot hok hxl hpgz hx (hsz2.trans hsz'), ?_, hsz2.trans hsz',
        hmp2.trans (hmp'.trans hmaps)⟩
      simp only [List.length_append, List.length_drop, htl, hyl]
      omega
  iintro ⟨%Hv, %C2, %m2, %xs2, Hm, Hb, Hnames, #HrcC, %Hj, file, writeAt, Hf, Hfdo, err, db⟩
  subst Hv
  obtain ⟨hok2, hxl2, hsz2, hmaps2⟩ := Hj
  try wp_auto
  rw [recv_eq_func_mk BAnon BAnon]
  try wp_auto
  -- the mapping (crash mode: `bMeta`, bbolt's share of the bytes)
  icases (optsAt_int_rd opts dq o go!"InitialMmapSize" (by decide)) $$ Hopts with
    ⟨%dqx, %minsz, Hx, Hback⟩
  icases persistent_entails_left (hWms dqx minsz) $$ [HW Hx] with ⟨⟨HW, Hx⟩, %hms⟩
  · iframe
  try wp_auto
  ihave Hopts := Hback $$ Hx
  simp only [hml0]
  ipersist Mlock
  ipersist MmapFlags
  have hmf' : o.mmapFlags = W64 0 ∨ o.mmapFlags = W64 0x8000 := by
    unfold mapPopulate at hmf0
    rcases hmf0 with h | h
    · left; apply BitVec.eq_of_toNat_eq; simpa using h
    · right; apply BitVec.eq_of_toNat_eq; simpa using h
  wp_apply hMmapB dbl f fd p (.ok li) o.mmapFlags _ (DFrac.own 1) C2 m2 xs2 minsz Hdbnn hmaps2 hxl2
    (by omega) hns hmf' (fun _ => openOK_meta C2 D m2 xs2 hok2) $$
    [MaxSize rwtx file Hf Hfdo Hm Hb Hmf datasz] as %merr ⟨Hfix, file, Hf, Hfdo, Hb, Hmr⟩
  · unfold mmapOwnFix; iframe; iframe #
  unfold mmapOwnFix
  icases Hfix with ⟨-, -, -, MaxSize, -, -, rwtx⟩
  icases Hmr with (⟨%Hme, %base, %L, %HL, Hmf, datasz, Hm, Hbp, %vf, Hcells⟩ |
    ⟨%Hme, -, -⟩)
  rotate_left
  · exfalso
    rcases Hme.2 with h | h | h
    · exact h hfs
    · omega
    · rcases hms with h2 | h2
      · exact h2.elim
      have h3 := mmapSizeOf_none_gt _ h
      have e2 : sint.nat minsz = (sint.Z minsz).toNat := rfl
      omega
  subst Hme
  try wp_auto
  -- the database's fixed fields
  ipersist stats
  ipersist readOnly
  ipersist StrictMode
  ipersist NoFreelistSync
  ipersist PreLoadFreelist
  ipersist FreelistType
  ipersist MaxBatchSize
  ipersist MaxBatchDelay
  ipersist AllocSize
  ipersist MaxSize
  ipersist openFile
  ipersist batch
  imod sync.init_Mutex iprop(True) ⊤ _ $$ batchMu [] with #HbatchMu
  · inext; itrivial
  -- the page pool (as `Open.wp_proofG`'s, the client's token share `½`: the record holds the other)
  imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γs, Hs⟩
  icases (ghostVar_split_half γs 1 (0 : Nat)).1 $$ Hs with ⟨Hs, Hs'⟩
  icases (typedPointsto_half_split db_ptr dbl 1).1 $$ db with ⟨db, Hdp⟩
  imod dp_init ⊤ N γs B.bq (1 : Qp).half db_ptr dbl $$ [Hs' Hdp] with #Hdpi
  · iframe
  imod init_Pool_all _ _ (poolR B.bq N) pageBuf ⊤ $$ [pagePool] with #Hp
  · iframe pagePool
    isplitl
    · iintro !> %P
      unfold sync.newSpec
      iright
      wp_start as HR
      wp_auto
      unfold poolR
      icases HR with ⟨HP, #Href⟩
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      imod dp_borrow N γs B.bq (1 : Qp).half db_ptr dbl P $$ [HP] Hnc with ⟨Hnc, Hb⟩
      · iframe; iframe #
      imodintro
      iframe Hnc
      icases Hb with (⟨#Hdp, HP⟩ | ⟨%q, Hdp, Hloan⟩)
      · wp_auto
        wp_apply wp_slice_make2 (V := w8) $$ [] as %sl ⟨Hsl, -⟩
        · ipureintro; decide
        try wp_auto
        iapply HΦ
        iframe HP; iframe #
        unfold pageBuf
        iexists sl
        rw [show (zero_val w8 : w8) = W8 0 from rfl] at *
        iframe Hsl
        ipureintro; rfl
      · wp_apply (wp_load_loan N γs B.bq (1 : Qp).half db_ptr dbl P q) $$ [Hdp Hloan] as HP
        · iframe
        wp_apply wp_slice_make2 (V := w8) $$ [] as %sl ⟨Hsl, -⟩
        · ipureintro; decide
        try wp_auto
        iapply HΦ
        iframe HP; iframe #
        unfold pageBuf
        iexists sl
        rw [show (zero_val w8 : w8) = W8 0 from rfl] at *
        iframe Hsl
        ipureintro; rfl
    · ipureintro; rfl
  ihave #Hpool : (∃ pf : GoFunc,
      (∀ P : IProp GF, sync.isPool dbl.[DB, go!"pagePool"] pf (poolR B.bq N P) pageBuf) ∗
      ⌜pf ≠ func.nil⌝) $$ []
  · iexists _
    iframe Hp
    ipureintro; intro h; injection h with _ _ h3; cases h3
  ihave #HNFS : dbl.[DB, go!"NoFreelistSync"] ↦□ true $$ []
  · rw [← hnfs]; iexact NoFreelistSync
  ihave #Hfix : dbFixed (GF := GF) B.bq N dbl sp $$ []
  · unfold dbFixed dbLogger
    iframe #
    isplitr
    · ipureintro; exact hmf'
    ipureintro; exact Hlgty
  iclear HNFS
  -- the file's mode: crash mode, chosen at the commit point
  ihave #Hmode : bMode (GF := GF) B.bq B.cn N dbl p $$ []
  · iapply bMode_of_some B N dbl hpc hcgc hcN hfs; iframe #
  -- the freelist, the core and the writer phase (`DB.loadFreelist.spec_open`)
  icases dbPathLkW_split _ _ _ $$ path with ⟨path, pathC⟩
  wp_apply hLoad B N dbl sp f fd p C2 base L { m2 with maps := GMap.singleton base L } xs2
    (openOK_lfOK N dbl C2 D m2 xs2 base L hok2 hxl2
      ⟨by omega, by rw [hsz2]; exact hal⟩ HL.2.1 HL.2.2.2.2 HN Hdbnn) hfd0 $$
    [metalock mmaplock statlock opened freelist writeAt rwtx file path datasz Hmf Hm Hf Hfdo Hps
      Hb Hbp Hcells freelistLoad Hnames HrcC Hmode] as Hlf
  · unfold lfPre
    rw [← hxl2]
    iframe; iframe #
    done
  iunfold lfPost at Hlf
  icases Hlf with ⟨%fl, %fli, #Hcore, #Hpl, Hw, Hst, Hflo, Hsp, Hcls, Hopn, Hclo, Hwro, Hrwh, %Hwok⟩
  have hWC : (lfW C2 base L { m2 with maps := GMap.singleton base L } xs2 f fd fl fli).C = C2 := rfl
  have hWfl : (lfW C2 base L { m2 with maps := GMap.singleton base L } xs2 f fd fl fli).fl = fl := rfl
  have hWfli : (lfW C2 base L { m2 with maps := GMap.singleton base L } xs2 f fd fl fli).fli = fli :=
    rfl
  have hWms : (lfW C2 base L { m2 with maps := GMap.singleton base L } xs2 f fd fl fli).ms = some (base, L) :=
    rfl
  generalize lfW C2 base L { m2 with maps := GMap.singleton base L } xs2 f fd fl fli = W
    at Hwok hWC hWfl hWfli hWms ⊢
  try wp_auto
  cases nfs
  · exact absurd hnfs (by decide)
  -- `NoFreelistSync` (the options'): done, no `hasSyncedFreelist()` call
  have hOW := open_writer (GF := GF) ⊤ B N dbl p sp _ Hwok (by rw [hWms]; simp)
  rw [hWC, hWfl, hWfli] at hOW
  imod hOW $$ [Hcore Hpl rwlock Hw Hst Hflo Hsp Hcls Hopn Hwro Hrwh] with ⟨#Hbolt, Hbwr⟩
  · iframe; iframe #
  ihave Hbwr := boltWrDef_unmap B 1 false true $$ Hbwr
  -- success: `db` written under the page pool's protocol, the client's half of the committed data
  ihave Hst' : boltState (GF := GF) ⟨mkGs B, N, B.lvl, p.path⟩ (1 : Qp).half D $$ [Hcst]
  · unfold boltState; rw [bnsOf_mkGs, ← hCD]; iexact Hcst
  ihave ⟨Hstq, Hlk⟩ := open_lock B N γs (1 : Qp).half _ db_ptr dbl p.path $$ [Hdpi Hs Hst']
  · iframe; iframe #
  open_step
  try wp_auto
  wp_bind (App (Val #dv) (Val #()))
  iapply Hdef $$ [err]
  · iexact err
  · iexact Herrok
  iintro err
  imod open_unlock B N γs (1 : Qp).half _ db_ptr dbl p.path $$ [Hdpi Hs db Hstq] with ⟨#db, Hst'⟩
  · iframe; iframe #
  try wp_auto
  iapply HΦ
  iframe Hopts HW
  iexists x
  iframe Ht
  ileft
  isplitr
  · ipureintro; rfl
  ihave Hclo := open_closer B N dbl _ _ _ $$ [Hcore Hclo pathC]
  · iframe; iframe #
  iexists ⟨mkGs B, N, B.lvl, p.path⟩, p.ino
  isplitr
  · ipureintro; exact ⟨rfl, hBl, hgood, rfl⟩
  iframe Hst' HQ Hclo
  unfold isBolt boltIno boltWr
  rw [bnsOf_mkGs]
  iframe Hbwr
  isplitr
  · iexact Hbolt
  isplitr
  · iexists _
    iapply isBoltCoreP_t0At $$ Hcore
  -- (#88 B7′) crash mode's options sync: `NoSync`, `NoGrowSync` stored off
  iapply open_boltSyncs $$ [Hcore NoSync NoGrowSync]
  iframe #

/-! ## The shared mode's open, and `Open.spec` (session S3f: the one spec of `Open`) -/

section canon
variable [go.BasicIntoValInj] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The mappable file the open left at the name, opened** (the existing file holding `D`, or the
created one, empty). -/
private theorem nameHolds_opened (j : Ino) (h : NamesH) (b : GoString) (D : Data)
    (o : Option (Nat × Nat × Ino)) (i : Ino) (hcr : crIno b h o i) :
    nameHolds (GF := GF) h b D ∗ crOut j (.only [b]) b h (DFrac.own 1) o ∗ crMeta o ⊢
      crOut j (.only [b]) b h (DFrac.own 1) o ∗ openedF i D (· ≤ 0xFFFFFFFFFFFF) := by
  unfold nameHolds
  cases o with
  | none =>
    dsimp only [crIno] at hcr
    dsimp only [crMeta]
    iintro ⟨(⟨%i0, %hi0, Hf⟩ | %hn), Ho, -⟩
    · rw [hcr] at hi0; cases hi0
      iframe Ho
      unfold fileHoldsM
      iapply fileHoldsM_opened $$ Hf
    · rw [hcr] at hn; exact absurd hn.1 (by simp)
  | some xsi =>
    obtain ⟨x, s, i1⟩ := xsi
    dsimp only [crIno] at hcr
    subst hcr
    dsimp only [crMeta, crOut]
    iintro ⟨(⟨%i0, %hi0, -⟩ | %hn), ⟨%hh, Hl, Hn⟩, Hm⟩
    · rw [hh.1] at hi0; cases hi0
    · obtain ⟨-, rfl⟩ := hn
      iframe Hl Hn
      isplitr
      · ipureintro; exact hh
      iapply new_opened _ (· ≤ 0xFFFFFFFFFFFF) (Nat.zero_le _) $$ Hm

/-- `O_RDWR|O_CREATE` with `O_CLOEXEC` is a valid create, without `O_TRUNC`. -/
private theorem boltOpenFlag_create :
    OpenFlagsOk (W64 0x42 ||| W64 0x80000).toNat ∧ (W64 0x42 ||| W64 0x80000).toNat / O_CREAT % 2 = 1 ∧
      (W64 0x42 ||| W64 0x80000).toNat / O_TRUNC % 2 = 0 := by
  unfold OpenFlagsOk O_CREAT O_TRUNC O_CLOEXEC
  decide

private theorem boltOpenFd (i : Ino) :
    openFd i (W64 0x42 ||| W64 0x80000) = ⟨i, true, true, none, none⟩ := by
  have h1 : (W64 0x42 ||| W64 0x80000).toNat % 4 = 2 := by decide
  simp only [openFd, h1, O_WRONLY, O_RDONLY]; rfl

/-- `os.OpenFile.specCreateS` from `specCreateSnc` (B4-R (C1′)): an `osAU` is an `osAUnc` (`osAU_osAUnc`), so
`Open.wp_proof` takes the one callee for both holders. -/
private theorem openFile_specCreateS_of_Snc
    (hCS : os.OpenFile.specCreateSnc (GF := GF) (hG := hG)) :
    os.OpenFile.specCreateS (GF := GF) (hG := hG) := by
  intro d b flag perm R j Nb dq h qo r qc Q hfl hcr htr hpm hb hN hnd hq
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hperm, Hn, Hau⟩ HΦ
  iapply hCS d b flag perm R j Nb dq h qo r qc Q hfl hcr htr hpm hb hN hnd hq $$ [Hp Hperm Hn Hau] HΦ
  iframe Hpkg Hos Hsi Hp Hperm Hn
  iapply osAU_osAUnc $$ Hau

/-- **The shared mode's open of the database file** as `openFileDb.spec` at
`Ek := ¬ FsNoErr ∨ ¬ PathFits (child d b)`: `os.OpenFile.specCreateS` (an error carries it); the claim's halves, the trivial update, the outcome's claim back
whole; the file the open left at the name, mappable. -/
private theorem openFileDb_shared
    (hCS : os.OpenFile.specCreateS (GF := GF) (hG := hG))
    (hCD : os.OpenFile.specCreateDirS (GF := GF) (hG := hG))
    (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (perm : w32)
    (D : Data) (hb : NameOk b) (hpm : perm &&& W32 0o600 = W32 0o600) :
    openFileDb.spec (GF := GF) (hG := hG)
      ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b)) (· ≤ 0xFFFFFFFFFFFF)
      iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗
        (nameHolds h b D ∨ ⌜∃ J, h.cur !! b = some (.dir J)⌝ ∨ ⌜¬ PathFits (child d b)⌝))
      (fun oc : Option (Nat × Nat × Ino) =>
        iprop(osPathS (GF := GF) R d dq j ∗ osCallPerm (callKey R d) qc ∗ crOut j (.only [b]) b h (DFrac.own 1) oc))
      (fun oc i => crIno b h oc i ∧ PathFits (child d b)) (child d b) perm D (functions os.OpenFile []) := by
  iintro %Φ ⟨#Hos, #Hospkg, #Hsi, Hp, Hperm, Hn, Hnh⟩ HΦ
  obtain ⟨hfl, hcr, htr⟩ := boltOpenFlag_create
  by_cases hfit : PathFits (child d b)
  rotate_left
  · -- a path that does not fit: `os.OpenFile` fails with no effect (#88 option (e), change 1)
    iclear Hnh
    wp_apply hCD d b (W64 0x42) perm R j j dq (DFrac.own 1) h qc hfl hcr hpm hb (.inr ⟨hfit, htr⟩)
        $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn]
      as %f %err ⟨%herr, #Hok, Hp, Hperm, Hn⟩
    iapply HΦ
    iexists none
    dsimp only
    iframe Hp Hperm Hok
    isplitl [Hn]
    · unfold crOut; iexact Hn
    iright; ipureintro; exact ⟨herr.1, herr.2, fun _ => Or.inr hfit⟩
  icases Hnh with (Hnh | %hdir | %hnf)
  rotate_left 2
  · exact absurd hfit hnf
  rotate_left
  · -- a directory at the name: `os.OpenFile` fails with no effect (R7)
    obtain ⟨J, hJ⟩ := hdir
    wp_apply hCD d b (W64 0x42) perm R j J dq (DFrac.own 1) h qc hfl hcr hpm hb (.inl hJ)
        $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn]
      as %f %err ⟨%herr, #Hok, Hp, Hperm, Hn⟩
    iapply HΦ
    iexists none
    dsimp only
    iframe Hp Hperm Hok
    isplitl [Hn]
    · unfold crOut; iexact Hn
    iright; ipureintro; exact ⟨herr.1, herr.2, fun hnd => absurd hJ (hnd J)⟩
  icases nameHolds_notDir h b D $$ Hnh with ⟨Hnh, %hnd⟩
  icases (osNames_join j _ _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hn, Hr⟩
  ihave Hau := os.osAU_triv (A := Option (Nat × Nat × Ino))
    (osNames (GF := GF) j (.only [b]) (DFrac.own (1 : Qp).half) h)
    (fun o => iprop(crOut j (.only [b]) b h (DFrac.own (1 : Qp).half) o ∗ crMeta o)) $$ Hr
  wp_apply hCS d b (W64 0x42) perm R j (.only [b]) dq h (some (1 : Qp).half) (1 : Qp).half qc
    (fun o => iprop(crOut j (.only [b]) b h (DFrac.own (1 : Qp).half) o ∗ crMeta o)) hfl hcr htr hpm hb (by simp [NameSet.Mem]) hnd (Qp.half_add_half 1)
    $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn $Hau]
    as %f %err ⟨Hp, Hperm, %oc, ⟨Ho1, Hm⟩, Ho2, Hr⟩
  ihave Ho := os.crOut_join j b h oc $$ [$Ho1 $Ho2]
  iapply HΦ
  iexists oc
  dsimp only
  icases Hr with (⟨%fd, %i, %hres, Hf, -, Hfd⟩ | ⟨%herr, #Hok⟩)
  · obtain ⟨rfl, hfd, hi⟩ := hres
    icases nameHolds_opened j h b D oc i hi $$ [$Hnh $Ho $Hm] with ⟨Ho, Hop⟩
    iframe Hp Hperm Ho
    isplitl [Hf Hfd Hop]
    · ileft
      iexists fd, i
      iframe Hf Hop
      isplitr
      · ipureintro; exact ⟨rfl, hfd, hi, hfit⟩
      rw [boltOpenFd] at *
      iexact Hfd
    · iapply fmtErrorOkOrNil_nil
  · ihave #Hok' := errReadableOrNil_fmt _ $$ Hok
    iframe Hp Hperm Ho Hok'
    iright; ipureintro; exact ⟨herr.1, herr.2.1, fun _ => herr.2.2⟩

/-- (#92 2a-bis) **The caller's own file** as `openFileDb.spec` (the holder `file`): the options' `OpenFile` `f`
returns it (`ofRet`), the descriptor and the file's contents the caller's (`fileHoldsM`: mappable); never an
error. -/
private theorem openFileDb_file (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH)
    (perm : w32) (D : Data) (tf : Loc) (fd : w64) (i : Ino) (f : GoFunc) (hfd : 0 ≤ fd.toInt) :
    openFileDb.spec (GF := GF) (hG := hG) (X := Unit)
      ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b)) (· ≤ 0xFFFFFFFFFFFF)
      iprop(osPathS (GF := GF) R d dq j ∗ osCallPerm (callKey R d) qc ∗
        os.ownFile tf fd (child d b) (DFrac.own 1) ∗ osFd fd (DFrac.own 1) ⟨i, true, true, none, none⟩ ∗
        fileHoldsM i D ∗ ofRet f tf)
      (fun _ => iprop(osPathS (GF := GF) R d dq j ∗ osCallPerm (callKey R d) qc))
      (fun _ i' => i' = i) (child d b) perm D f := by
  iintro %Φ ⟨#Hos, Hp, Hperm, Hf, Hfd, Hfh, #Hof⟩ HΦ
  unfold ofRet
  wp_apply Hof $$ %(child d b) %(W64 0x42) %perm
  iapply HΦ
  iexists ()
  dsimp only
  iframe Hp Hperm
  isplitl [Hf Hfd Hfh]
  · ileft
    iexists fd, i
    iframe Hf Hfd
    isplitr
    · ipureintro; exact ⟨rfl, hfd, rfl⟩
    unfold fileHoldsM
    iapply fileHoldsM_opened $$ Hfh
  · iapply fmtErrorOkOrNil_nil

/-- Half of a discardable fraction (`dfHalf dq • dfHalf dq = dq`). -/
private def dfHalf : DFrac → DFrac
  | .own q => .own q.half
  | .discard => .discard
  | .ownDiscard q => .ownDiscard q.half

private theorem dfHalf_op (dq : DFrac) : dfHalf dq • dfHalf dq = dq := by
  cases dq with
  | own q => show DFrac.own (q.half + q.half) = _; rw [Qp.half_add_half]
  | discard => rfl
  | ownDiscard q => show DFrac.ownDiscard (q.half + q.half) = _; rw [Qp.half_add_half]

private theorem pt_join_half (l : Loc) (v : go_etcd_io.bbolt.Options) (dq : DFrac) :
    (l ↦{dfHalf dq} v : IProp GF) ∗ l ↦{dfHalf dq} v ⊢ l ↦{dq} v := by
  have h := (typedPointsto_dfractional (GF := GF) l v).dfractional (dfHalf dq) (dfHalf dq)
  rw [dfHalf_op] at h
  exact h.2

private theorem pt_split_half (l : Loc) (v : go_etcd_io.bbolt.Options) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊢ l ↦{dfHalf dq} v ∗ l ↦{dfHalf dq} v := by
  have h := (typedPointsto_dfractional (GF := GF) l v).dfractional (dfHalf dq) (dfHalf dq)
  rw [dfHalf_op] at h
  exact h.1

private theorem optsAt_intro' (l : Loc) (dq : DFrac) (o : OptsM) (v : go_etcd_io.bbolt.Options)
    (h : optsVal v o) : (l ↦{dq} v : IProp GF) ⊢ optsAt l dq o := by
  unfold optsAt; iintro H; iexists v; iframe H; ipureintro; exact h

private theorem optsAt_elim' (l : Loc) (dq : DFrac) (o : OptsM) :
    optsAt (GF := GF) l dq o ⊢ ∃ v : go_etcd_io.bbolt.Options, l ↦{dq} v := by
  unfold optsAt; iintro ⟨%v, H, -⟩; iexists v; iexact H

private theorem optsAtNoErr_intro' (l : Loc) (dq : DFrac) (o : OptsM) (v : go_etcd_io.bbolt.Options)
    (h : optsVal v o ∧ optsNoErr v) : (l ↦{dq} v : IProp GF) ⊢ optsAtNoErr l dq o := by
  unfold optsAtNoErr; iintro H; iexists v; iframe H; ipureintro; exact h

private theorem optsAtNoErr_elim' (l : Loc) (dq : DFrac) (o : OptsM) :
    optsAtNoErr (GF := GF) l dq o ⊢
      ∃ v : go_etcd_io.bbolt.Options, l ↦{dq} v ∗ ⌜optsVal v o ∧ optsNoErr v⌝ := by
  unfold optsAtNoErr; exact .rfl

private theorem optsAtNoErrS_intro' (l : Loc) (dq : DFrac) (o : OptsM) (v : go_etcd_io.bbolt.Options)
    (sy : Bool) (h : optsVal v o ∧ optsNoErr v ∧ (sy = true → v.NoSync' = false ∧ v.NoGrowSync' = false)) :
    (l ↦{dq} v : IProp GF) ⊢ optsAtNoErrS l dq o sy := by
  unfold optsAtNoErrS; iintro H; iexists v; iframe H; ipureintro; exact h

private theorem optsAtNoErrS_elim' (l : Loc) (dq : DFrac) (o : OptsM) (sy : Bool) :
    optsAtNoErrS (GF := GF) l dq o sy ⊢
      ∃ v : go_etcd_io.bbolt.Options, l ↦{dq} v ∗
        ⌜optsVal v o ∧ optsNoErr v ∧ (sy = true → v.NoSync' = false ∧ v.NoGrowSync' = false)⌝ := by
  unfold optsAtNoErrS; exact .rfl

/-- (KC-15) The witness half of the options gives `NoSync` off when `sy`. -/
private theorem optsW_nsS (opts : Loc) (dq : DFrac) (v : go_etcd_io.bbolt.Options) (sy : Bool)
    (hv : sy = true → v.NoSync' = false) (dqx : DFrac) (x : Bool) :
    (opts ↦{dq} v : IProp GF) ∗ opts.[Options, go!"NoSync"] ↦{dqx} x ⊢ ⌜sy = true → x = false⌝ := by
  iintro ⟨Hv, Hx⟩
  icases (optsPt_eq opts v dq).1 $$ Hv with ⟨⟨-, -, -, -, -, -, -, -, -, -, H11, -⟩, -⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H11 Hx
  ipureintro; intro hs; rw [← h]; exact hv hs

/-- (KC-15) The witness half of the options gives `NoGrowSync` off when `sy`. -/
private theorem optsW_ngsS (opts : Loc) (dq : DFrac) (v : go_etcd_io.bbolt.Options) (sy : Bool)
    (hv : sy = true → v.NoGrowSync' = false) (dqx : DFrac) (x : Bool) :
    (opts ↦{dq} v : IProp GF) ∗ opts.[Options, go!"NoGrowSync"] ↦{dqx} x ⊢ ⌜sy = true → x = false⌝ := by
  iintro ⟨Hv, Hx⟩
  icases (optsPt_eq opts v dq).1 $$ Hv with ⟨⟨-, H2, -⟩, -⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H2 Hx
  ipureintro; intro hs; rw [← h]; exact hv hs

/-- The witness half of the options agrees with a field `Open` reads: `Timeout`. -/
private theorem optsW_timeout (Ek : Prop) (opts : Loc) (dq : DFrac) (v : go_etcd_io.bbolt.Options)
    (hv : optsNoErr v) (dqx : DFrac) (x : time.Duration) :
    (opts ↦{dq} v : IProp GF) ∗ opts.[Options, go!"Timeout"] ↦{dqx} x ⊢ ⌜Ek ∨ x = W64 0⌝ := by
  iintro ⟨Hv, Hx⟩
  icases (optsPt_eq opts v dq).1 $$ Hv with ⟨⟨H1, -⟩, -⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 Hx
  ipureintro; right; rw [← h]; exact hv.1

private theorem optsW_nfs (Ek : Prop) (opts : Loc) (dq : DFrac) (v : go_etcd_io.bbolt.Options)
    (hv : optsNoErr v) (dqx : DFrac) (x : Bool) :
    (opts ↦{dq} v : IProp GF) ∗ opts.[Options, go!"NoFreelistSync"] ↦{dqx} x ⊢
      ⌜x = true⌝ := by
  iintro ⟨Hv, Hx⟩
  icases (optsPt_eq opts v dq).1 $$ Hv with ⟨⟨-, -, H3, -⟩, -⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H3 Hx
  ipureintro; rw [← h]; exact hv.2.1

private theorem optsW_mmap (Ek : Prop) (opts : Loc) (dq : DFrac) (v : go_etcd_io.bbolt.Options)
    (hv : optsNoErr v) (dqx : DFrac) (x : w64) :
    (opts ↦{dq} v : IProp GF) ∗ opts.[Options, go!"InitialMmapSize"] ↦{dqx} x ⊢
      ⌜Ek ∨ sint.Z x ≤ 0xFFFFFFFFFFFF⌝ := by
  iintro ⟨Hv, Hx⟩
  icases (optsPt_eq opts v dq).1 $$ Hv with ⟨⟨-, -, -, -, -, -, -, H8, -⟩, -⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H8 Hx
  ipureintro; right; rw [← h]; exact hv.2.2

end canon

/-! ## The crash-mode opens of the file, and `Open.spec` (W6, B7; #88 B7′: one spec by cases on the holder) -/

section canonC
variable [go.BasicIntoValInj] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- `Open.spec`'s update's mask is inside `⊤ \ ↑N` (`open_commit`'s). -/
private theorem boltAuMaskC_sub_N (N : Namespace) : boltAuMaskC N ⊆ (⊤ : CoPset) \ ↑N :=
  fun x hx => (CoPset.in_diff.1 (CoPset.in_diff.1 hx).1).1

/-- **The shared mode's open of the existing database file `i`** as `openFileDbC.spec`, the file
system not failing, at `Ek := ¬ PathFits (child d b)`: `os.OpenFile.specCreateSnc` at the caller's split
`qo`/`r` of the claim (`osCrOwn` outside, B4-R N1's `qo := none` or B7's share `some q`); `os.OpenFile`'s
update is `Open.spec`'s update `A` peeked at (the share `r` taken and given back with `A` aborted, the
outcome `none`: the name holds the file `i`, so the open creates nothing) and opens `i`. `A` is adapted to
`openedC`'s form (its commit at the outcome `none` and the inode `i`). -/
private theorem openFileDbC_shared
    (hCS : os.OpenFile.specCreateSnc (GF := GF) (hG := hG))
    (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (perm : w32)
    (N : Namespace) (lv : Nat) (D : Data) (Q : BoltName → Ino → IProp GF) (qo : Option Qp) (r : Qp)
    (i : Ino) (Nb : NameSet) (hb : NameOk b) (hN : Nb.Mem b) (hpm : perm &&& W32 0o600 = W32 0o600) (hi : h.cur !! b = some (.file i)) (hsp : osCrSplit h b qo r)
    (hfs : FsNoErr) :
    openFileDbC.spec (GF := GF) (hG := hG) (X := Option (Nat × Nat × Ino)) (¬ PathFits (child d b))
      iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osSharedInv R ∗ osPathS R d dq j ∗
        osCallPerm (callKey R d) qc ∗ osCrOwn j Nb b h qo ∗
        osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ openFileC (GF := GF) h b D)
          (fun x : BoltName × Option (Nat × Nat × Ino) × Ino => iprop(⌜x.1.ns = N ∧ crIno b h x.2.1 x.2.2⌝ ∗
            boltCrashRec x.1 x.2.2 D D ∗ crOut j Nb b h (DFrac.own r) x.2.1))
          (fun x => Q x.1 x.2.2) (boltAuMaskC N))
      (fun oc => iprop(osPathS (GF := GF) R d dq j ∗ osCallPerm (callKey R d) qc ∗ osCrOutO j Nb b h qo oc))
      (fun oc i' => crIno b h oc i') (openedC N lv (child d b) D Q) (child d b)
      perm := by
  iintro %Φ ⟨#Hos, #Hrc, #Hospkg, #Hsi, Hp, Hperm, Hown, Hau⟩ HΦ
  obtain ⟨hfl, hcr, htr⟩ := boltOpenFlag_create
  have hnd : ∀ J, h.cur !! b ≠ some (.dir J) := by
    intro J hJ; rw [hi] at hJ; cases hJ
  -- `A` in `openedC`'s form: committed at the outcome `none` (the claim back as it was) and the inode `i`
  -- (B4-R (C1′): by coinduction, each opening passing its token to `A`'s)
  ihave Hau : osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ openFileC (GF := GF) h b D)
      (fun γ : BoltName => iprop(⌜γ.ns = N⌝ ∗ boltCrashRec γ i D D ∗ osNames j Nb (DFrac.own r) h))
      (fun γ => Q γ i) (boltAuMaskC N) $$ [Hau]
  · iapply osAUnc_coiter _ _ _ _ (boltAuMaskC N) $$ [] Hau
    iintro !> Hau
    unfold osAUncPre
    iintro Hnc
    ihave Hacc := osAUnc_unfold _ _ _ (boltAuMaskC N) $$ Hau
    unfold osAUncPre
    imod Hacc $$ Hnc with ⟨⟨Hn, Hf⟩, Hnc, Hcl⟩
    imodintro
    iframe Hn Hf Hnc
    isplit
    · iintro ⟨Hn, Hf⟩
      icases Hcl with ⟨Habort, -⟩
      iapply Habort
      iframe Hn Hf
    · iintro %γ ⟨%hns, Hrec, Hn⟩
      icases Hcl with ⟨-, Hco⟩
      iapply Hco $$ %((γ, (none : Option (Nat × Nat × Ino)), i) : BoltName × Option (Nat × Nat × Ino) × Ino)
        [Hrec Hn]
      dsimp only [crOut]
      iframe Hrec Hn
      ipureintro; exact ⟨hns, hi⟩
  -- `os.OpenFile`'s update: the share `r` lent by `A` for the one step (its token passed through), `A` back
  -- (aborted) at the outcome
  ihave Hoau' : osAUnc (osNames (GF := GF) j Nb (DFrac.own r) h)
      (fun oc => iprop(crOut j Nb b h (DFrac.own r) oc ∗ crMeta oc))
      (fun _ => osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ openFileC (GF := GF) h b D)
      (fun γ : BoltName => iprop(⌜γ.ns = N⌝ ∗ boltCrashRec γ i D D ∗ osNames j Nb (DFrac.own r) h))
      (fun γ => Q γ i) (boltAuMaskC N)) (boltAuMaskC N) $$ [Hau]
  · iapply osAUnc_coiter _ _ _ _ (boltAuMaskC N) $$ [] Hau
    iintro !> Hau
    unfold osAUncPre
    iintro Hnc
    ihave Hacc := osAUnc_unfold _ _ _ (boltAuMaskC N) $$ Hau
    unfold osAUncPre
    imod Hacc $$ Hnc with ⟨⟨Hn, Hf⟩, Hnc, Hcl⟩
    imodintro
    iframe Hn Hnc
    isplit
    · iintro Hn
      icases Hcl with ⟨Habort, -⟩
      ihave Hab := Habort $$ [Hn Hf]
      · iframe
      imod Hab with Hau
      imodintro
      iexact Hau
    · iintro %oc Hout
      icases Hcl with ⟨Habort, -⟩
      cases oc with
      | some xsi =>
        obtain ⟨x, s, i1⟩ := xsi
        dsimp only [crOut, crMeta]
        icases Hout with ⟨⟨%hh, -⟩, -⟩
        rw [hi] at hh
        exact absurd hh.1 (by simp)
      | none =>
        dsimp only [crOut, crMeta]
        icases Hout with ⟨Hout, -⟩
        ihave Hab := Habort $$ [Hout Hf]
        · iframe
        imod Hab with Hau
        imodintro
        iexact Hau
  ihave Hoau := osAUnc_mask_weaken _ _ _ (boltAuMaskC_sub_au N) $$ Hoau'
  wp_apply hCS d b (W64 0x42) perm R j Nb dq h qo r qc _ hfl hcr htr hpm hb hN hnd hsp
    $$ [Hp Hperm Hown Hoau]
    as %f %err ⟨Hp, Hperm, %oc, HQ, Ho, Hr⟩
  · iframe; iframe #
  -- the outcome is `none`: the name holds the file `i`
  have hoc : ∀ xsi : Nat × Nat × Ino, oc = some xsi →
      (osCrOutO (GF := GF) j Nb b h qo oc ⊢ False) := by
    intro xsi hx
    subst hx
    obtain ⟨x, s, i1⟩ := xsi
    cases qo with
    | none => dsimp only [osCrOutO]; exact .rfl
    | some q =>
      dsimp only [osCrOutO, crOut]
      iintro ⟨%hh, -⟩
      rw [hi] at hh
      exact absurd hh.1 (by simp)
  cases oc with
  | some xsi =>
    iexfalso; iapply hoc xsi rfl $$ Ho
  | none =>
  iapply HΦ
  iexists none
  dsimp only
  iframe Hp Hperm Ho
  icases Hr with (⟨%fd, %i', %hres, Hf, -, Hfd⟩ | ⟨%herr, #Hok⟩)
  · obtain ⟨rfl, hfd, hi'⟩ := hres
    have hci' := hi'
    dsimp only [crIno] at hi'
    have hii : i' = i := by
      rw [hi] at hi'
      injection hi' with h1
      injection h1 with h2
      exact h2.symm
    subst hii
    isplitl [Hf Hfd HQ]
    · ileft
      iexists fd, i'
      iframe Hf
      isplitr
      · ipureintro; exact ⟨rfl, hfd, hci'⟩
      rw [boltOpenFd] at *
      iframe Hfd
      unfold openedC
      ileft
      iexists openFileC (GF := GF) h b D, osNames j Nb (DFrac.own r) h, boltAuMaskC N
      isplitr
      · ipureintro; exact boltAuMaskC_sub_N N
      isplitr
      · ipureintro
        have he : openFileC (GF := GF) h b D = fileHoldsMDurCI i' D := by unfold openFileC; rw [hi]
        rw [he]
      iexact HQ
    · iapply fmtErrorOkOrNil_nil
  · ihave #Hok' := errReadableOrNil_fmt _ $$ Hok
    iframe Hok'
    iright; ipureintro
    exact ⟨herr.1, herr.2.1, herr.2.2.resolve_left (fun h => h hfs)⟩

/-- The witness half of the options agrees with the fields the crash-mode `Open` needs off: `NoSync`. -/
private theorem optsW_ns (opts : Loc) (dq : DFrac) (v : go_etcd_io.bbolt.Options)
    (hv : optsSyncs v) (dqx : DFrac) (x : Bool) :
    (opts ↦{dq} v : IProp GF) ∗ opts.[Options, go!"NoSync"] ↦{dqx} x ⊢ ⌜x = false⌝ := by
  iintro ⟨Hv, Hx⟩
  icases (optsPt_eq opts v dq).1 $$ Hv with ⟨⟨-, -, -, -, -, -, -, -, -, -, H11, -⟩, -⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H11 Hx
  ipureintro; rw [← h]; exact hv.2.1

/-- The witness half of the options agrees with the fields the crash-mode `Open` needs off: `NoGrowSync`. -/
private theorem optsW_ngs (opts : Loc) (dq : DFrac) (v : go_etcd_io.bbolt.Options)
    (hv : optsSyncs v) (dqx : DFrac) (x : Bool) :
    (opts ↦{dq} v : IProp GF) ∗ opts.[Options, go!"NoGrowSync"] ↦{dqx} x ⊢ ⌜x = false⌝ := by
  iintro ⟨Hv, Hx⟩
  icases (optsPt_eq opts v dq).1 $$ Hv with ⟨⟨-, H2, -⟩, -⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H2 Hx
  ipureintro; rw [← h]; exact hv.2.2

private theorem optsAtSyncs_intro' (l : Loc) (dq : DFrac) (o : OptsM) (v : go_etcd_io.bbolt.Options)
    (h : optsVal v o ∧ optsSyncs v) : (l ↦{dq} v : IProp GF) ⊢ optsAtSyncs l dq o := by
  unfold optsAtSyncs; iintro H; iexists v; iframe H; ipureintro; exact h

private theorem optsAtSyncs_elim' (l : Loc) (dq : DFrac) (o : OptsM) :
    optsAtSyncs (GF := GF) l dq o ⊢
      ∃ v : go_etcd_io.bbolt.Options, l ↦{dq} v ∗ ⌜optsVal v o ∧ optsSyncs v⌝ := by
  unfold optsAtSyncs; exact .rfl

/-- **The shared mode's open of an absent name** as `openFileDbC.spec`, the file system not failing,
at `Ek := ¬ PathFits (child d b)` (B7, step D): `os.OpenFile.specCreateSnc` at the caller's share `q` with
`Open.spec`'s update over the absent name as its update (`open_au_create`: it commits at the create,
with the new file's record); on success the outcome is the create (`crIno` rules out `none` at an absent
name) and `Open` holds the created file (`openedC`'s second case). -/
private theorem openFileDbCN_shared
    (hCS : os.OpenFile.specCreateSnc (GF := GF) (hG := hG))
    (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (perm : w32)
    (N : Namespace) (lv : Nat) (D : Data) (Q : BoltName → Ino → IProp GF) (q r : Qp)
    (Nb : NameSet) (hb : NameOk b) (hN : Nb.Mem b) (hpm : perm &&& W32 0o600 = W32 0o600) (hn : h.cur !! b = none) (hqr : q + r = 1) (hfs : FsNoErr) :
    openFileDbC.spec (GF := GF) (hG := hG) (X := Option (Nat × Nat × Ino)) (¬ PathFits (child d b))
      iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osSharedInv R ∗ osPathS R d dq j ∗
        osCallPerm (callKey R d) qc ∗ osCrOwn j Nb b h (some q) ∗
        osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ openFileC (GF := GF) h b D)
          (fun x : BoltName × Option (Nat × Nat × Ino) × Ino => iprop(⌜x.1.ns = N ∧ crIno b h x.2.1 x.2.2⌝ ∗
            boltCrashRec x.1 x.2.2 D D ∗ crOut j Nb b h (DFrac.own r) x.2.1))
          (fun x => Q x.1 x.2.2) (boltAuMaskC N))
      (fun oc => iprop(osPathS (GF := GF) R d dq j ∗ osCallPerm (callKey R d) qc ∗
        osCrOutO j Nb b h (some q) oc))
      (fun oc i => crIno b h oc i) (openedC N lv (child d b) D Q) (child d b)
      perm := by
  iintro %Φ ⟨#Hos, #Hrc, #Hospkg, #Hsi, Hp, Hperm, Hn, Hau⟩ HΦ
  obtain ⟨hfl, hcr, htr⟩ := boltOpenFlag_create
  have hnd : ∀ J, h.cur !! b ≠ some (.dir J) := by
    intro J hJ; rw [hn] at hJ; cases hJ
  ihave Hau := open_au_create N lv (child d b) j Nb b h r D Q hfs hn $$ [Hau]
  · iframe Hau; iexact Hrc
  wp_apply hCS d b (W64 0x42) perm R j Nb dq h (some q) r qc (openCreated N lv (child d b) D Q) hfl hcr htr hpm hb hN hnd hqr
    $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn $Hau]
    as %f %err ⟨Hp, Hperm, %oc, HQ, Ho, Hr⟩
  iapply HΦ
  iexists oc
  dsimp only
  iframe Hp Hperm Ho
  icases Hr with (⟨%fd, %i, %hres, Hf, -, Hfd⟩ | ⟨%herr, #Hok⟩)
  · obtain ⟨rfl, hfd, hi⟩ := hres
    cases oc with
    | none =>
      dsimp only [crIno] at hi
      rw [hn] at hi; cases hi
    | some xsi =>
    obtain ⟨x, s, i1⟩ := xsi
    dsimp only [crIno] at hi
    subst hi
    isplitl [Hf Hfd HQ]
    · ileft
      iexists fd, i
      iframe Hf
      isplitr
      · ipureintro; exact ⟨rfl, hfd, rfl⟩
      rw [boltOpenFd] at *
      iframe Hfd
      unfold openedC
      iright
      dsimp only [openCreated]
      iexact HQ
    · iapply fmtErrorOkOrNil_nil
  · ihave #Hok' := errReadableOrNil_fmt _ $$ Hok
    iframe Hok'
    iright; ipureintro
    exact ⟨herr.1, herr.2.1, herr.2.2.resolve_left (fun h => h hfs)⟩

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
set_option maxHeartbeats 4000000 in
/-- **`Open.spec`** (#88 B7′: the one spec, by cases on the holder `hd`).
- `caller sy`: `Open.wp_proofG` at `Ek := (∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b)`
  (every callee's error arm witnesses `¬ FsNoErr`, the open's either; at a directory, `os.OpenFile.specCreateDirS`'s
  error, R7), the file mappable (`nameHolds`), the options' witness half of
  `optsAtNoErrS`'s points-to.
- `inv Nb qo r Q`: `Open.wp_proofGC` at `Ek := ¬ PathFits (child d b)` (`FsNoErr` a premise), the options'
  witness half of `optsAtSyncs`'s points-to (its `optsNoErr` fields, and `NoSync`/`NoGrowSync` off), the
  file opened by the name's entry: an existing file (`openFileDbC_shared`, at the caller's split `qo`), or,
  the name absent (so `qo = some q`, `osCrSplit`), the created one (`openFileDbCN_shared`). -/
theorem Open.wp_proofPrivate [sync.Assumptions]
    (hCS : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      os.OpenFile.specCreateSnc (GF := GF) (hG := hG))
    (hCD : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], os.OpenFile.specCreateDirS (GF := GF) (hG := hG))
    (hName : os.File.Name.spec (GF := GF) (hG := hG))
    (hFlock : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], flock.spec (GF := GF) (hG := hG))
    (hStat : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], os.File.Stat.spec (GF := GF) (hG := hG))
    (hSize : os.fileStat.Size.spec (GF := GF) (hG := hG))
    (hNI : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.needsInit.spec (GF := GF) (hG := hG))
    (hInit : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.init.spec (GF := GF) (hG := hG))
    (hGPS : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.getPageSize.spec_own (GF := GF) (hG := hG))
    (hMmap : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.mmapUnlocked.spec_own (GF := GF) (hG := hG))
    (hLoad : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.loadFreelist.spec_open (GF := GF) (hG := hG))
    (hSync : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.hasSyncedFreelist.spec (GF := GF) (hG := hG))
    (hFds : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], fdatasync.spec (GF := GF) (hG := hG))
    (hPoison : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      DB.poisonInvalidMeta.spec (GF := GF) (hG := hG))
    (hBegin : DB.Begin.spec (GF := GF) (hG := hG))
    (hCommit : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Tx.Commit_err.spec (GF := GF) (hG := hG))
    (hClose : DB.Close.spec (GF := GF) (hG := hG))
    (hclose : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.close.spec_owned (GF := GF) (hG := hG))
    (hLogger : DB.Logger.spec (GF := GF) (hG := hG))
    (hOptStr : Options.String.spec (GF := GF) (hG := hG))
    (hModeStr : fs.FileMode.String.spec (GF := GF) (hG := hG))
    (hMmapB : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      DB.mmapUnlocked.spec_ownB (GF := GF) (hG := hG))
    (hPzC : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      DB.poisonInvalidMeta.spec_ownC (GF := GF) (hG := hG))
    (hInitC : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.init.specC (GF := GF) (hG := hG)) :
    Open.spec_private (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ hd N l R d b dq j qc h mode opts dqo o D hb hpm hprem
  cases hd with
  | caller sy =>
  dsimp only [openHold, openOpts, openOut, openGotM, openGot, openFits]
  iintro %Φ ⟨#Hpkg, #Hos, %HN, #Hsi, Hp, Hperm, ⟨Hn, Hnh⟩, Hopts, %Hok, Hlgr⟩ HΦ
  icases optsAtNoErrS_elim' opts dqo o sy $$ Hopts with ⟨%v, Hv, %hvs⟩
  have hv : optsVal v o ∧ optsNoErr v := ⟨hvs.1, hvs.2.1⟩
  icases pt_split_half opts v dqo $$ Hv with ⟨Hv1, Hv2⟩
  iapply Open.wp_proofG hName hFlock hStat hSize hNI hInit hGPS hMmap hLoad hSync hFds hPoison
    hBegin hCommit hClose hclose hLogger hOptStr hModeStr _ _ _ N l (child d b) mode opts (dfHalf dqo) o D
    ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b)) (· ≤ 0xFFFFFFFFFFFF)
    (opts ↦{dfHalf dqo} v) (fun hf _ => Or.inl hf)
    (fun _ hn => Or.inr hn)
    (optsW_timeout _ opts (dfHalf dqo) v hv.2)
    (optsW_nfs ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b)) opts (dfHalf dqo) v hv.2)
    (optsW_mmap _ opts (dfHalf dqo) v hv.2) (sy = true)
    (fun dqx x => optsW_nsS opts (dfHalf dqo) v sy (fun h => (hvs.2.2 h).1) dqx x)
    (fun dqx x => optsW_ngsS opts (dfHalf dqo) v sy (fun h => (hvs.2.2 h).2) dqx x)
    (by rw [show ofFn o (functions os.OpenFile []) = functions os.OpenFile [] from if_pos Hok.2.2.1]
        exact openFileDb_shared (openFile_specCreateS_of_Snc hCS) hCD R d b dq j qc h mode D hb hpm)
    $$ [Hp Hperm Hn Hnh Hv1 Hv2 Hlgr]
  · iframe; iframe #
    isplitr
    · ipureintro; exact HN
    isplitr
    · iPkgInit
    isplitl [Hv1]
    · iapply optsAt_intro' opts (dfHalf dqo) o v hv.1 $$ Hv1
    ipureintro; exact ⟨Hok.1, Hok.2.1, trivial, Hok.2.2.2⟩
  inext
  iintro %db %err ⟨Hopts, Hv2, %oc, ⟨Hp, Hperm, Ho⟩, Hr⟩
  icases optsAt_elim' opts (dfHalf dqo) o $$ Hopts with ⟨%v', Hv1⟩
  ihave %hvv := typedPointsto_agree_wand _ _ _ _ _ $$ Hv1 Hv2
  subst hvv
  iapply HΦ
  iframe Hp Hperm
  isplitl [Hv1 Hv2]
  · iapply optsAtNoErrS_intro' opts dqo o v' sy hvs
    iapply pt_join_half opts v' dqo $$ [Hv1 Hv2]
    iframe
  iexists oc
  iframe Ho
  icases Hr with (⟨%Hne, %γ, %i, %Hg, Hb, Hi, Hs, Hc, Hw, Hy⟩ | %He)
  · ileft
    isplitr
    · ipureintro; exact Hne
    iexists γ, i
    iframe Hb Hi Hs Hc Hw Hy
    ipureintro; exact ⟨Hg.1, Hg.2.1, Hg.2.2.1.1, Hg.2.2.1.2, Hg.2.2.2⟩
  · iright; ipureintro; exact He
  | inv Nb qo r Q =>
  obtain ⟨hfs, hN, hnd, hsp⟩ := hprem
  dsimp only [openHold, openOpts, openOut, openGotM, openGot, openFits]
  -- the file opened by the name's entry: existing (any split), or absent (the caller's share `q`)
  have hOF : openFileDbC.spec (GF := GF) (hG := hG) (X := Option (Nat × Nat × Ino)) (¬ PathFits (child d b))
      iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osSharedInv R ∗ osPathS R d dq j ∗
        osCallPerm (callKey R d) qc ∗ osCrOwn j Nb b h qo ∗
        osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ openFileC (GF := GF) h b D)
          (fun x : BoltName × Option (Nat × Nat × Ino) × Ino => iprop(⌜x.1.ns = N ∧ crIno b h x.2.1 x.2.2⌝ ∗
            boltCrashRec x.1 x.2.2 D D ∗ crOut j Nb b h (DFrac.own r) x.2.1))
          (fun x => Q x.1 x.2.2) (boltAuMaskC N))
      (fun oc => iprop(osPathS (GF := GF) R d dq j ∗ osCallPerm (callKey R d) qc ∗ osCrOutO j Nb b h qo oc))
      (fun oc i' => crIno b h oc i') (openedC N l (child d b) D Q) (child d b)
      mode := by
    rcases hcur : h.cur !! b with _ | ⟨i⟩ | ⟨J⟩
    · cases qo with
      | none => obtain ⟨-, i, hi⟩ := hsp; rw [hcur] at hi; cases hi
      | some q => exact openFileDbCN_shared hCS R d b dq j qc h mode N l D Q q r Nb hb hN hpm hcur hsp hfs
    · exact openFileDbC_shared hCS R d b dq j qc h mode N l D Q qo r i Nb hb hN hpm hcur hsp hfs
    · exact absurd hcur (hnd J)
  iintro %Φ ⟨#Hpkg, #Hos, %HN, #Hsi, Hp, Hperm, ⟨Hown, Hau⟩, Hopts, %Hok, Hlgr⟩ HΦ
  icases optsAtSyncs_elim' opts dqo o $$ Hopts with ⟨%v, Hv, %hv⟩
  icases pt_split_half opts v dqo $$ Hv with ⟨Hv1, Hv2⟩
  iapply Open.wp_proofGC hName hFlock hStat hSize hNI hGPS hMmapB hLoad hFds hPzC hclose
    hLogger hOptStr hModeStr hInitC _ _ _ N l (child d b) mode opts (dfHalf dqo) o D Q
    (¬ PathFits (child d b)) (opts ↦{dfHalf dqo} v) hfs
    (optsW_timeout False opts (dfHalf dqo) v hv.2.1)
    (optsW_nfs False opts (dfHalf dqo) v hv.2.1)
    (optsW_mmap False opts (dfHalf dqo) v hv.2.1)
    (optsW_ns opts (dfHalf dqo) v hv.2)
    (optsW_ngs opts (dfHalf dqo) v hv.2)
    hOF
    $$ [Hp Hperm Hown Hv1 Hv2 Hlgr Hau]
  · iframe; iframe #
    isplitr
    · ipureintro; exact HN
    isplitr
    · iPkgInit
    isplitl [Hv1]
    · iapply optsAt_intro' opts (dfHalf dqo) o v hv.1 $$ Hv1
    ipureintro; exact Hok
  inext
  iintro %db %err ⟨Hopts, Hv2, %oc, ⟨Hp, Hperm, Ho⟩, Hr⟩
  icases optsAt_elim' opts (dfHalf dqo) o $$ Hopts with ⟨%v', Hv1⟩
  ihave %hvv := typedPointsto_agree_wand _ _ _ _ _ $$ Hv1 Hv2
  subst hvv
  iapply HΦ
  iframe Hp Hperm
  isplitl [Hv1 Hv2]
  · iapply optsAtSyncs_intro' opts dqo o v' hv
    iapply pt_join_half opts v' dqo $$ [Hv1 Hv2]
    iframe
  iexists oc
  iframe Ho
  icases Hr with (⟨%Hne, %γ, %i, %Hg, Hb, Hi, Hs, Hc, Hw, Hy, HQ⟩ | %He)
  · ileft
    isplitr
    · ipureintro; exact Hne
    iexists γ, i
    iframe Hb Hi Hs Hc Hw Hy HQ
    ipureintro; exact ⟨Hg.1, Hg.2.1, Hg.2.2.1, trivial, Hg.2.2.2⟩
  · iright; ipureintro; exact ⟨He.1, fun _ => Or.inr He.2⟩
  | file sy tf fd i =>
  -- (#92 2a-bis) the caller's own file: `Open.wp_proofG` at the caller's `Ek`, the options' `OpenFile` the caller's
  -- closure (`ofFn` of the model with the actual `OpenFile`), the file opened by it (`openFileDb_file`)
  obtain ⟨hcur, hfd⟩ := hprem
  dsimp only [openHold, openOpts, openOut, openGotM, openGot, openFits]
  iintro %Φ ⟨#Hpkg, #Hos, %HN, #Hsi, Hp, Hperm, ⟨Hf, Hfdo, Hfh⟩, ⟨%v, Hv, %hvs, #Hof⟩, %Hok, Hlgr⟩ HΦ
  have hv : optsVal v { o with openFile := v.OpenFile' } ∧ optsNoErr v := ⟨hvs.1, hvs.2.1⟩
  icases pt_split_half opts v dqo $$ Hv with ⟨Hv1, Hv2⟩
  iapply Open.wp_proofG hName hFlock hStat hSize hNI hInit hGPS hMmap hLoad hSync hFds hPoison
    hBegin hCommit hClose hclose hLogger hOptStr hModeStr _ _ _ N l (child d b) mode opts (dfHalf dqo)
    { o with openFile := v.OpenFile' } D
    ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b)) (· ≤ 0xFFFFFFFFFFFF)
    (opts ↦{dfHalf dqo} v) (fun hf _ => Or.inl hf)
    (fun _ hn => Or.inr hn)
    (optsW_timeout _ opts (dfHalf dqo) v hv.2)
    (optsW_nfs ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b)) opts (dfHalf dqo) v hv.2)
    (optsW_mmap _ opts (dfHalf dqo) v hv.2) (sy = true)
    (fun dqx x => optsW_nsS opts (dfHalf dqo) v sy (fun h => (hvs.2.2.1 h).1) dqx x)
    (fun dqx x => optsW_ngsS opts (dfHalf dqo) v sy (fun h => (hvs.2.2.1 h).2) dqx x)
    (by rw [show ofFn { o with openFile := v.OpenFile' } (functions os.OpenFile []) = v.OpenFile' from if_neg hvs.2.2.2]
        exact openFileDb_file R d b dq j qc h mode D tf fd i v.OpenFile' hfd)
    $$ [Hp Hperm Hf Hfdo Hfh Hv1 Hv2 Hlgr]
  · iframe; iframe #
    isplitr
    · ipureintro; exact HN
    isplitl [Hv1]
    · iapply optsAt_intro' opts (dfHalf dqo) _ v hv.1 $$ Hv1
    ipureintro; exact optsOkF_of_ok Hok v.OpenFile'
  inext
  iintro %db %err ⟨Hopts, Hv2, %u, ⟨Hp, Hperm⟩, Hr⟩
  icases optsAt_elim' opts (dfHalf dqo) _ $$ Hopts with ⟨%v', Hv1⟩
  ihave %hvv := typedPointsto_agree_wand _ _ _ _ _ $$ Hv1 Hv2
  subst hvv
  iapply HΦ
  iframe Hp Hperm
  isplitl [Hv1 Hv2]
  · iexists v'
    isplitl [Hv1 Hv2]
    · iapply pt_join_half opts v' dqo $$ [Hv1 Hv2]
      iframe
    iframe Hof
    ipureintro; exact hvs
  iexists none
  isplitr
  · ipureintro; rfl
  icases Hr with (⟨%Hne, %γ, %i', %Hg, Hb, Hi, Hs, Hc, Hw, Hy⟩ | %He)
  · ileft
    isplitr
    · ipureintro; exact Hne
    iexists γ, i'
    ihave Hw := boltWrM_boltWr γ 1 false true $$ Hw
    iframe Hb Hi Hs Hc Hw Hy
    ipureintro; exact ⟨Hg.1, Hg.2.1, by show h.cur !! b = some (.file i'); rw [Hg.2.2.1]; exact hcur, trivial, Hg.2.2.2⟩
  · iright; ipureintro; exact He

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- The public Open guarantee forgets the flag on the writer right. -/
theorem Open.wp_proof (hOpen : Open.spec_private (GF := GF) (hG := hG)) :
    Open.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ hd N l R d b dq j qc h mode opts dqo o D hb hpm hprem
  iintro %Φ Hpre HΦ
  iapply hOpen hd N l R d b dq j qc h mode opts dqo o D hb hpm hprem $$ Hpre
  inext
  iintro %db %err ⟨Hopts, Hp, Hperm, %oc, Ho, Hr⟩
  iapply HΦ
  iframe Hopts Hp Hperm
  iexists oc
  iframe Ho
  icases Hr with (⟨%he, %γ, %i, %hg, Hb, Hi, Hgot⟩ | %he)
  · ileft
    iframe %he
    iexists γ, i
    iframe %hg Hb Hi
    cases hd with
    | caller sy =>
      isimp only [openGotM] at Hgot
      icases Hgot with ⟨Hs, Hc, Hwr, Hy⟩
      isimp only [openGot]
      iframe Hs Hc Hy
      iapply boltWrM_boltWr γ 1 false true $$ Hwr
    | inv Nb qo r Q => isimp only [openGotM] at Hgot; iexact Hgot
    | file sy tf fd i => isimp only [openGotM] at Hgot; iexact Hgot
  · iright; ipureintro; exact he

end canonC

end proof

end bbolt
end EtcdGrove
end Perennial
