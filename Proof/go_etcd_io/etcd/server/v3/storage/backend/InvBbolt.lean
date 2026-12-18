/-
bbolt as the backend sees it: a key-value contract over the **proved** bbolt's API
(`Spec/go_etcd_io/bbolt/Api.lean`; stage S1 of `notes/bbolt-integration-plan.md`, D-I1 and D-I2,
2026-11-17). Until then the predicates below were axioms (the trust boundary, as the btree's
`ownBTree` was before the btree was verified; `notes/decisions.md`, "The backend: the buffers,
bbolt as a key-value contract, the locks and the views"); now each is a definition over bbolt's
sealed predicates, and the `_kv` specs (`Spec/go_etcd_io/bbolt/*_kv*.lean`) are corollaries of
bbolt's proved specs; since S3e (2026-11-17) `Open_kv` and `DB.Close_kv` too, over bbolt's
error-free `Open` and `Close` in the tree's shared mode, and the file predicates are definitions.

**The file extension's instances, packed (D-I1).** bbolt's API and specs are stated over the Linux
file extension (`[ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]`); the backend and its clients take
no such binders. `FsCtx` bundles the three (with the `os` structs' field facts and, since S3e,
`FsNoErrAll`: the semantics' steps do not fail on files, the premise of bbolt's error-free `Open` and
`Close`); `HasExt.sem_eq` pins the semantics to the program's, so
`FsCtx` is a subsingleton (`FsCtx.eq`) and `theFs` names its one value, if any (a classical
choice). Every predicate is `onFs` of bbolt's, at `theFs` (`False` where there is none); with the
instances in scope, `theFs_eq` rewrites `theFs` to them (`onFs_eq`).

**Data.** A database is its top-level buckets' contents (`Data`, etcd has no nested buckets);
a bucket's cursor order is its sorted entry list (`bktEnts`, bbolt's by `bktEnts_eq`).

**Predicates** (over bbolt's, whose names `γ : DBNames := bbolt.BoltName` are):
- `ownDB db γ D`: the open database `db` (`isBolt`) with committed data `D`, half of it
  (`boltState γ (1/2) D`; the other half, `dbHalf γ D`, is the backend's commit invariant's:
  backend-snapshot B1, 2026-11-20), and (S3e) what it keeps of its file (`dbRestF γ`: since S5 the inode and the
  closer token only); `wrTok γ`: bbolt's whole writer right, unsynced (`boltWr γ 1 false`, R4-A), which
  `Begin(true)` takes and the writer's `Commit` gives back; `isDB db γ`: `db` is the database `γ` (persistent).
- `txLive tx γ q T`: the transaction `tx` of `γ`, live, with the view `T` (`boltTx`; fractional;
  not timeless, `txLive_later`). A read transaction over the snapshot `D` is `txLive tx γ q
  (TxView.ro D)`; each bucket of a view holds fewer than `2 ^ 61` entries (`txLive_size`).
  `txBytes tx γ s b` (persistent): `s` holds `b` while `tx` is live (`txBytes_acc`).
- `ownWTxG tx γ D S G`: the write transaction, begun at the committed `D`, contents `S` now,
  each bucket name `n` at generation `G n`: `txLive` at the view `wView D S G`; `ownWTx tx γ D S`
  is it at some generations. `wBkt tx γ b n g` (persistent): `b` is `tx`'s handle of the bucket
  named `n` at generation `g` (`boltBkt`: of the write transaction, or of a read transaction, whose
  generations are `0`); the write transaction owns its handles' `FillPercent` field
  (`ownWTxG_fill`: any value but a NaN). `DeleteBucket` bumps the name's generation, so a handle of
  a deleted bucket is not current: `Put`/`Delete`/`Cursor` take a handle at the current generation
  only (`nonissues/bbolt-deleted-bucket-handle.md`).
- `ownCur tx γ c T es pos`: a cursor of `tx`, made at the view `T`, over the entries `es`, at
  `pos` (`none`: not positioned; `some i`: at the `i`-th, `es.length` past the end).
- `txDone tx` (persistent): `tx` was committed or rolled back (its `Stats` can be read);
  `txDB tx γ db` (persistent): `tx`'s database.
- `fileHolds path D` (S3e; an axiom until then): the database file at `path` holds `D` (what
  `bolt.Open` reads; what `DB.Close` gives back): `path` is `d/b`, with the path of the directory
  `d`, a share of the call permission and the whole claim on the name `b` in the tree's shared mode,
  and `b` naming a file that holds `D` (bbolt's `fileHolds`) or nothing and `D = ∅` (`nameHolds`).
- `dbFile db γ path` (S3e; an axiom until then, without `γ`; persistent): the open database `db`
  named `γ` is the file at `path`: `γ.ns = dbNs path` (`Open_kv` opens it in that namespace).
- (S5, 2026-11-18) `bPath γ path` (exclusive): the claim on the name `path`, naming the open
  database `γ`'s inode, which `New` gives its caller (until S5 kept in `ownDB`), so that the caller
  may rename another file onto the name while the database is open; `bClosed γ D`: the closed
  database's inode holding `D`, what `Close` gives back; `bPath_join` makes the two the file at the
  name again (`fileHolds`), by the inodes' agreement (`bbolt.boltIno_agree`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBuffer
public import Spec.go_etcd_io.bbolt.Api
public import Spec.go_etcd_io.bbolt.ApiS
public import Spec.go_etcd_io.bbolt.ApiIno
public import GooseLang.Ext.Fs.TreeSharedRes
public import GooseLang.Ext.Fs.FilteredSem
public import GooseLang.Ext.Fs.PathFitsLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

/-- A bucket's contents. -/
abbrev BktData := GMap GoString GoString

/-- A database's data: its top-level buckets by name. -/
abbrev Data := GMap GoString BktData

/-- A bucket's entries in cursor order: sorted by key. -/
def bktEnts (m : BktData) : List Ent := m.toList.mergeSort entLe

/-- bbolt's `MaxKeySize`. -/
def maxKeySize : Nat := 32768

/-- bbolt's `MaxValueSize`. -/
def maxValueSize : Nat := 2 ^ 31 - 2

/-- The first index of a sorted entry list whose key is not below `k` (`Cursor.Seek`). -/
def seekIdx (es : List Ent) (k : GoString) : Nat :=
  (es.takeWhile (fun e => decide (strLt e.1 k))).length

/-- The backend's cursor order is bbolt's. -/
theorem bktEnts_eq (m : BktData) : bktEnts m = bbolt.bktEnts m := rfl

/-- The backend's `seekIdx` is bbolt's. -/
theorem seekIdx_eq (es : List Ent) (k : GoString) : seekIdx es k = bbolt.seekIdx es k := rfl

/-- **bbolt's `Close` succeeds** (opaque, a named premise about the program's environment; D22
receiver epochs, S8d, W7, 2026-10-25): `db.Close()` does not fail for the environment's reasons
(unmapping the file, releasing its lock, closing it: I/O). `DB.Close_kv`'s axiom gives
`¬ dbCloseOk` on an error; `storage.snapOpensOk` excludes it (`applySnapshot`'s goroutine closing
the old backend panics on an error, `server.go:1137`). (S3e, 2026-11-17) `DB.Close_kv` is a theorem
now, with no error case (the semantics' steps do not fail on files, `FsNoErrAll`): nothing gives
`¬ dbCloseOk` any more, and it is `True` (a definition): the specs that still state it as a premise
or an error case are unchanged, their premise trivial and their error case `False`. -/
def dbCloseOk : Prop := True

/-- **bbolt's `Open` succeeds** (opaque, a named premise about the program's environment, as
`dbCloseOk`; 2026-11-08, the user's decision for mvccrand's closed theorem: "an assumption that the
backend opening doesn't panic"): `bolt.Open(path, …)` of the program's database files does not fail
for the environment's reasons (the file's creation, lock, `mmap` of the initial size, reads and the
first meta pages' writes: I/O, address space, another process holding the lock). `Open_kv`'s axiom
gives `¬ dbOpenOk` on an error, so `backend.New`, which panics on one (`backend.go:236`), panics
only under `¬ dbOpenOk`. The server's `storage.dbOpensOk` (`InvOpen.lean`) states the same of
the files `storage.OpenBackend` opens, for its own axiom. (S3e, 2026-11-17) `Open_kv` is a theorem
now, with no error case: nothing gives `¬ dbOpenOk` any more, and it is `True` (a definition), as
`dbCloseOk`. -/
def dbOpenOk : Prop := True

/-- The ghost names of a bbolt database: bbolt's (D-I2; until S1 a structure of two names). Since the
generation-indexed backend (#92, landing 1, 2026-12-17) these are a **generation's** real names, what a
transaction's wrappers (`txLive`, `txBytes`, `wBkt`, ...) are indexed by; the backend's own database name is
the virtual `VDB`. -/
abbrev DBNames := bbolt.BoltName

/-- **A generation of the backend's database** (#92, `notes/defrag-proof/plan.md`, "`finishDefrag`: the
generation-indexed backend" and its amendments): its index `k`, its `*bolt.DB` and its bbolt names. -/
structure Gen where
  k : Nat
  db : Loc
  names : bbolt.BoltName
  deriving Inhabited, DecidableEq

instance gen_countable : Pos.Countable Gen :=
  countableOfLeftInverse (fun x : Gen => (x.k, x.db, x.names)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (fun _ => rfl)

/-- **The backend's database's virtual name** (#92, landing 1): the ghost names of the current generation
(`genCur`, a ghost variable of `Option Gen`), the history of the generations (`genAt`, a ghost map
`k ↦ Gen` of discarded elements), the current file's inode (`inoCur`), and the namespace and level every
generation's bbolt names have (`Open` is called with them: the path does not change). (#92 landing 2a) With
the swap's data (`swpTok`, a ghost variable of `Data`): the committed data the commit invariant was left at by
`finishDefrag`'s swap stop, half the invariant's swap case, half the swapper's (whole in `dbRestF` otherwise). -/
structure VDB where
  cur : GName
  hist : GName
  ino : GName
  ns : Namespace
  lvl : Nat
  swp : GName
  deriving Inhabited, DecidableEq

instance vdb_countable : Pos.Countable VDB :=
  countableOfLeftInverse (fun x : VDB => (x.cur, x.hist, x.ino, x.ns, x.lvl, x.swp))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩) (fun _ => rfl)

/-! ## The file extension's instances (D-I1) -/


section fsctx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Fs in
/-- **The file system does not fail** (S3e, 2026-11-17): the steps of the semantics satisfy
`NoIoErr` and `NoMapLockErr` for an `IoSet` covering every file and every path (the premises of
bbolt's error-free `Open` and `Close`, `Open_sharedNoErr.spec`, `DB.Close_ownNoErr.spec`). A class
(a proposition), so that `FsCtx` stays a subsingleton. -/
class FsNoErrAll [ExtSemantics fsExt] : Prop where
  ok : ∃ Sio : IoSet, (∀ st i, Sio.ino st i) ∧ (∀ p, Sio.path p) ∧
    FsStepSat (NoIoErr Sio) ∧ FsStepSat (NoMapLockErr Sio)

open Fs in
/-- **The Linux file extension's instances**, packed: its semantics, the model's facts about it,
its place in the program's extensions (with the global `fs_interp`). (Until 2026-11-24 it also held
the field facts of the then trusted `os.file` and `os.fileStat`, `os.file.FieldAssumptions`; Go-model
overlays S5 made both translated layouts; `GF` stays a parameter, now unused, so that its uses
are unchanged.) -/
structure FsCtx (GF : BundledGFunctors) where
  S : ExtSemantics fsExt
  ok : @FsSemOk S
  has : @HasExt _ _ _ fsExt S fs_interp
  ne : @FsNoErrAll S

/-- **There is at most one `FsCtx`**: `HasExt.sem_eq` pins the semantics to the program's (the
position of `fsExt` in the list of extensions is a proof of a proposition), and the other
fields are proofs. -/
theorem FsCtx.eq (a b : FsCtx GF) : a = b := by
  obtain ⟨S1, ok1, h1, _⟩ := a
  obtain ⟨S2, ok2, h2, _⟩ := b
  have hS : S1 = S2 := h1.sem_eq.symm.trans h2.sem_eq
  subst hS
  rfl

instance FsCtx.subsingleton : Subsingleton (FsCtx GF) := ⟨FsCtx.eq GF⟩

open Classical in
/-- **The program's file-extension instances**, if it has them (a classical choice of the one
value of `FsCtx`). -/
def theFs : Option (FsCtx GF) :=
  if h : Nonempty (FsCtx GF) then some (Classical.choice h) else none

open Fs in
/-- With the instances in scope, `theFs` is them. -/
theorem theFs_eq [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt]
 [ne : FsNoErrAll] :
    theFs GF = some ⟨S, ok, has, ne⟩ := by
  unfold theFs
  rw [dif_pos ⟨⟨S, ok, has, ne⟩⟩]
  exact congrArg some (FsCtx.eq GF _ _)

end fsctx

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Fs

/-- **A proposition over the file extension's instances, at the program's** (`False` if it has
none). -/
def onFs (f : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], IProp GF) : IProp GF :=
  match theFs GF with
  | some c => @f c.S c.ok c.has
  | none => iprop(False)

/-- `onFs` with the instances in scope. -/
theorem onFs_eq [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt]
 [FsNoErrAll]
    (f : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], IProp GF) :
    onFs f = @f S ok has := by
  unfold onFs; rw [theFs_eq]

theorem onFs_some {c : FsCtx GF} (h : theFs GF = some c)
    (f : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], IProp GF) :
    onFs f = @f c.S c.ok c.has := by
  unfold onFs; rw [h]

theorem onFs_none (h : theFs GF = none)
    (f : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], IProp GF) :
    onFs (GF := GF) f = iprop(False) := by
  unfold onFs; rw [h]

/-! ### The generations (#92, landing 1) -/

/-- **The current generation is `og`**, at the share `q` (a ghost variable; `none` only during the swap of
`finishDefrag`, landing 2). Its whole is held in three parts: the commit invariant's half (in `dbHalf`, or the
crash record `dbCrashKeep`), the batch lock's quarter (in `ownDB`), and `b.mu`'s guard's quarter. -/
def genCur (γv : VDB) (q : Qp) (og : Option Gen) : IProp GF := ghostVar γv.cur q og

/-- **The namespace of the database opened at `p`** (S3e): `Open` is called with it, so that a
database's names (`γ.ns`) record its path (`dbFile`). -/
def dbNs (p : GoString) : Namespace := ndot (ndot nroot "etcdBackendDb") (p.map (fun c : w8 => c.toNat))

theorem dbNs_inj {p p' : GoString} (h : dbNs p = dbNs p') : p = p' := by
  unfold dbNs ndot at h
  have h1 := (List.cons.inj h).1
  have h2 := Pos.encode_inj h1
  exact (List.map_inj_right (fun a b hab => BitVec.eq_of_toNat_eq hab)).mp h2

theorem dbNs_osN (p : GoString) : (↑(dbNs p) : CoPset) ## ↑osN := by
  unfold dbNs osN
  apply ndot_preserve_disjoint_l
  exact ndot_ne_disjoint nroot (show ("etcdBackendDb" : String) ≠ "osfs" by decide)

/-- **Generation `k` is `gd`** (persistent): a discarded element of the history, its bbolt names in the
virtual name's namespace and level, and `gd.db` the open database `gd.names` (`isBolt`); (#92 2a-bis, ledger
2026-12-18) its namespace records the path bbolt opened it at (`dbNs gd.names.path`, `genAt_path`). -/
def genAt (γv : VDB) (k : Nat) (gd : Gen) : IProp GF :=
  iprop(ghostMapElem γv.hist k DFrac.discard gd ∗
    ⌜gd.k = k ∧ gd.names.ns = γv.ns ∧ gd.names.lvl = γv.lvl ∧ gd.names.ns = dbNs gd.names.path⌝ ∗
    onFs (bbolt.isBolt gd.db gd.names))

/-- **The current generation's file is the inode `i`**, at the share `q`: half in the path claim (`bPath`),
half in what the open database keeps of its file (`dbRestF`). -/
def inoCur (γv : VDB) (q : Qp) (i : Fs.Ino) : IProp GF := ghostVar γv.ino q i

/-- (#92 landing 2a) **The swap's data is `D`**, at the share `q` (a ghost variable): whole in `dbRestF` (the batch
lock's) while the backend is not swapping; during `finishDefrag`'s swap, half in the commit invariant's swap case and
half the swapper's, so that the invariant is put back (`swap_back`, `swap_advance`) at the data it was left at. -/
def swpTok (γv : VDB) (q : Qp) (D : Data) : IProp GF := ghostVar γv.swp q D

instance swpTok_timeless (γv : VDB) (q : Qp) (D : Data) : Timeless (swpTok (GF := GF) γv q D) := by
  unfold swpTok; infer_instance

/-- The history's authority (in `dbRestF`: the batch lock's). -/
def genHist (γv : VDB) : IProp GF := iprop(∃ m : GMap Nat Gen, ghostMapAuth γv.hist 1 m)

instance genCur_timeless (γv : VDB) (q : Qp) (og : Option Gen) : Timeless (genCur (GF := GF) γv q og) := by
  unfold genCur; infer_instance
instance inoCur_timeless (γv : VDB) (q : Qp) (i : Fs.Ino) : Timeless (inoCur (GF := GF) γv q i) := by
  unfold inoCur; infer_instance
instance genHist_timeless (γv : VDB) : Timeless (genHist (GF := GF) γv) := by
  unfold genHist; infer_instance
instance genAt_persistent (γv : VDB) (k : Nat) (gd : Gen) : Persistent (genAt (GF := GF) γv k gd) := by
  unfold genAt onFs; split <;> infer_instance

/-- Two shares of the current generation agree. -/
theorem genCur_agree (γv : VDB) (q1 q2 : Qp) (a b : Option Gen) :
    genCur (GF := GF) γv q1 a ∗ genCur γv q2 b ⊢ ⌜a = b⌝ := by
  unfold genCur
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  ipureintro; exact H.2

/-- Two shares of the current generation agree, kept. -/
theorem genCur_agree' (γv : VDB) (q1 q2 : Qp) (a b : Option Gen) :
    genCur (GF := GF) γv q1 a ∗ genCur γv q2 b ⊢ genCur γv q1 a ∗ genCur γv q2 b ∗ ⌜a = b⌝ := by
  unfold genCur
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  iframe H1 H2
  ipureintro; exact H.2

/-- Two shares of the current file agree. -/
theorem inoCur_agree (γv : VDB) (q1 q2 : Qp) (a b : Fs.Ino) :
    inoCur (GF := GF) γv q1 a ∗ inoCur γv q2 b ⊢ ⌜a = b⌝ := by
  unfold inoCur
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  ipureintro; exact H.2

/-- A generation's facts. -/
theorem genAt_facts (γv : VDB) (k : Nat) (gd : Gen) :
    genAt (GF := GF) γv k gd ⊢ ⌜gd.k = k ∧ gd.names.ns = γv.ns ∧ gd.names.lvl = γv.lvl⌝ := by
  unfold genAt
  iintro ⟨-, %h, -⟩
  ipureintro; exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- (#92 2a-bis, ledger 2026-12-18) **A generation's namespace records its path**: `b.db.Path()` (`gd.names.path`)
is the backend's path, by `dbNs_inj` with `dbFile`'s `γ.db.ns = dbNs path`. -/
theorem genAt_path (γv : VDB) (k : Nat) (gd : Gen) :
    genAt (GF := GF) γv k gd ⊢ ⌜gd.names.ns = dbNs gd.names.path⌝ := by
  unfold genAt
  iintro ⟨-, %h, -⟩
  ipureintro; exact h.2.2.2

/-- The path of a generation of the backend whose virtual namespace is `dbNs path`. -/
theorem genAt_path_eq (γv : VDB) (k : Nat) (gd : Gen) (path : GoString) (h : γv.ns = dbNs path) :
    genAt (GF := GF) γv k gd ⊢ ⌜gd.names.path = path⌝ := by
  iintro #Ha
  icases genAt_facts γv k gd $$ Ha with %hf
  icases genAt_path γv k gd $$ Ha with %hp
  ipureintro
  exact dbNs_inj (hp.symm.trans (hf.2.1.trans h))

/-! ### The database files (S3e) -/

/-- **The file at `path` holds a database with the data `D`**, at the instances: `path` is
`d/b`, the name `b` of the directory `d` (`osPathS`, a share of the call permission of `d`'s root
(`callKey R d`: per root since wal-link L4), the whole claim on `b`, in the shared mode of the tree), and `b` names a file holding `D` or nothing with
`D = ∅` (bbolt's `nameHolds`): what bbolt's `Open_sharedNoErr.spec` takes. -/
def fileHoldsF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (D : Data) :
    IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗ osPathS R d dq j ∗
    osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own 1) h ∗ bbolt.nameHolds h b D)

/-- **What an open database keeps of its file** (S3e; S5, 2026-11-18: the inode only), at the
instances: the inode `Open` opened (`boltIno γ i`, which `Close` needs to give the file back), and
the right to close it (`boltCloser`, S3f; gap 6, #92 2a-bis: half of it, `dfInv` keeps the other), and that the backend opened it at level `0` (B10: its read
transactions' reader slots are `levelTok 0`, `rdRest`). The claim on the file's name is no longer here: `New`
gives it to its caller (`bPath`), so that a client may rename another file onto the name while the
database is open (the server's snapshot install). -/
def dbRestF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (γv : VDB) (gd : Gen) : IProp GF :=
  iprop(∃ i : Ino, inoCur γv (1 : Qp).half.half i ∗ bbolt.boltIno gd.names i ∗ bbolt.boltCloserQ gd.names (1 : Qp).half ∗
    ⌜gd.names.lvl = 0⌝ ∗ genHist γv ∗
    -- (#92 landing 2a) the swap's data, whole (the swap stop takes it out)
    (∃ X : Data, swpTok γv 1 X))

/-- `db` is the open database `γ` with committed data `D`: half of bbolt's `boltState` (the other
half is the backend's commit invariant's, `cmtInv`, through which a commit fires bbolt's update and a
snapshot reads the committed data without the batch lock: backend-snapshot B1, 2026-11-20; until
then all of it), and what it keeps of its file (`dbRestF`, S3e). -/
def ownDBN (db : Loc) (γv : VDB) (nm : DBNames) (D : Data) : IProp GF :=
  iprop(∃ gd : Gen, genCur γv (1 : Qp).half.half (some gd) ∗ genAt γv gd.k gd ∗ ⌜gd.db = db ∧ gd.names = nm⌝ ∗
    onFs iprop(bbolt.boltState nm (1 : Qp).half D ∗ dbRestF γv gd))

/-- `ownDBN` at some names: the open database `db`, the current generation of `γv`, with committed data
`D` (#92 landing 1: until then over bbolt's names directly). -/
def ownDB (db : Loc) (γv : VDB) (D : Data) : IProp GF := iprop(∃ nm : DBNames, ownDBN db γv nm D)

/-- **The other half of the committed data's `boltState`** (backend-snapshot B1), at the current
generation's names `nm`: with the commit invariant's half of `genCur` (#92 landing 1). -/
def dbHalfN (γv : VDB) (nm : DBNames) (D : Data) : IProp GF :=
  iprop(∃ gd : Gen, genCur γv (1 : Qp).half (some gd) ∗ ⌜gd.names = nm ∧ nm.ns = γv.ns⌝ ∗
    onFs iprop(bbolt.boltState nm (1 : Qp).half D))

/-- **The other half of the committed data's `boltState`** (backend-snapshot B1): what the
constructor puts in the backend's commit invariant (`cmtInv`) beside `ownDB`'s half, and what
`Close` takes back out of it; at the current generation (#92 landing 1). -/
def dbHalf (γv : VDB) (D : Data) : IProp GF := iprop(∃ nm : DBNames, dbHalfN γv nm D)

instance dbHalfN_timeless (γv : VDB) (nm : DBNames) (D : Data) : Timeless (dbHalfN (GF := GF) γv nm D) := by
  unfold dbHalfN onFs; split <;> infer_instance

instance dbHalf_timeless (γv : VDB) (D : Data) : Timeless (dbHalf (GF := GF) γv D) := by
  unfold dbHalf; infer_instance

/-- (#92 landing 2a) **`dbHalf` at the generation `gd`**: the plain commit invariant's open case, where the current
generation is the defragmentation mark's (`cmtBody`), so that a holder of a share of the mark knows the current
generation (its pointer, which `b.db` holds, and its bbolt names). -/
def dbHalfAt (γv : VDB) (gd : Gen) (D : Data) : IProp GF :=
  iprop(genCur γv (1 : Qp).half (some gd) ∗ ⌜gd.names.ns = γv.ns⌝ ∗
    onFs iprop(bbolt.boltState gd.names (1 : Qp).half D))

instance dbHalfAt_timeless (γv : VDB) (gd : Gen) (D : Data) : Timeless (dbHalfAt (GF := GF) γv gd D) := by
  unfold dbHalfAt onFs; split <;> infer_instance

/-- The half at a generation is the half. -/
theorem dbHalfAt_dbHalf (γv : VDB) (gd : Gen) (D : Data) : dbHalfAt (GF := GF) γv gd D ⊢ dbHalf γv D := by
  unfold dbHalfAt dbHalf dbHalfN
  iintro ⟨Hc, %h, Hs⟩
  iexists gd.names, gd
  iframe Hc Hs
  ipureintro; exact ⟨rfl, h⟩

/-- The half, beside a share of the current generation `gd`, is the half at `gd`. -/
theorem dbHalf_dbHalfAt (γv : VDB) (gd : Gen) (q : Qp) (D : Data) :
    genCur (GF := GF) γv q (some gd) ∗ dbHalf γv D ⊢ genCur γv q (some gd) ∗ dbHalfAt γv gd D := by
  unfold dbHalfAt dbHalf dbHalfN
  iintro ⟨Hg, %nm', %gd', Hc', %h', Hs⟩
  icases genCur_agree' γv _ _ _ _ $$ [$Hg $Hc'] with ⟨Hg, Hc', %Hag⟩
  have hge : gd' = gd := (Option.some.inj Hag).symm
  subst hge
  obtain ⟨hn, h2⟩ := h'
  subst hn
  iframe Hg Hc' Hs
  ipureintro; exact h2

/-- **The commit invariant's half at its version `ν`** (the committed txid, `bbolt.boltStateV`), at the
current generation's names `nm`. -/
def dbHalfVN (γv : VDB) (nm : DBNames) (D : Data) (ν : Nat) : IProp GF :=
  iprop(∃ gd : Gen, genCur γv (1 : Qp).half (some gd) ∗ ⌜gd.names = nm ∧ nm.ns = γv.ns⌝ ∗
    onFs iprop(bbolt.boltStateV nm (1 : Qp).half D ν))

instance dbHalfVN_timeless (γv : VDB) (nm : DBNames) (D : Data) (ν : Nat) :
    Timeless (dbHalfVN (GF := GF) γv nm D ν) := by
  unfold dbHalfVN onFs; split <;> infer_instance

/-- **The commit invariant's half at its version `ν`** (the committed txid, `bbolt.boltStateV`): what
C-I1's `dbCrashKeep_take` lends for `Tx.Commit`'s update, whose commit gives the data back at `ν + 1`. -/
def dbHalfV (γv : VDB) (D : Data) (ν : Nat) : IProp GF := iprop(∃ nm : DBNames, dbHalfVN γv nm D ν)

/-- The half at a version is the half. -/
theorem dbHalfVN_dbHalfN (γv : VDB) (nm : DBNames) (D : Data) (ν : Nat) :
    dbHalfVN (GF := GF) γv nm D ν ⊢ dbHalfN γv nm D := by
  unfold dbHalfVN dbHalfN
  iintro ⟨%gd, Hc, %h, H⟩
  iexists gd
  iframe Hc
  isplitr
  · ipureintro; exact h
  unfold onFs
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    iapply (bbolt.boltState_eq_V (GF := GF) nm (1 : Qp).half D).2
    iexists ν
    iexact H
  · iexact H

/-- The half at a version is the half. -/
theorem dbHalfV_dbHalf (γv : VDB) (D : Data) (ν : Nat) :
    dbHalfV (GF := GF) γv D ν ⊢ dbHalf γv D := by
  unfold dbHalfV dbHalf
  iintro ⟨%nm, H⟩
  iexists nm
  iapply dbHalfVN_dbHalfN $$ H

/-- **The batch lock's database and the commit invariant's half are at the same generation**: their shares
of `genCur` agree. -/
theorem ownDBN_dbHalf (db : Loc) (γv : VDB) (nm : DBNames) (D D' : Data) :
    ownDBN (GF := GF) db γv nm D ∗ dbHalf γv D' ⊢ ownDBN db γv nm D ∗ dbHalfN γv nm D' := by
  unfold ownDBN dbHalf dbHalfN genCur
  iintro ⟨⟨%gd, Hc, #Ha, %h, Hr⟩, ⟨%nm', %gd', Hc', %h', Hs⟩⟩
  icombine Hc Hc' gives %he
  have he := he.2
  injection he with he
  subst he
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  subst h2 h1'
  isplitl [Hc Hr]
  · iexists gd; iframe Hc Ha Hr; ipureintro; exact ⟨h1, rfl⟩
  · iexists gd; iframe Hc' Hs; ipureintro; exact ⟨rfl, h2'⟩

/-- `ownDBN_dbHalf` at a version. -/
theorem ownDBN_dbHalfV (db : Loc) (γv : VDB) (nm : DBNames) (D D' : Data) (ν : Nat) :
    ownDBN (GF := GF) db γv nm D ∗ dbHalfV γv D' ν ⊢ ownDBN db γv nm D ∗ dbHalfVN γv nm D' ν := by
  unfold ownDBN dbHalfV dbHalfVN genCur
  iintro ⟨⟨%gd, Hc, #Ha, %h, Hr⟩, ⟨%nm', %gd', Hc', %h', Hs⟩⟩
  icombine Hc Hc' gives %he
  have he := he.2
  injection he with he
  subst he
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  subst h2 h1'
  isplitl [Hc Hr]
  · iexists gd; iframe Hc Ha Hr; ipureintro; exact ⟨h1, rfl⟩
  · iexists gd; iframe Hc' Hs; ipureintro; exact ⟨rfl, h2'⟩

/-- **`b.mu`'s guard's share of the current generation** (#92 landing 1), at `q`: the current generation
`gd` (with its history entry: its database is bbolt's), whose pointer is `db`. `b.mu`'s guard holds it at
`q/4` beside `b.db ↦{q} db`. -/
def genCurAt (γv : VDB) (q : Qp) (db : Loc) : IProp GF :=
  iprop(∃ gd : Gen, genCur γv q (some gd) ∗ genAt γv gd.k gd ∗ ⌜gd.db = db⌝)

/-- `genCurAt` splits and joins (its generation agrees). -/
theorem genCurAt_split (γv : VDB) (q1 q2 : Qp) (db : Loc) :
    genCurAt (GF := GF) γv (q1 + q2) db ⊣⊢ genCurAt γv q1 db ∗ genCurAt γv q2 db := by
  unfold genCurAt genCur
  constructor
  · iintro ⟨%gd, Hc, #Ha, %h⟩
    icases ghostVar_split γv.cur (some gd) q1 q2 $$ Hc with ⟨H1, H2⟩
    isplitl [H1]
    · iexists gd; iframe H1 Ha; ipureintro; exact h
    · iexists gd; iframe H2 Ha; ipureintro; exact h
  · iintro ⟨⟨%gd, H1, #Ha, %h⟩, ⟨%gd', H2, -, -⟩⟩
    icombine H1 H2 gives %he
    have he := he.2
    injection he with he
    subst he
    iexists gd
    iframe Ha
    isplitl [H1 H2]
    · iframe H1 H2
    · ipureintro; exact h

/-- The guard's share and the batch lock's database name one generation: the names' facts. -/
theorem genCurAt_ownDBN (γv : VDB) (q : Qp) (db db' : Loc) (nm : DBNames) (D : Data) :
    genCurAt (GF := GF) γv q db ∗ ownDBN db' γv nm D ⊢
      genCurAt γv q db ∗ ownDBN db' γv nm D ∗ ⌜db = db'⌝ := by
  unfold genCurAt ownDBN genCur
  iintro ⟨⟨%gd, Hc, #Ha, %h⟩, ⟨%gd', Hc', #Ha', %h', Hr⟩⟩
  icombine Hc Hc' gives %he
  have he := he.2
  injection he with he
  subst he
  isplitl [Hc]
  · iexists gd; iframe Hc Ha; ipureintro; exact h
  isplitl [Hc' Hr]
  · iexists gd; iframe Hc' Ha Hr; ipureintro; exact h'
  ipureintro; rw [← h, h'.1]

/-- The batch lock's database's facts: its names in the virtual name's namespace and level. -/
theorem ownDBN_names (db : Loc) (γv : VDB) (nm : DBNames) (D : Data) :
    ownDBN (GF := GF) db γv nm D ⊢ ownDBN db γv nm D ∗ ⌜nm.ns = γv.ns ∧ nm.lvl = γv.lvl⌝ := by
  unfold ownDBN
  iintro ⟨%gd, Hc, #Ha, %h, Hr⟩
  icases genAt_facts γv gd.k gd $$ Ha with %hf
  isplitl [Hc Hr]
  · iexists gd; iframe Hc Ha Hr; ipureintro; exact h
  ipureintro; rw [← h.2]; exact ⟨hf.2.1, hf.2.2⟩

/-- The batch lock's database is a generation's (its history entry). -/
theorem ownDBN_genAt (db : Loc) (γv : VDB) (nm : DBNames) (D : Data) :
    ownDBN (GF := GF) db γv nm D ⊢ ownDBN db γv nm D ∗
      ∃ (k : Nat) (gd : Gen), genAt γv k gd ∗ ⌜gd.db = db ∧ gd.names = nm⌝ := by
  unfold ownDBN
  iintro ⟨%gd, Hc, #Ha, %h, Hr⟩
  isplitl [Hc Hr]
  · iexists gd; iframe Hc Ha Hr; ipureintro; exact h
  iexists gd.k, gd
  iframe Ha
  ipureintro; exact h

/-- **Generation 0 allocated** (#92 landing 1; in the open glues of the proved `New`, right after bbolt's `Open`):
the virtual name of a database `db` just opened at the names `nm` (level `0`, its file the inode `i`), its
history `0 ↦ gd`, the current generation `gd` whole (the batch lock's quarter in `ownDBN`, the commit invariant's
half, `b.mu`'s guard's quarter) and the current file whole (half in `ownDBN`'s `dbRestF`, half for the path claim); the
other half of the closer token, for `dfInv` (gap 6). (#92 landing 2b-1) The current file in three pieces: a quarter
in `dbRestF`, half for the path claim, a quarter for the commit invariant (crash mode: its cases; plain: `inoInvP`). -/
theorem vdb_alloc [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (db : Loc) (nm : DBNames) (D : Data) (i : Fs.Ino) (hpath : nm.ns = dbNs nm.path) :
    bbolt.isBolt (GF := GF) db nm ∗ bbolt.boltState nm (1 : Qp).half D ∗ bbolt.boltIno nm i ∗
      bbolt.boltCloser nm ∗ ⌜nm.lvl = 0⌝ ⊢
    |==> ∃ (γv : VDB) (gd : Gen), ⌜γv.ns = nm.ns ∧ γv.lvl = nm.lvl ∧ gd.names = nm ∧ gd.db = db ∧ gd.k = 0⌝ ∗
      ownDBN db γv nm D ∗ genCur γv (1 : Qp).half (some gd) ∗ genCurAt γv (1 : Qp).half.half db ∗
      inoCur γv (1 : Qp).half i ∗ inoCur γv (1 : Qp).half.half i ∗ genAt γv 0 gd ∗ bbolt.boltCloserQ nm (1 : Qp).half := by
  iintro ⟨#Hb, Hs, #Hino, Hcl, %hl⟩
  icases (bbolt.boltCloser_halves nm).1 $$ Hcl with ⟨Hcl, Hcl2⟩
  imod ghostVar_alloc (GF := GF) (some (⟨0, db, nm⟩ : Gen)) with ⟨%gc, Hc⟩
  imod ghostVar_alloc (GF := GF) i with ⟨%gi, Hi⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Gen) (GF := GF) with ⟨%gh, Hh⟩
  imod ghost_map_insert_persist (0 : Nat) (⟨0, db, nm⟩ : Gen) (by rfl) $$ Hh with ⟨Hh, #He⟩
  imod ghostVar_alloc (GF := GF) D with ⟨%gs, Hsw⟩
  ihave Hc : ghostVar gc ((1 : Qp).half + ((1 : Qp).half.half + (1 : Qp).half.half)) (some (⟨0, db, nm⟩ : Gen)) $$ [Hc]
  · rw [Qp.half_add_half, Qp.half_add_half]; iexact Hc
  icases ghostVar_split gc _ _ _ $$ Hc with ⟨Hc1, Hc2⟩
  icases ghostVar_split gc _ _ _ $$ Hc2 with ⟨Hc2, Hc3⟩
  ihave Hi : ghostVar gi ((1 : Qp).half + (1 : Qp).half) i $$ [Hi]
  · rw [Qp.half_add_half]; iexact Hi
  icases ghostVar_split gi _ _ _ $$ Hi with ⟨Hi1, Hi2⟩
  ihave Hi1 : ghostVar gi ((1 : Qp).half.half + (1 : Qp).half.half) i $$ [Hi1]
  · rw [Qp.half_add_half]; iexact Hi1
  icases ghostVar_split gi _ _ _ $$ Hi1 with ⟨Hi1, Hi3⟩
  ihave #Ha : genAt (⟨gc, gh, gi, nm.ns, nm.lvl, gs⟩ : VDB) 0 (⟨0, db, nm⟩ : Gen) $$ []
  · unfold genAt
    rw [onFs_eq]
    iframe He Hb
    ipureintro; exact ⟨rfl, rfl, rfl, hpath⟩
  imodintro
  iexists ⟨gc, gh, gi, nm.ns, nm.lvl, gs⟩, ⟨0, db, nm⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  iframe Ha
  isplitl [Hc2 Hs Hi1 Hcl Hh Hsw]
  · unfold ownDBN
    iexists ⟨0, db, nm⟩
    iframe Ha
    isplitl [Hc2]
    · unfold genCur; iexact Hc2
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    rw [onFs_eq]
    iframe Hs
    unfold dbRestF
    iexists i
    iframe Hino Hcl
    isplitl [Hi1]
    · unfold inoCur; iexact Hi1
    isplitr
    · ipureintro; exact hl
    isplitl [Hh]
    · unfold genHist
      iexists _
      iexact Hh
    iexists D
    unfold swpTok; iexact Hsw
  isplitl [Hc1]
  · unfold genCur; iexact Hc1
  isplitl [Hc3]
  · unfold genCurAt
    iexists ⟨0, db, nm⟩
    iframe Ha
    isplitl [Hc3]
    · unfold genCur; iexact Hc3
    ipureintro; rfl
  iframe Hcl2
  isplitl [Hi2]
  · unfold inoCur; iexact Hi2
  unfold inoCur; iexact Hi3

/-- **The claim on the name `path`, which names the inode `i`** (S5), at the instances: `path` is
`d/b`, with the path of `d`, a share of the call permission, and the whole claim on `b`, whose
current entry is the file `i` (`fileHoldsF` without the file's contents). -/
def nameAtF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (i : Ino) :
    IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own 1) h)

/-- **The file at `path` holds `D`, a file** (S5), at the instances: `fileHoldsF`'s case of a file
(the claim on the name naming the inode `i`, whose file holds a database with the data `D`). -/
def fileAtF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (D : Data) :
    IProp GF :=
  iprop(∃ i : Ino, nameAtF path i ∗ bbolt.fileHoldsM i D)

/-- **The name `path` is free** (S5), at the instances: the whole claim on it (with the path's spine
and a share of the call permission), naming nothing. -/
def fileFreeF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = none ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own 1) h)

/-- **The file at `path` holds `D`, and is a file** (S5; exclusive): what a received snapshot's file
is (`snapDirInvH`'s files), what `os.Rename` moves. -/
def fileAt (path : GoString) (D : Data) : IProp GF := onFs (fileAtF path D)

/-- **The name `path` is free** (S5; exclusive): the claim on a name no file has, what `SaveDBFrom`
saves a snapshot's file under. -/
def fileFree (path : GoString) : IProp GF := onFs (fileFreeF path)

/-- **The log's entry `x` renamed the file at `src` onto `dst`** (pin e94f33b50, 2026-11-25), at the
instances: the rename of a file (the inode `i`) from the name `bs` of the directory `j` onto the name
`bt` of `j'`, `src` and `dst` being `d/bs` and `d/bt`. -/
def renameEntF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (src dst : GoString) (x : Nat) :
    IProp GF :=
  iprop(∃ (d bs bt : GoString) (j j' i : Ino) (old : Option Node) (s : Nat),
    ⌜src = child d bs ∧ dst = child d bt⌝ ∗
    osLogEnt x (⟨.rename j bs j' bt (.file i) old, s⟩ : LogEntry))

/-- **The file at `src` was renamed onto `dst`** (pin e94f33b50, 2026-11-25): the rename's
entry is in the log (`osLogLb` past it). What `os.Rename` gives. -/
def renamed (src dst : GoString) : IProp GF :=
  onFs iprop(∃ x : Nat, renameEntF src dst x ∗ osLogLb (x + 1))

/-- **The file at `src` was renamed onto `dst`, durably** (pin e94f33b50, 2026-11-25): the
rename's entry is committed (`osCommitLb` past it: a sync of the directory after the rename), so a
crash's durable tree has it. What `storage.OpenSnapshotBackend` gives, for the member's crash law
(C-I1's `dbCrash` leaves the name's durability to its caller, T7). -/
def renamedDur (src dst : GoString) : IProp GF :=
  onFs iprop(∃ x : Nat, renameEntF src dst x ∗ osCommitLb (x + 1))


/-- **The open database `γ`'s file is at `path`, the name the caller's** (S5, 2026-11-18;
exclusive): the claim on `path`, which names `γ`'s inode. `New` gives it; the caller keeps it while
the database is open, and either joins it with what `Close` gives back (`bPath_join`: the file at
`path` again) or renames another file onto `path` (`os.Rename`), the open database keeping its
inode. Until S5 the claim was in `ownDB`. -/
def bPath (γv : VDB) (path : GoString) : IProp GF :=
  onFs iprop(∃ i : Ino, inoCur γv (1 : Qp).half i ∗ nameAtF path i)

/-- **The closed database `γ`'s file holds `D`** (S5): its inode (`boltIno γ i`) holds a database
with the data `D` (`fileHoldsM`), named or not: what `Close` gives back. -/
def bClosed (γv : VDB) (D : Data) : IProp GF :=
  onFs iprop(∃ i : Ino, inoCur γv (1 : Qp).half.half i ∗ bbolt.fileHoldsM i D)

/-- The right to begin the write transaction: bbolt's whole writer right, unsynced (`boltWr γ 1 false`, R4-A,
2026-12-07: `Open` gives it, `Begin(true)` takes it, the writer's `Commit` gives it back; `Begin(true)` still waits
for its lock, the right only says no writer is live; S1 to R4-A: nothing, until S1 an exclusive token). -/
def wrTok (γ : DBNames) : IProp GF := onFs (bbolt.boltWr γ 1 false)
/-- **The write transaction `tx` holds the whole writer right** (persistent; R4-A): `Begin(true)` at `wrTok`'s
share `1` gives it (`txWr tx γ 1`), and with it `Commit`'s share comes back whole (`txWr_agree`). -/
def wTxWr (tx : Loc) (γ : DBNames) : IProp GF := onFs (bbolt.txWr tx γ 1)
/-- `db` is the database `γ` (persistent). -/
def isDB (db : Loc) (γ : DBNames) : IProp GF := onFs (bbolt.isBolt db γ)
/-- The transaction `tx` of `γ` is live, with the view `T`, at fraction `q`. -/
def txLive (tx : Loc) (γ : DBNames) (q : Qp) (T : bbolt.TxView) : IProp GF :=
  onFs (bbolt.boltTx tx γ q T)
/-- The slice `s` holds `b` while `tx` is live (persistent). -/
def txBytes (tx : Loc) (γ : DBNames) (s : GoSlice) (b : GoString) : IProp GF :=
  onFs (bbolt.txBytes tx γ s b)
/-- The write transaction's view: begun at `D`, contents `S`, generations `G`. -/
def wView (D S : Data) (G : GoString → Nat) : bbolt.TxView :=
  { rw := true, base := D, cur := S, gen := G }
proj_simps wView
theorem wView_setBkt (D S : Data) (G : GoString → Nat) (n : GoString) (m : BktData) :
    (wView D S G).setBkt n m = wView D (S.insert n m) G := rfl
theorem wView_dropBkt (D S : Data) (G : GoString → Nat) (n : GoString) :
    (wView D S G).dropBkt n = wView D (S.delete n) (fun x => if x = n then G n + 1 else G x) := rfl
theorem wView_wr (D : Data) : bbolt.TxView.wr D = wView D D (fun _ => 0) := rfl
/-- The write transaction, begun at `D`, contents `S`, generations `G`. -/
def ownWTxG (tx : Loc) (γ : DBNames) (D S : Data) (G : GoString → Nat) : IProp GF :=
  txLive tx γ 1 (wView D S G)
/-- `b` is `tx`'s handle of the bucket `n` at generation `g` (persistent). -/
def wBkt (tx : Loc) (γ : DBNames) (b : Loc) (n : GoString) (g : Nat) : IProp GF :=
  onFs (bbolt.boltBkt tx γ b n g)
/-- A cursor of `tx`, made at the view `T`, over `es`, at `pos`. -/
def ownCur (tx : Loc) (γ : DBNames) (c : Loc) (T : bbolt.TxView) (es : List Ent)
    (pos : Option Nat) : IProp GF :=
  onFs (bbolt.boltCur tx γ c T es pos)
/-- `tx` was committed or rolled back (persistent). -/
def txDone (tx : Loc) : IProp GF := onFs (bbolt.txDone tx)
/-- `tx` is a transaction of the database `db` named `γ` (persistent). -/
def txDB (tx : Loc) (γ : DBNames) (db : Loc) : IProp GF := onFs (bbolt.txDB tx γ db)
/-- **The database file at `path` holds `D`** (S3e: until then an axiom): `fileHoldsF` at the
program's instances. What `bolt.Open` reads, and what `DB.Close` gives back. -/
def fileHolds (path : GoString) (D : Data) : IProp GF := onFs (fileHoldsF path D)

/-- (2026-11-04, R2b-3c, the user's approval) **The open database `db`, named `γ`, is the file at
`path`** (persistent): `Open_kv` gives it, `DB.Close_kv` gives the file back (`fileHolds path D`).
(S3e: until then an axiom, without `γ`.) The database's names record its path (`dbNs`); the claim
on the name is the caller's (`bPath`, S5; until then in `ownDB`'s `dbRestF`). -/
def dbFile (_db : Loc) (γ : VDB) (path : GoString) : IProp GF := iprop(⌜γ.ns = dbNs path⌝)
@[instance] theorem dbFile_persistent (db : Loc) (γ : VDB) (path : GoString) :
    Persistent (dbFile (GF := GF) db γ path) := by
  unfold dbFile; infer_instance
@[instance] theorem dbFile_timeless (db : Loc) (γ : VDB) (path : GoString) :
    Timeless (dbFile (GF := GF) db γ path) := by
  unfold dbFile; infer_instance

/-- **A closed database's file, at the name the caller kept, is the file at that name** (S5):
the inodes agree (`bbolt.boltIno_agree`). -/
theorem bPath_join (γ : VDB) (path : GoString) (D : Data) :
    bPath (GF := GF) γ path ∗ bClosed γ D ⊢ fileHolds path D := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [bPath, onFs_none hfs]
    iintro ⟨H, -⟩; iexfalso; iexact H
  · simp only [bPath, bClosed, fileHolds, onFs_some hfs]
    iintro ⟨⟨%i, Hi, Hn⟩, ⟨%i', Hi', Hf⟩⟩
    ihave %he := inoCur_agree γ _ _ i i' $$ [$Hi $Hi']
    subst he
    unfold nameAtF fileHoldsF
    icases Hn with ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hnm⟩
    obtain ⟨hp, hb, hi, hf⟩ := hp
    iexists R, d, b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hnm
    isplitr
    · ipureintro; exact ⟨hp, hb, hf⟩
    unfold bbolt.nameHolds
    ileft
    iexists i
    iframe Hf
    ipureintro; exact hi

/-- A file at `path` holding `D` is the file `path` holds (`fileHolds`). -/
theorem fileAt_fileHolds (path : GoString) (D : Data) :
    fileAt (GF := GF) path D ⊢ fileHolds path D := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [fileAt, onFs_none hfs]
    iintro H; iexfalso; iexact H
  · simp only [fileAt, fileHolds, onFs_some hfs]
    unfold fileAtF nameAtF fileHoldsF
    iintro ⟨%i, ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hnm⟩, Hf⟩
    obtain ⟨hp, hb, hi, hf⟩ := hp
    iexists R, d, b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hnm
    isplitr
    · ipureintro; exact ⟨hp, hb, hf⟩
    unfold bbolt.nameHolds
    ileft
    iexists i
    iframe Hf
    ipureintro; exact hi

/-! ## Laws (bbolt's API's) -/

/-- The cases of `theFs` in a law: none (every predicate `False`), or the instances. -/
local macro "fs_law" : tactic =>
  `(tactic| (rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩ <;>
    first
    | simp only [isDB, txLive, txBytes, ownWTxG, wBkt, ownCur, txDone, txDB, wrTok, wTxWr,
        onFs_none hfs]
    | simp only [isDB, txLive, txBytes, ownWTxG, wBkt, ownCur, txDone, txDB, wrTok, wTxWr,
        onFs_some hfs]))

@[instance] theorem isDB_persistent (db : Loc) (γ : DBNames) :
    Persistent (isDB (GF := GF) db γ) := by
  fs_law <;> infer_instance
@[instance] theorem txBytes_persistent (tx : Loc) (γ : DBNames) (s : GoSlice) (b : GoString) :
    Persistent (txBytes (GF := GF) tx γ s b) := by
  fs_law <;> infer_instance
@[instance] theorem wBkt_persistent (tx : Loc) (γ : DBNames) (b : Loc) (n : GoString) (g : Nat) :
    Persistent (wBkt (GF := GF) tx γ b n g) := by
  fs_law <;> infer_instance
@[instance] theorem txDone_persistent (tx : Loc) : Persistent (txDone (GF := GF) tx) := by
  fs_law <;> infer_instance
@[instance] theorem txDB_persistent (tx : Loc) (γ : DBNames) (db : Loc) :
    Persistent (txDB (GF := GF) tx γ db) := by
  fs_law <;> infer_instance
@[instance] theorem wTxWr_persistent (tx : Loc) (γ : DBNames) :
    Persistent (wTxWr (GF := GF) tx γ) := by
  fs_law <;> infer_instance
@[instance] theorem wrTok_timeless (γ : DBNames) : Timeless (wrTok (GF := GF) γ) := by
  fs_law <;> infer_instance
@[instance] theorem wBkt_timeless (tx : Loc) (γ : DBNames) (b : Loc) (n : GoString) (g : Nat) :
    Timeless (wBkt (GF := GF) tx γ b n g) := by
  fs_law <;> infer_instance
@[instance] theorem ownCur_timeless (tx : Loc) (γ : DBNames) (c : Loc) (T : bbolt.TxView)
    (es : List Ent) (pos : Option Nat) : Timeless (ownCur (GF := GF) tx γ c T es pos) := by
  fs_law <;> infer_instance
@[instance] theorem txLive_fractional (tx : Loc) (γ : DBNames) (T : bbolt.TxView) :
    Fractional (fun q => txLive (GF := GF) tx γ q T) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [txLive, onFs_none hfs]
    constructor
    intro _ _
    constructor
    · iintro %H; exact H.elim
    · iintro ⟨%H, -⟩; exact H.elim
  · simp only [txLive, onFs_some hfs]
    exact bbolt.boltTx_fractional tx γ T

/-- **A later transaction is a transaction, given its database** (bbolt's `boltTx_later`: a
transaction holds bbolt's invariants, which are not timeless; the database's give them back). -/
theorem txLive_later (db tx : Loc) (γ : DBNames) (q : Qp) (T : bbolt.TxView) :
    isDB (GF := GF) db γ ⊢ ▷ txLive tx γ q T -∗ ◇ txLive tx γ q T := by
  fs_law
  · iintro %H; exact H.elim
  · exact bbolt.boltTx_later db tx γ q T

/-- Two fractions of one transaction agree on its view. -/
theorem txLive_agree (tx : Loc) (γ : DBNames) (q1 q2 : Qp) (T1 T2 : bbolt.TxView) :
    txLive (GF := GF) tx γ q1 T1 ∗ txLive tx γ q2 T2 ⊢ ⌜T1 = T2⌝ := by
  fs_law
  · iintro ⟨%H, -⟩; exact H.elim
  · exact bbolt.boltTx_agree tx γ q1 q2 T1 T2

/-- What an open database keeps of its file says it was opened at level `0` (B10). -/
theorem dbRestF_lvl [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (γv : VDB) (gd : Gen) :
    dbRestF (GF := GF) γv gd ⊢ dbRestF γv gd ∗ ⌜gd.names.lvl = 0⌝ := by
  unfold dbRestF
  iintro ⟨%i, Hc0, Hi, Hc, %h, Hh, Hs⟩
  isplitl [Hc0 Hi Hc Hh Hs]
  · iexists i
    iframe Hc0 Hi Hc Hh Hs
    try (ipureintro; exact h)
  · ipureintro; exact h

/-- **The batch lock's database, opened** (#92 landing 1), at the instances: bbolt's database `db` at the
names `nm` (`isBolt`, persistent; opened at level `0`, in the virtual name's namespace and level), the half of
the committed data's `boltState`, and the rest, which takes the half back at any data. -/
theorem ownDBN_acc [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (db : Loc) (γv : VDB) (nm : DBNames) (D : Data) :
    ownDBN (GF := GF) db γv nm D ⊢ bbolt.isBolt db nm ∗ ⌜nm.lvl = 0 ∧ nm.ns = γv.ns ∧ nm.lvl = γv.lvl⌝ ∗
      bbolt.boltState nm (1 : Qp).half D ∗
      (∀ D' : Data, bbolt.boltState nm (1 : Qp).half D' -∗ ownDBN db γv nm D') := by
  unfold ownDBN genAt
  simp only [onFs_eq]
  iintro ⟨%gd, Hc, ⟨#He, %hk, #Hb⟩, %hg, Hs, Hr⟩
  obtain ⟨hg1, hg2⟩ := hg
  subst hg1 hg2
  icases dbRestF_lvl γv gd $$ Hr with ⟨Hr, %hl⟩
  iframe Hb Hs
  isplitr
  · ipureintro; exact ⟨hl, hk.2.1, hk.2.2.1⟩
  iintro %D' Hs'
  iexists gd
  iframe Hc He Hb Hs' Hr
  isplitr
  · ipureintro; exact hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The rest of a read transaction's thread token** (B10, #88, 2026-12-06): bbolt's read
transaction holds a reader slot at its database's level (`levelTok γ.lvl`, `bbolt.DB.Begin.spec`), and
the backend opens its database at level `0` (`dbRestF`), so of the caller's `threadTok`
(`threadTok_level0`) the levels from `1` are left over; the backend keeps them with the read
transaction (in its interval's `wgBody`, or a snapshot's `snapAt`) and gives them back with
`Rollback`'s `levelTok 0`, a whole `threadTok` again (`rdRest_join`). -/
def rdRest (γ : DBNames) : IProp GF := iprop(threadTokFrom 1 ∗ ⌜γ.lvl = 0⌝)

instance rdRest_timeless (γ : DBNames) : Timeless (rdRest (GF := GF) γ) := by
  unfold rdRest; infer_instance

/-- The rest of a read transaction's thread token says its database is at level `0`. -/
theorem rdRest_lvl (γ : DBNames) : rdRest (GF := GF) γ ⊢ rdRest γ ∗ ⌜γ.lvl = 0⌝ := by
  unfold rdRest
  iintro ⟨H, %h⟩
  iframe H
  try (ipureintro; first | exact ⟨h, h⟩ | exact h)

/-- A thread token is a reader slot at a level-`0` database's level and the rest (`rdRest`). -/
theorem rdRest_split (γ : DBNames) (h : γ.lvl = 0) :
    threadTok (GF := GF) ⊢ levelTok γ.lvl ∗ rdRest γ := by
  iintro Ht
  icases threadTok_level0.1 $$ Ht with ⟨H0, H1⟩
  unfold rdRest
  rw [h]
  iframe H0 H1
  try (ipureintro; rfl)

/-- `rdRest_split` backwards. -/
theorem rdRest_join (γ : DBNames) :
    levelTok (GF := GF) γ.lvl ∗ rdRest γ ⊢ threadTok := by
  unfold rdRest
  iintro ⟨H0, H1, %h⟩
  rw [h]
  iapply threadTok_level0.2
  iframe H0 H1

/-- **Each bucket of a read transaction's snapshot holds fewer than `2 ^ 61` entries** (bbolt's
`boltTx_size`: a snapshot is read from the memory map of the database file, whose size `fileHolds`
bounds; until S1 the axiom `rtxSnap_size`). -/
theorem txLive_size (tx : Loc) (γ : DBNames) (q : Qp) (D : Data) :
    txLive (GF := GF) tx γ q (bbolt.TxView.ro D) ⊢
      ⌜∀ (n : GoString) (m : BktData), D.lookup n = some m → m.size < 2 ^ 61⌝ := by
  fs_law
  · iintro %H; exact H.elim
  · exact bbolt.boltTx_size tx γ q D

/-- A transaction's slice is read while the transaction is live. -/
theorem txBytes_acc (tx : Loc) (γ : DBNames) (s : GoSlice) (b : GoString) (q : Qp)
    (T : bbolt.TxView) :
    txBytes (GF := GF) tx γ s b ∗ txLive tx γ q T ⊢
      ∃ dq : DFrac, s ↦*{dq} b ∗ (s ↦*{dq} b -∗ txLive tx γ q T) := by
  fs_law
  · iintro ⟨%H, -⟩; exact H.elim
  · exact bbolt.txBytes_acc tx γ q T s b

/-- A live transaction is a non-nil `*Tx` (`DB.Begin` returns one with a nil error; the
backend's `t.tx != nil` and `readTx.tx != nil` checks rely on it). -/
theorem txLive_nonnull (tx : Loc) (γ : DBNames) (q : Qp) (T : bbolt.TxView) :
    txLive (GF := GF) tx γ q T ⊢ ⌜tx ≠ Loc.null⌝ := by
  fs_law
  · iintro %H; exact H.elim
  · exact bbolt.boltTx_nonnull tx γ q T

/-- The write transaction owns its bucket handles' `FillPercent` field (of every handle it gave
out, current or not), written back with any value but a NaN (bbolt's `boltTx_fill`; until S1 an
axiom taking any value, which `examples/axiomcx/bboltnan` refuted). -/
theorem ownWTxG_fill (tx b : Loc) (γ : DBNames) (D S : Data) (G : GoString → Nat) (n : GoString)
    (g : Nat) :
    ownWTxG (GF := GF) tx γ D S G ∗ wBkt tx γ b n g ⊢
      ∃ f : w64, structFieldRef go_etcd_io.bbolt.Bucket go!"FillPercent" b ↦ f ∗
        (∀ f' : w64, ⌜¬ bbolt.float64IsNaN f'⌝ -∗
          structFieldRef go_etcd_io.bbolt.Bucket go!"FillPercent" b ↦ f' -∗
          ownWTxG tx γ D S G) := by
  fs_law
  · iintro ⟨%H, -⟩; exact H.elim
  · exact bbolt.boltTx_fill tx b γ _ n g rfl

/-- The write transaction, its buckets at some generations: what `Begin` gives and `Commit`
takes, and what the backend holds between operations. -/
abbrev ownWTx (tx : Loc) (γ : DBNames) (D S : Data) : IProp GF :=
  iprop(∃ G : GoString → Nat, ownWTxG tx γ D S G ∗ wTxWr tx γ)

/-- **The writer's share back whole** (R4-A): the write transaction held the whole writer right (`txWr tx γ 1`,
`wTxWr`), so the share its `Commit`/`Rollback` gives back is all of it (`txWr_agree`): `wrTok` again. -/
theorem boltWr_back [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : DBNames) :
    bbolt.txWr (GF := GF) tx γ 1 ⊢ (∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) -∗ bbolt.boltWr γ 1 false := by
  iintro #H1 ⟨%q, #Hq, Hb⟩
  ihave %Heq := bbolt.txWr_agree tx γ 1 q $$ [$H1 $Hq]
  subst Heq
  iexact Hb

/-- The write transaction is live (at its view). -/
theorem ownWTx_live (tx : Loc) (γ : DBNames) (D S : Data) :
    ownWTx (GF := GF) tx γ D S ⊢
      ∃ T, txLive tx γ 1 T ∗ (txLive tx γ 1 T -∗ ownWTx tx γ D S) := by
  unfold ownWTx ownWTxG
  iintro ⟨%G, H, #Hw⟩
  iexists (wView D S G)
  isplitl [H]
  · iexact H
  iintro H
  iexists G
  iframe H Hw

/-- What a cursor move to the `i`-th entry returns: its key (never nil: bbolt's keys are not
empty) and value, valid while `tx` is live; nil and nil past the end. -/
def curAt (tx : Loc) (γ : DBNames) (es : List Ent) (i : Nat) (k v : GoSlice) : IProp GF :=
  match es[i]? with
  | some e => iprop(⌜k ≠ slice.nil⌝ ∗ txBytes tx γ k e.1 ∗ txBytes tx γ v e.2)
  | none => iprop(⌜k = slice.nil ∧ v = slice.nil⌝)

instance curAt_persistent (tx : Loc) (γ : DBNames) (es : List Ent) (i : Nat) (k v : GoSlice) :
    Persistent (curAt (GF := GF) tx γ es i k v) := by
  unfold curAt; split <;> infer_instance

/-- The backend's `curAt` is bbolt's, at the instances. -/
theorem curAt_eq [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
 [FsNoErrAll] (tx : Loc) (γ : DBNames)
    (es : List Ent) (i : Nat) (k v : GoSlice) :
    curAt (GF := GF) tx γ es i k v = bbolt.curAt tx γ es i k v := by
  unfold curAt bbolt.curAt txBytes
  simp only [onFs_eq]
  rfl

/-- An unfired read update over the whole committed data, fired by the caller itself: the data
back (what `Begin(false)`'s error case gives back of `boltState_read_au`). -/
theorem boltState_au_back [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (γ : DBNames)
    (D : Data) :
    (AU <{ ∃∃ (q : Qp) (D' : bbolt.Data), bbolt.boltState (GF := GF) γ q D' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltState γ q D', COMM bbolt.boltState γ 1 D ∗ ⌜D' = D⌝ }>) ⊢
    |={⊤}=> bbolt.boltState γ 1 D := by
  iintro Hau
  ihave Hau := atomic_update_mask_weaken (Eo2 := ⊤) (fun _ _ => CoPset.mem_full) $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%q, %D', Hx, Hucl⟩
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  imod Hcommit $$ Hx with ⟨Hs, -⟩
  imodintro
  iexact Hs

/-- The whole committed data's `boltState` as two halves, both ways (backend-snapshot B1: `ownDB`'s and
the commit invariant's). -/
theorem boltState_halves [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (γ : DBNames) (D : Data) :
    bbolt.boltState (GF := GF) γ 1 D ⊣⊢
      bbolt.boltState γ (1 : Qp).half D ∗ bbolt.boltState γ (1 : Qp).half D := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact (bbolt.boltState_fractional γ D).fractional _ _

/-- **A read update from a share `q` of the committed data** (backend-snapshot B1: the batch lock
holds half of `boltState`): bbolt's `boltState_read_au` at any share, the share back at the commit. -/
theorem boltState_read_au_q [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (γ : DBNames) (q : Qp)
    (D : Data) :
    bbolt.boltState (GF := GF) γ q D ⊢
      AU <{ ∃∃ (q' : Qp) (D' : bbolt.Data), bbolt.boltState γ q' D' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltState γ q' D', COMM bbolt.boltState γ q D ∗ ⌜D' = D⌝ }> := by
  iintro H
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists q, D
  iframe H
  isplit
  · iintro H; imod Hcl with -; imodintro; iexact H
  · iintro H; imod Hcl with -; imodintro; iframe H; ipureintro; rfl

/-- `boltState_au_back` at a share `q` (`boltState_read_au_q`'s update, unfired). -/
theorem boltState_au_back_q [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (γ : DBNames) (q : Qp)
    (D : Data) :
    (AU <{ ∃∃ (q' : Qp) (D' : bbolt.Data), bbolt.boltState (GF := GF) γ q' D' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltState γ q' D', COMM bbolt.boltState γ q D ∗ ⌜D' = D⌝ }>) ⊢
    |={⊤}=> bbolt.boltState γ q D := by
  iintro Hau
  ihave Hau := atomic_update_mask_weaken (Eo2 := ⊤) (fun _ _ => CoPset.mem_full) $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%q', %D', Hx, Hucl⟩
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  imod Hcommit $$ Hx with ⟨Hs, -⟩
  imodintro
  iexact Hs

/-- `boltState_au_back_q` for the versioned read update (B9: the update `DB.Begin` gives back on an
error is over `boltStateV`, `bbolt.readAU_of_unversioned` of `boltState_read_au_q`'s). -/
theorem boltStateV_au_back_q [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (γ : DBNames) (q : Qp)
    (D : Data) :
    (AU <{ ∃∃ (q' : Qp) (D' : bbolt.Data) (ν : Nat), bbolt.boltStateV (GF := GF) γ q' D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltStateV γ q' D' ν, COMM bbolt.boltState γ q D ∗ ⌜D' = D⌝ }>) ⊢
    |={⊤}=> bbolt.boltState γ q D := by
  iintro Hau
  ihave Hau := atomic_update_mask_weaken (Eo2 := ⊤) (fun _ _ => CoPset.mem_full) $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%q', %D', %ν, Hx, Hucl⟩
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  imod Hcommit $$ Hx with ⟨Hs, -⟩
  imodintro
  iexact Hs

end preds

end backend
end EtcdGrove
end Perennial
