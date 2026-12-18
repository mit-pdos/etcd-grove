/- Lean-first (no Rocq counterpart).

# C-I1: bbolt's file after a power loss, at the backend's interface

The crash record `dbCrashKeep γ i0 Dl Dn` of the open database `γ` (its file the inode `i0`, its committed
data `Dn`, the data `Dl` its file falls back to if the commit that made `Dn` did not reach the disk) and
the hole `dbCrashHole` it leaves while its half is lent to `Tx.Commit`'s update, defined as bbolt's
sealed crash record (`Spec/go_etcd_io/bbolt/ApiCrash.lean`: `boltCrashRec`, `boltCrashHole`) under
`onFs`. **Proved** (bbolt's crash proof over the file extension): the six laws `dbCrashKeep_new` (a
record from a fresh write transaction, under `dbOpts`), `_take`, `_putSame`, `_putStep` (the half lent
for one update and put back at the same or the next version), `_close`, and `dbCrash` (after a power
loss, the inode holds `Dl` or `Dn`, every byte durable and its crash bookkeeping settled:
`bbolt.fileHoldsMDurC`, what the crash-mode `Open` takes); also, now in bbolt's API, `bbolt.fileHoldsMDurC_crash` (a settled file
not yet taken, settled again at the new generation).

**The one remaining premise**: `BoltCrashDb` (C★, 2026-11-29; `dbCrash`'s `hQ`, the first conjunct of the run's crash
premise `etcdCQ`; `Spec/go_etcd_io/bbolt/CrashAssumption.lean`: for the files the crash's tree names `db`, a torn meta page
that validates is one change's, FNV-64a collision aside; `dbCrash`'s file is named `db`, `hN`), never vacuous at a
crash (`boltCrashDb_exists`). `dbOpts` comes from the axiom `storage.OpenBackend` (`DbOpts.lean`). A record
exists only for a database past `Open` (`issues/bbolt-init-not-crash-safe.md`).

**Evidence.** Reviews: `notes/axiom-review/c-i1-bbolt-crash.md`, `c-i1-takeput.md`, `c-i1-nopath.md`,
`c-i1-monotone.md`, `c-i1-swap.md` (with `#print axioms`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DbOpts
public import Spec.go_etcd_io.bbolt.ApiCrash
public import Spec.go_etcd_io.bbolt.CrashAssumption
public import GooseLang.Ext.Fs.CrashTok
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur
public import GooseLang.Ext.Fs.Tests

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

/-- (C-I1) **The crash premise** (`dbCrash`'s `hQ`): bbolt's `BoltCrashWhole`
(`Spec/go_etcd_io/bbolt/CrashAssumption.lean`, which states it and its evidence; one definition). The
checksum bytes are as of a change no later than the fields' (review `notes/axiom-review/c-i1-monotone.md`). -/
abbrev BoltCrashWhole (I : Fs.Ino → Prop) (st st' : Fs.OsState) : Prop :=
  bbolt.BoltCrashWhole I st st'

/-- **`BoltCrashWhole` is never vacuous at a crash** (`bbolt.boltCrashWhole_exists`). -/
theorem boltCrashWhole_exists (I : Fs.Ino → Prop) {st st' : Fs.OsState} (hok : Fs.Tests.CacheOk st)
    (hc : Fs.MachineCrash st st') : ∃ st'', Fs.OsCrash st st'' ∧ BoltCrashWhole I st st'' :=
  bbolt.boltCrashWhole_exists I hok hc

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors}

/-- (C-I1) **The crash record of the open database `γ`, whose file is the inode `i0`** (exclusive): its
committed data `Dn` (with the commit invariant's half) and the data `Dl` its file falls back to; it claims
no name (`notes/axiom-review/c-i1-nopath.md`). bbolt's `boltCrashRec` at the program's file-extension
instances. -/
def dbCrashKeepR [hG : HeapGS hlc GF] [sem : go.Semantics] (γ : DBNames) (i0 : Fs.Ino) (Dl Dn : Data) : IProp GF :=
  onFs (GF := GF) iprop(bbolt.boltCrashRec γ i0 Dl Dn)

/-- (#92 landing 1) **The crash record of the backend's database `γv`'s current generation** (the commit
invariant's, in crash mode, in place of `dbHalf`): the commit invariant's half of `genCur`, the record
(`dbCrashKeepR`) at the generation's names, and that the generation's file is the record's inode `i0`
(`boltIno`, persistent: `Close` hands bbolt's `DB.Close` the record at the inode the database keeps). -/
def dbCrashKeep [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (i0 : Fs.Ino) (Dl Dn : Data) : IProp GF :=
  iprop(∃ gd : Gen, genCur γv (1 : Qp).half (some gd) ∗ ⌜gd.names.ns = γv.ns⌝ ∗
    onFs (GF := GF) iprop(bbolt.boltCrashRec gd.names i0 Dl Dn) ∗ onFs (GF := GF) iprop(bbolt.boltIno gd.names i0))

/-- (#92 landing 1) The record of the current generation is a record at its names. -/
theorem dbCrashKeep_R [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (i0 : Fs.Ino) (Dl Dn : Data) :
    dbCrashKeep (GF := GF) γv i0 Dl Dn ⊢ ∃ γ : DBNames, dbCrashKeepR γ i0 Dl Dn ∗ ⌜γ.ns = γv.ns⌝ := by
  unfold dbCrashKeep dbCrashKeepR
  iintro ⟨%gd, -, %h, H, -⟩
  iexists gd.names
  iframe H
  ipureintro; exact h

/-- (#92 landing 1) A record at the names of the current generation, with the commit invariant's half of
`genCur`, is the current generation's record. -/
theorem dbCrashKeep_of_R [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (gd : Gen) (i0 : Fs.Ino) (Dl Dn : Data) :
    genCur (GF := GF) γv (1 : Qp).half (some gd) ∗ ⌜gd.names.ns = γv.ns⌝ ∗ dbCrashKeepR gd.names i0 Dl Dn ∗
      onFs (GF := GF) iprop(bbolt.boltIno gd.names i0) ⊢
      dbCrashKeep γv i0 Dl Dn := by
  unfold dbCrashKeep dbCrashKeepR
  iintro ⟨Hc, %h, H, Hi⟩
  iexists gd
  iframe Hc H Hi
  ipureintro; exact h

/-- (#92 landing 2b-3 stage 2, amendment 1) **The crash record of the generation `gd`, without its share of the
current generation** (`dbCrashKeep` at `gd`, its `genCur` half taken out): what the commit invariant's swapping case
keeps (`cmtSwapL`), where the current generation is `none`. (#92 landing 2b-3 stage 3a, ledger) Without the record's
`boltIno`: the reopened record (crash `Open`'s commit point) comes before `Open` returns it; the swap's laws agree the
file by `inoCur`'s quarters, and `dbCrashKeep_join` takes the joiner's `boltIno`. -/
def dbSwapRec [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (gd : Gen) (i0 : Fs.Ino) (Dl Dn : Data) :
    IProp GF :=
  iprop(⌜gd.names.ns = γv.ns⌝ ∗ onFs (GF := GF) iprop(bbolt.boltCrashRec gd.names i0 Dl Dn))

/-- `dbSwapRec` reads only the generation's bbolt names. -/
theorem dbSwapRec_names [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (gd gd' : Gen) (i0 : Fs.Ino)
    (Dl Dn : Data) (h : gd.names = gd'.names) :
    dbSwapRec (GF := GF) γv gd i0 Dl Dn ⊢ dbSwapRec γv gd' i0 Dl Dn := by
  unfold dbSwapRec
  rw [h]

/-- The record split: its generation's half of `genCur`, and the record at the generation. -/
theorem dbCrashKeep_split [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (i0 : Fs.Ino) (Dl Dn : Data) :
    dbCrashKeep (GF := GF) γv i0 Dl Dn ⊢ ∃ gd : Gen, genCur γv (1 : Qp).half (some gd) ∗ dbSwapRec γv gd i0 Dl Dn := by
  unfold dbCrashKeep dbSwapRec
  iintro ⟨%gd, Hc, %h, H, -⟩
  iexists gd
  iframe Hc H
  ipureintro; exact h

/-- The record joined: the generation's half of `genCur`, the record at it and the generation's file. -/
theorem dbCrashKeep_join [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (gd : Gen) (i0 : Fs.Ino) (Dl Dn : Data) :
    genCur (GF := GF) γv (1 : Qp).half (some gd) ∗ dbSwapRec γv gd i0 Dl Dn ∗
      onFs (GF := GF) iprop(bbolt.boltIno gd.names i0) ⊢ dbCrashKeep γv i0 Dl Dn := by
  unfold dbCrashKeep dbSwapRec
  iintro ⟨Hc, ⟨%h, H⟩, Hi⟩
  iexists gd
  iframe Hc H Hi
  ipureintro; exact h

/-- The record at a generation is a record at its bbolt names (`dbCrashKeep_R`'s form). -/
theorem dbSwapRec_R [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (gd : Gen) (i0 : Fs.Ino) (Dl Dn : Data) :
    dbSwapRec (GF := GF) γv gd i0 Dl Dn ⊢ ∃ γ : DBNames, dbCrashKeepR γ i0 Dl Dn ∗ ⌜γ.ns = γv.ns⌝ := by
  unfold dbSwapRec dbCrashKeepR
  iintro ⟨%h, H⟩
  iexists gd.names
  iframe H
  ipureintro; exact h

/-- (#92 landing 2b-3 stage 2) **A crash record of some database of `γv`** (in bbolt's names: `dbCrashKeep_R`'s form):
what a crash handler takes out of the commit invariant, whose swapping case keeps the record without the current
generation's share (`dbSwapRec`). -/
def dbCrashKeepA [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (i0 : Fs.Ino) (Dl Dn : Data) : IProp GF :=
  iprop(∃ γ : DBNames, dbCrashKeepR γ i0 Dl Dn ∗ ⌜γ.ns = γv.ns⌝)

theorem dbCrashKeep_A [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (i0 : Fs.Ino) (Dl Dn : Data) :
    dbCrashKeep (GF := GF) γv i0 Dl Dn ⊢ dbCrashKeepA γv i0 Dl Dn := by
  unfold dbCrashKeepA
  exact dbCrashKeep_R γv i0 Dl Dn

theorem dbCrashKeepA_of [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (i0 : Fs.Ino) (Dl Dn : Data) :
    (∃ γ : DBNames, dbCrashKeepR (GF := GF) γ i0 Dl Dn ∗ ⌜γ.ns = γv.ns⌝) ⊢ dbCrashKeepA γv i0 Dl Dn := by
  unfold dbCrashKeepA; exact .rfl

theorem dbCrashKeepA_R [hG : HeapGS hlc GF] [sem : go.Semantics] (γv : VDB) (i0 : Fs.Ino) (Dl Dn : Data) :
    dbCrashKeepA (GF := GF) γv i0 Dl Dn ⊢ ∃ γ : DBNames, dbCrashKeepR γ i0 Dl Dn ∗ ⌜γ.ns = γv.ns⌝ := by
  unfold dbCrashKeepA; exact .rfl

/-- (K-20) **The closed crash-mode database's file `i0`, durable at `D`** (bbolt's `fileHoldsMDurC`, what the
crash-mode `DB.Close` leaves, W5) at the program's file-extension instances: the commit invariant's stopped side
keeps it after `Close` (`cmtBodyK`), so that a crash after `Close` finds it there. -/
def dbFileDurC [hG : HeapGS hlc GF] [sem : go.Semantics] (i0 : Fs.Ino) (D : Data) : IProp GF :=
  onFs (GF := GF) iprop(bbolt.fileHoldsMDurC i0 D)

instance dbFileDurC_timeless [hG : HeapGS hlc GF] [sem : go.Semantics] (i0 : Fs.Ino) (D : Data) :
    Timeless (dbFileDurC (GF := GF) i0 D) := by
  unfold dbFileDurC
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]; infer_instance
  · simp only [onFs_some hfs]; infer_instance

/-- (#92 landing 2b-3 stage 3a, ledger) **The file `i0` as a crash leaves a closed crash-mode database**: durable at
`D` (`dbFileDurC`), or at `D = ∅` partly initialized (bbolt's `fileHoldsMDurCI`, what the crash-mode `Open` takes and
hands back on an abort of its update): the swapping case's closed arm (`cmtSwapL`), lent to the reopen. -/
def dbFileDurCI [hG : HeapGS hlc GF] [sem : go.Semantics] (i0 : Fs.Ino) (D : Data) : IProp GF :=
  onFs (GF := GF) iprop(bbolt.fileHoldsMDurCI i0 D)

instance dbFileDurCI_timeless [hG : HeapGS hlc GF] [sem : go.Semantics] (i0 : Fs.Ino) (D : Data) :
    Timeless (dbFileDurCI (GF := GF) i0 D) := by
  unfold dbFileDurCI
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]; infer_instance
  · simp only [onFs_some hfs]; infer_instance

/-- The durable file is a crash-left one. -/
theorem dbFileDurC_CI [hG : HeapGS hlc GF] [sem : go.Semantics] (i0 : Fs.Ino) (D : Data) :
    dbFileDurC (GF := GF) i0 D ⊢ dbFileDurCI i0 D := by
  unfold dbFileDurC dbFileDurCI
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]; exact .rfl
  · simp only [onFs_some hfs]
    iintro H
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact H

/-- (C-I1) **The record with its half lent at version `ν`** (`dbCrashKeep_take`), for one update of
`Tx.Commit`: bbolt's `boltCrashHole`. -/
def dbCrashHole [hG : HeapGS hlc GF] [sem : go.Semantics] (γ : DBNames) (i0 : Fs.Ino) (Dl Dn : Data) (ν : Nat) :
    IProp GF :=
  onFs (GF := GF) iprop(bbolt.boltCrashHole γ i0 Dl Dn ν ∗ bbolt.boltIno γ i0)

end preds

section laws
attribute [local instance] GooseGlobalGS.gooseInvGS
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors}

/-- (C-I1) **The half lent for `Tx.Commit`'s update**: the half at its version `ν`, and the hole that
remembers `ν`. -/
theorem dbCrashKeep_take [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γv : VDB)
    (i0 : Fs.Ino) (Dl Dn : Data) :
    dbCrashKeep (GF := GF) γv i0 Dl Dn ⊢ ∃ ν nm, dbHalfVN γv nm Dn ν ∗ dbCrashHole nm i0 Dl Dn ν := by
  unfold dbCrashKeep dbCrashHole dbHalfVN
  rcases hfs : theFs GF with _ | c
  · simp only [onFs_none hfs]
    iintro ⟨%gd, -, -, H, -⟩
    iexfalso; iexact H
  · simp only [onFs_some hfs]
    letI := c.S; letI := c.ok; letI := c.has
    iintro ⟨%gd, Hc, %hns, H, #Hi⟩
    icases bbolt.boltCrashRec_take gd.names i0 Dl Dn $$ H with ⟨%ν, Hh, Hho⟩
    iexists ν, gd.names
    iframe Hho Hi
    iexists gd
    iframe Hc Hh
    ipureintro; exact ⟨rfl, hns⟩

/-- (C-I1) **The half back unchanged** (the update aborted): the same version, so no commit took
place. -/
theorem dbCrashKeep_putSame [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γv : VDB) (nm : DBNames)
    (i0 : Fs.Ino) (Dl Dn : Data) (ν : Nat) :
    dbCrashHole (GF := GF) nm i0 Dl Dn ν ∗ dbHalfVN γv nm Dn ν ⊢ dbCrashKeep γv i0 Dl Dn := by
  unfold dbCrashKeep dbCrashHole dbHalfVN
  rcases hfs : theFs GF with _ | c
  · simp only [onFs_none hfs]
    iintro ⟨H, -⟩
    iexfalso; iexact H
  · simp only [onFs_some hfs]
    letI := c.S; letI := c.ok; letI := c.has
    iintro ⟨⟨Hho, #Hi⟩, %gd, Hc, %h, Hh⟩
    obtain ⟨h1, h2⟩ := h
    subst h1
    iexists gd
    iframe Hc Hi
    isplitr
    · ipureintro; exact h2
    iapply bbolt.boltCrashRec_putSame gd.names i0 Dl Dn ν $$ [$Hho $Hh]

open Classical in
/-- (C-I1) **The half back after one commit** (`Tx.Commit.spec`'s update giving the data `S` at version
`ν + 1`): exactly one commit took place, from `Dn`; the fallback becomes `Dn` (or stays `Dl` when the
commit kept the data). -/
theorem dbCrashKeep_putStep [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γv : VDB) (nm : DBNames)
    (i0 : Fs.Ino) (Dl Dn S : Data) (ν : Nat) :
    dbCrashHole (GF := GF) nm i0 Dl Dn ν ∗ dbHalfVN γv nm S (ν + 1) ⊢
      dbCrashKeep γv i0 (if S = Dn then Dl else Dn) S := by
  unfold dbCrashKeep dbCrashHole dbHalfVN
  rcases hfs : theFs GF with _ | c
  · simp only [onFs_none hfs]
    iintro ⟨H, -⟩
    iexfalso; iexact H
  · simp only [onFs_some hfs]
    letI := c.S; letI := c.ok; letI := c.has
    iintro ⟨⟨Hho, #Hi⟩, %gd, Hc, %h, Hh⟩
    obtain ⟨h1, h2⟩ := h
    subst h1
    iexists gd
    iframe Hc Hi
    isplitr
    · ipureintro; exact h2
    iapply bbolt.boltCrashRec_putStep gd.names i0 Dl Dn S ν $$ [$Hho $Hh]

/-- (C-I1) **A crash record from a fresh write transaction**: with the database opened syncing
(`dbOpts`), its file the inode `i0` (`boltIno`), the commit invariant's half at the committed data `D`
and a live write transaction begun at `D`, the record at `(D, D)` (crash mode is on for every database
`Open` accepts, `bbolt.crashMode_on`; the writer carries the committed version's `synced` fact). -/
theorem dbCrashKeep_new [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γv : VDB) (γ : DBNames)
    (i0 : Fs.Ino) (D : Data) (tx : Loc) :
    ⊢ dbOpts (hlc := HasLC.hasLC) (GF := GF) γ -∗ onFs (GF := GF) iprop(bbolt.boltIno γ i0) -∗
      dbHalfN γv γ D -∗ txLive tx γ 1 (bbolt.TxView.wr D) ==∗
      dbCrashKeep γv i0 D D ∗ txLive tx γ 1 (bbolt.TxView.wr D) := by
  unfold dbOpts dbOptsRaw dbHalfN dbCrashKeep txLive
  rcases hfs : theFs GF with _ | c
  · simp only [onFs_none hfs]
    iintro #H
    iexfalso; iexact H
  · simp only [onFs_some hfs]
    letI := c.S; letI := c.ok; letI := c.has
    obtain ⟨Sio, hino, hpath, hs1, hs2⟩ := c.ne.ok
    have hfs' : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath
    iintro #Hsy #Hino ⟨%gd, Hc, %h, Hh⟩ Ht
    obtain ⟨h1, h2⟩ := h
    subst h1
    icases bbolt.boltCrashRec_new hfs' gd.names i0 D tx $$ [Hh Ht] with ⟨Hr, Ht⟩
    · iframe; iframe #
    imodintro
    iframe Ht
    iexists gd
    iframe Hc Hr Hino
    ipureintro; exact h2

/-- The record's half. -/
theorem dbCrashKeep_dbHalf [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γv : VDB)
    (i0 : Fs.Ino) (Dl Dn : Data) : dbCrashKeep (GF := GF) γv i0 Dl Dn ⊢ dbHalf γv Dn := by
  unfold dbCrashKeep dbHalf dbHalfN
  iintro ⟨%gd, Hc, %h, H, -⟩
  iexists gd.names, gd
  iframe Hc
  isplitr
  · ipureintro; exact ⟨rfl, h⟩
  unfold onFs
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    iapply bbolt.boltCrashRec_close gd.names i0 Dl Dn $$ H
  · iexact H

/-- (C-I1) **The record closed**, holding a live write transaction begun at the committed `Dn`: the
half back (to close the database), and the transaction. -/
theorem dbCrashKeep_close [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γv : VDB) (γ : DBNames)
    (i0 : Fs.Ino) (Dl Dn S : Data) (G : GoString → Nat) (tx : Loc) :
    dbCrashKeep γv i0 Dl Dn ∗ txLive (GF := GF) tx γ 1 (wView Dn S G) ⊢
      dbHalf γv Dn ∗ txLive (GF := GF) tx γ 1 (wView Dn S G) :=
  sep_mono_left (dbCrashKeep_dbHalf γv i0 Dl Dn)

/-- (C-I1) **bbolt's file after a power loss**: under the crash premise `BoltCrashWhole` for the
database's inode `i0`, from the old generation's record `(i0, Dl, Dn)`, its `crashed`, and the file
system's crash rest (with the files `Dx` other crash lemmas took, not `i0`) of a crash whose durable tree
still names `i0` (`Named`): the inode `i0` holds `Dl` or `Dn` at the new generation, whole, with its
txid's receipt, every byte durable, its size settled, no sync cut and its crash sizes known, as the
crash-mode `Open` (`Open.spec` (crash mode)) takes it (`bbolt.fileHoldsMDurC`; `fileHoldsMDurC_dur` gives
`fileHoldsMDur`), or, a crash in `Open`'s `init` (B7), partly initialized at the empty data
(`bbolt.fileHoldsMDurCI`), and the crash rest with
`i0` taken. The mask holds bbolt's crash invariant's namespace (`hE`). From bbolt's
`boltCrashRec_crash`, the record's instances being the program's (`HasExt.sem_eq`). -/
theorem dbCrash {tt : Bool} [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [G : GooseGlobalGS HasLC.hasLC GF]
    (Q : Fs.OsState → Fs.OsState → Prop) (L L' : GooseLocalGS GF)
    [sem : @go.Semantics _ L.goose_go_local_context _] (γ : DBNames)
    (i0 : Fs.Ino) (Dl Dn : Data)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (Dx : List Fs.Ino) (hi : i0 ∉ Dx) (V' : Fs.Hist) (hN : bbolt.DbNamed V'.now i0) (E : CoPset)
    (hE : (↑(bbolt.crashN γ.ns) : CoPset) ⊆ E := by simp) :
    ⊢ dbCrashKeepR (hG := ⟨G, L⟩) γ i0 Dl Dn -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) Dx tt V' ={E}=∗
      ∃ D' : Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, L'⟩) i0 D' ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) (i0 :: Dx) tt V' := by
  unfold dbCrashKeepR onFs
  split
  · rename_i c _
    obtain ⟨cS, cok, chas, -, -, -⟩ := c
    have e : cS = S := chas.sem_eq.symm.trans has.sem_eq
    subst e
    iintro H -
    iapply bbolt.boltCrashRec_crash Q L L' γ i0 Dl Dn hQ Dx hi V' hN E hE $$ H
  · iintro %h; exact h.elim

end laws

-- `fileHoldsMDurC_crash` and `fileHoldsMDurCI_crash` moved to bbolt's API (`Spec/go_etcd_io/bbolt/ApiCrash.lean`,
-- `bbolt.fileHoldsMDurC_crash`, `bbolt.fileHoldsMDurCI_crash`; #88 W3a, 2026-12-06), texts unchanged.

end backend
end EtcdGrove
end Perennial
