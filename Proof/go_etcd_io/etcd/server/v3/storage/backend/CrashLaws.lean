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
`bbolt.fileHoldsMDurC`, what the crash-mode `Open` takes); also `fileHoldsMDurC_crash` (a settled file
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
def dbCrashKeep [hG : HeapGS hlc GF] [sem : go.Semantics] (γ : DBNames) (i0 : Fs.Ino) (Dl Dn : Data) : IProp GF :=
  onFs (GF := GF) iprop(bbolt.boltCrashRec γ i0 Dl Dn)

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

/-- (C-I1) **The record with its half lent at version `ν`** (`dbCrashKeep_take`), for one update of
`Tx.Commit`: bbolt's `boltCrashHole`. -/
def dbCrashHole [hG : HeapGS hlc GF] [sem : go.Semantics] (γ : DBNames) (i0 : Fs.Ino) (Dl Dn : Data) (ν : Nat) :
    IProp GF :=
  onFs (GF := GF) iprop(bbolt.boltCrashHole γ i0 Dl Dn ν)

end preds

section laws
attribute [local instance] GooseGlobalGS.gooseInvGS
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors}

/-- (C-I1) **The half lent for `Tx.Commit`'s update**: the half at its version `ν`, and the hole that
remembers `ν`. -/
theorem dbCrashKeep_take [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γ : DBNames)
    (i0 : Fs.Ino) (Dl Dn : Data) :
    dbCrashKeep (GF := GF) γ i0 Dl Dn ⊢ ∃ ν, dbHalfV γ Dn ν ∗ dbCrashHole γ i0 Dl Dn ν := by
  unfold dbCrashKeep dbCrashHole dbHalfV onFs
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    exact bbolt.boltCrashRec_take γ i0 Dl Dn
  · iintro %h; exact h.elim

/-- (C-I1) **The half back unchanged** (the update aborted): the same version, so no commit took
place. -/
theorem dbCrashKeep_putSame [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γ : DBNames)
    (i0 : Fs.Ino) (Dl Dn : Data) (ν : Nat) :
    dbCrashHole (GF := GF) γ i0 Dl Dn ν ∗ dbHalfV γ Dn ν ⊢ dbCrashKeep γ i0 Dl Dn := by
  unfold dbCrashKeep dbCrashHole dbHalfV onFs
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    exact bbolt.boltCrashRec_putSame γ i0 Dl Dn ν
  · iintro ⟨%h, -⟩; exact h.elim

open Classical in
/-- (C-I1) **The half back after one commit** (`Tx.Commit.spec`'s update giving the data `S` at version
`ν + 1`): exactly one commit took place, from `Dn`; the fallback becomes `Dn` (or stays `Dl` when the
commit kept the data). -/
theorem dbCrashKeep_putStep [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γ : DBNames)
    (i0 : Fs.Ino) (Dl Dn S : Data) (ν : Nat) :
    dbCrashHole (GF := GF) γ i0 Dl Dn ν ∗ dbHalfV γ S (ν + 1) ⊢
      dbCrashKeep γ i0 (if S = Dn then Dl else Dn) S := by
  unfold dbCrashKeep dbCrashHole dbHalfV onFs
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    exact bbolt.boltCrashRec_putStep γ i0 Dl Dn S ν
  · iintro ⟨%h, -⟩; exact h.elim

/-- (C-I1) **A crash record from a fresh write transaction**: with the database opened syncing
(`dbOpts`), its file the inode `i0` (`boltIno`), the commit invariant's half at the committed data `D`
and a live write transaction begun at `D`, the record at `(D, D)` (crash mode is on for every database
`Open` accepts, `bbolt.crashMode_on`; the writer carries the committed version's `synced` fact). -/
theorem dbCrashKeep_new [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γ : DBNames)
    (i0 : Fs.Ino) (D : Data) (tx : Loc) :
    ⊢ dbOpts (hlc := HasLC.hasLC) (GF := GF) γ -∗ onFs (GF := GF) iprop(bbolt.boltIno γ i0) -∗
      dbHalf γ D -∗ txLive tx γ 1 (bbolt.TxView.wr D) ==∗
      dbCrashKeep γ i0 D D ∗ txLive tx γ 1 (bbolt.TxView.wr D) := by
  unfold dbOpts dbOptsRaw dbCrashKeep dbHalf txLive onFs
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    obtain ⟨Sio, hino, hpath, hs1, hs2⟩ := c.ne.ok
    have hfs : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath
    iintro #Hsy #Hino Hh Ht
    imodintro
    iapply bbolt.boltCrashRec_new hfs γ i0 D tx $$ [Hh Ht]
    iframe; iframe #
  · iintro #H
    iexfalso; iexact H

/-- The record's half. -/
theorem dbCrashKeep_dbHalf [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γ : DBNames)
    (i0 : Fs.Ino) (Dl Dn : Data) : dbCrashKeep (GF := GF) γ i0 Dl Dn ⊢ dbHalf γ Dn := by
  unfold dbCrashKeep dbHalf onFs
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    exact bbolt.boltCrashRec_close γ i0 Dl Dn
  · exact .rfl

/-- (C-I1) **The record closed**, holding a live write transaction begun at the committed `Dn`: the
half back (to close the database), and the transaction. -/
theorem dbCrashKeep_close [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (γ : DBNames)
    (i0 : Fs.Ino) (Dl Dn S : Data) (G : GoString → Nat) (tx : Loc) :
    dbCrashKeep γ i0 Dl Dn ∗ txLive (GF := GF) tx γ 1 (wView Dn S G) ⊢
      dbHalf γ Dn ∗ txLive (GF := GF) tx γ 1 (wView Dn S G) :=
  sep_mono_left (dbCrashKeep_dbHalf γ i0 Dl Dn)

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
    ⊢ dbCrashKeep (hG := ⟨G, L⟩) γ i0 Dl Dn -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) Dx tt V' ={E}=∗
      ∃ D' : Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, L'⟩) i0 D' ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) (i0 :: Dx) tt V' := by
  unfold dbCrashKeep onFs
  split
  · rename_i c _
    obtain ⟨cS, cok, chas, -, -, -⟩ := c
    have e : cS = S := chas.sem_eq.symm.trans has.sem_eq
    subst e
    iintro H -
    iapply bbolt.boltCrashRec_crash Q L L' γ i0 Dl Dn hQ Dx hi V' hN E hE $$ H
  · iintro %h; exact h.elim

end laws

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

open Fs in
/-- **A settled durable file the new tree names, at the new generation, settled again** (W6;
`fileHoldsMDur_crash` with the new generation's `OsMeta`, `initMeta`: no sync cut, the crash sizes
the size): what a crash leaves of a file the crash-mode `Open` (`Open.spec` (crash mode)) has not yet taken, which
it can then take. -/
theorem fileHoldsMDurC_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (i : Ino) (hi : i ∉ D) (hn : Named V'.now i) (Dt : Data) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      bbolt.fileHoldsMDurC (hG := ⟨G, L⟩) i Dt -∗
      bbolt.fileHoldsMDurC (hG := ⟨G, L'⟩) i Dt ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  unfold bbolt.fileHoldsMDurC
  iintro Hr ⟨%m, %bs, Hm, Hb, %hm, Hrc⟩
  obtain ⟨hmaps, hsize, hlo, hhi, hpos, -, -, himg, hlen⟩ := hm
  icases osCrash_take_runs_keep Q L L' D tt V' i hi (DFrac.own 1) m [(0, DFrac.own 1, bs.map durB)]
    $$ Hr Hm [Hb] with ⟨%fo, %hfo, Hf, Hr, -, -⟩
  · iapply BigSepL.bigSepL_singleton.2; iexact Hb
  obtain ⟨hfc, hnm, -⟩ := hfo
  obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hnm hn)
  have hct : f.contents = bs := fileCrashed_dur hlo hhi hfc
  subst hct
  unfold osFileStartO osFileStart
  icases Hf with ⟨Hm', Hb'⟩
  iframe Hr
  iexists initMeta f, f.contents
  iframe Hm' Hb'
  isplitr
  · ipureintro
    have hfs : f.size = f.contents.length := by simp [OsFile.contents]
    exact ⟨rfl, hfs, hfs, hfs, hpos, rfl, ⟨[f.size], rfl, fun x hx => by
      rw [List.mem_singleton] at hx; rw [hx]; exact hfs⟩, himg, hlen⟩
  iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc

open Fs in
/-- **What a crash left of a database's file, the new tree naming it, at the new generation, the same**
(B7): a settled durable database (`fileHoldsMDurC_crash`) or a partly initialized one
(`bbolt.fileInitC_crash`): what a crash leaves of a file the crash-mode `Open` (`Open.spec` (crash mode)) has not
yet taken, which it can then take. -/
theorem fileHoldsMDurCI_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (i : Ino) (hi : i ∉ D) (hn : Named V'.now i) (Dt : Data) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      bbolt.fileHoldsMDurCI (hG := ⟨G, L⟩) i Dt -∗
      bbolt.fileHoldsMDurCI (hG := ⟨G, L'⟩) i Dt ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  unfold bbolt.fileHoldsMDurCI
  iintro Hr (Hf | ⟨%hD, Hf⟩)
  · icases fileHoldsMDurC_crash Q L L' D tt V' i hi hn Dt $$ Hr Hf with ⟨Hf, Hr⟩
    iframe Hr; ileft; iexact Hf
  · icases bbolt.fileInitC_crash Q L L' D tt V' i hi hn $$ Hr Hf with ⟨Hf, Hr⟩
    iframe Hr; iright; iframe Hf; ipureintro; exact hD

end crash

end backend
end EtcdGrove
end Perennial
