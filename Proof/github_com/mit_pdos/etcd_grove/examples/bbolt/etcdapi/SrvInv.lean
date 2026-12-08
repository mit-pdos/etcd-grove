/-
Lean-first (no Rocq counterpart).

# etcdapi: the server's generation invariant (2026-12-06, W3a of `notes/bbolt-etcdapi-proof.md`, §B)

A defs module: the server's ghost state per generation and the statements of the laws its proofs
use; the pure core of the laws (the log's truncation and raise) is proved here, the Iris laws are
left as `abbrev <law>.law : Prop` statements (listed in the note's "W3a as built").

## The invariant

`srvCtx g sn` (`inv srvN (srvLive g sn ∨ crashed ∗ srvDead sn)`, one per generation, opened by the
generation's threads with `inv_nc_acc`, by the crash update with `crashed` and its token
`srvDead sn`) ties the server's phase to the event log of `logInv` (`Ghost.lean`): `srvLive` holds
half of `ghostVar eg.gen (g, evs, δ)` (the log `evs` of generation `g`, `δ` commits durable; the
other half is `logInv`'s), half of the generation's cell `sn.cell` (the phase, `SrvCell`; the other
half is the server's thread's, then `s.mu`'s), and the phase's resources (`srvPhase`). Below,
`n = nCommits evs` and `D_k = stOf evs k`.

## The phases (`SrvCell`)

- `boot evs h`: until `Open`'s update commits (`Open.spec` at the holder `.inv (some ½) ½ Q`):
  half of the claim on the name `db` (at `h`, which the cell pins for `Open`'s update), what every
  crash leaves of it (`dbNameCrash`), the file as a crash leaves it (`openFileC h db D_n`), `δ = n`.
- `opening γ i`: after `Open`'s commit, before its return: bbolt's crash record at `(D_n, D_n)`,
  the claim naming `i` (a crash may lose a name `Open` just created: then `D_n = ∅`).
- `live c`: the database `c.γ` open (`DbCfg`: its file `c.i`, the version `c.ν0` it had when the
  log had `c.n0` commits): the record `(D_jx, D_n)` with `δ ≤ jx ≤ n ≤ jx + 1`, half of the
  committed data at the version `c.ν0 + (n - c.n0)`, `boltIno`, `boltSyncs`, the claim naming `c.i`
  durably, what only defragmentation uses (`srvXcl`: `boltCloser`, the server's half of the claim on
  `db`, the claim on `db.tmp`), and a share of bbolt's writer right (`boltWr`, R4-A: `Open` gives all of it,
  `srvOpened.law` deposits it; each writing session takes half of what is there for its `Begin(true)`, `srvWrShare`,
  and drops what its `Commit`/`Rollback` gives back: the server never syncs `db`, so nothing needs the whole right).
- `lent c`: as `live c`, with the half of the committed data and `srvXcl` lent (to defragmentation's
  crash-mode `DB.Close`, `DB.Close.spec` at `CloseHold.inv`).
- `closed evs h`: the database closed (by defragmentation): the name `db` names, after every crash,
  one of the files `I`, each holding `D_n` settled (`fileHoldsMDurC`); the rename of `db.tmp` over
  `db` moves the name within `I`; reopening goes to `opening` (via `Open`, as at the boot).

`boot`, `opening` and `live` are W3a's; `lent` and `closed` are declared for defragmentation
(`server.defrag`, W3e/W5), minimal: what a crash in the middle of `defrag` must find (the record
before `Close`, a durable file of `D_n` after it), nothing about `defrag`'s steps.

## Levels (B10, decided 2026-12-06, coordinator-E #88 7450687869; NOT landed in bbolt yet)

bbolt's reader specs move from `threadTok` to `levelTok γ.lvl`, `Open` taking the level. The server's
levels: `s.mu`'s reader slots at level 0, the database `db` (`c.γ`, and defragmentation's `odb`) at
level 1, a snapshot's `sdb` at level 2. Nothing in this file names a level yet: `DbCfg.γ` carries it
once `BoltName.lvl` lands.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Ghost
public import Spec.go_etcd_io.bbolt.Open
public import Spec.os.RenameS
public import Perennial.GooseLang.NotCrashed

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The log's pure laws (the truncation at a crash, the raise) -/

section pure
variable [GooseExts]

-- (`commitsOf_append`: Ghost.lean)
theorem nCommits_le_of_prefix {es evs : List Ev} (h : es <+: evs) : nCommits es ≤ nCommits evs := by
  obtain ⟨t, rfl⟩ := h
  rw [nCommits_append]; omega

/-- The durable prefix's commits are the first `δ` commits. -/
theorem commitsOf_durPre (evs : List Ev) (δ : Nat) :
    commitsOf (durPre evs δ) = (commitsOf evs).take δ := by
  induction evs generalizing δ with
  | nil => simp [durPre, commitsOf]
  | cons e evs ih =>
    cases e with
    | read tok τ => simp [durPre, commitsOf, ih]
    | commit tok t τ =>
      by_cases h : δ = 0
      · subst h; simp [durPre, commitsOf]
      · obtain ⟨d, rfl⟩ : ∃ d, δ = d + 1 := ⟨δ - 1, by omega⟩
        simp [durPre, commitsOf, ih]

/-- What an event appended to the durable prefix `durPre evs δ` reads: commit `δ`'s state. -/
theorem stEnd_durPre (evs : List Ev) (δ : Nat) : stEnd (durPre evs δ) = stOf evs δ := by
  unfold stEnd stOf; rw [commitsOf_durPre]

theorem nCommits_durPre (evs : List Ev) (δ : Nat) (h : δ ≤ nCommits evs) :
    nCommits (durPre evs δ) = δ := by
  unfold nCommits at *; rw [commitsOf_durPre, List.length_take]; omega

theorem stOf_nCommits (evs : List Ev) : stOf evs (nCommits evs) = stEnd evs := by
  unfold stOf stEnd nCommits; rw [List.take_length]

theorem stOf_durPre (evs : List Ev) (δ k : Nat) (hk : k ≤ δ) :
    stOf (durPre evs δ) k = stOf evs k := by
  unfold stOf; rw [commitsOf_durPre, List.take_take, Nat.min_eq_left hk]

/-- The durable prefix grows with `δ`. -/
theorem durPre_mono (evs : List Ev) {δ δ' : Nat} (h : δ ≤ δ') : durPre evs δ <+: durPre evs δ' := by
  induction evs generalizing δ δ' with
  | nil => simp [durPre]
  | cons e evs ih =>
    cases e with
    | read tok τ => simpa [durPre] using ih h
    | commit tok t τ =>
      by_cases h0 : δ = 0
      · simp [durPre, h0]
      · have h0' : δ' ≠ 0 := by omega
        simpa [durPre, h0, h0'] using ih (δ := δ - 1) (δ' := δ' - 1) (by omega)

/-- A prefix of the log with at most `δ` commits is a prefix of the durable prefix. -/
theorem prefix_durPre {es evs : List Ev} {δ : Nat} (hp : es <+: evs) (hk : nCommits es ≤ δ) :
    es <+: durPre evs δ := by
  induction evs generalizing es δ with
  | nil => rw [List.prefix_nil.1 hp]; simp [durPre]
  | cons e evs ih =>
    cases es with
    | nil => exact List.nil_prefix
    | cons e' es =>
      obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
      cases e' with
      | read tok τ =>
        have hk' : nCommits es ≤ δ := by simpa [nCommits, commitsOf] using hk
        simpa [durPre] using ih hp' hk'
      | commit tok t τ =>
        have hk' : nCommits es + 1 ≤ δ := by simpa [nCommits, commitsOf] using hk
        have h0 : δ ≠ 0 := by omega
        simpa [durPre, h0] using ih (δ := δ - 1) hp' (by omega)

theorem durPre_idem (evs : List Ev) (δ : Nat) : durPre (durPre evs δ) δ = durPre evs δ := by
  induction evs generalizing δ with
  | nil => simp [durPre]
  | cons e evs ih =>
    cases e with
    | read tok τ => simp [durPre, ih]
    | commit tok t τ =>
      by_cases h : δ = 0
      · simp [durPre, h]
      · simp [durPre, h, ih]

theorem readToks_append (a b : List Ev) : readToks (a ++ b) = readToks a ++ readToks b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [readToks, ih]

/-- **The raise**: more of the log durable, up to its commits. -/
theorem LogWf.raise {evs : List Ev} {δ : Nat} (h : LogWf evs δ) (δ' : Nat) (hδ : δ' ≤ nCommits evs) :
    LogWf evs δ' := { h with dur_le := hδ }

/-- **The truncation at a crash** (§B): the durable prefix up to `j' ≥ δ` commits, all of them
durable, is a well-formed log. -/
theorem LogWf.truncate {evs : List Ev} {δ : Nat} (h : LogWf evs δ) (j' : Nat) (hj : j' ≤ nCommits evs) :
    LogWf (durPre evs j') j' := by
  obtain ⟨t, ht⟩ := durPre_prefix evs j'
  have hsub : ∀ e, e ∈ durPre evs j' → e ∈ evs := fun e he => by
    rw [← ht]; exact List.mem_append_left _ he
  refine ⟨by rw [nCommits_durPre evs j' hj]; exact Nat.le_refl _, fun tok t' τ hm => h.commit_wc tok t' τ (hsub _ hm),
    fun k hk => ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [nCommits_durPre evs j' hj] at hk
    rw [stOf_durPre evs j' k hk]
    exact h.vals k (by omega)
  · have := h.reads_nodup
    rw [← ht, readToks_append] at this
    exact this.sublist (List.sublist_append_left _ _)
  · have := h.commits_nodup
    rw [← ht, commitToks_append] at this
    exact this.sublist (List.sublist_append_left _ _)
  · have := h.sorted
    rw [← ht, List.map_append] at this
    exact this.sublist (List.sublist_append_left _ _)
  · rw [nCommits_durPre evs j' hj] at hk
    rw [stOf_durPre evs j' k hk]
    exact h.fits k (by omega)

end pure

/-! ## The generation's names and phases -/

/-- The database's name in the server's directory, the snapshots' file, defragmentation's
temporary database. -/
def dbName : GoString := go!"db"
def snapName : GoString := go!"snap"
def tmpName : GoString := go!"db.tmp"

/-- The server's invariant (under the workload's namespace). -/
def srvN : Namespace := etcdapiN.@"srv"
/-- The namespace the server opens its database `db` in (`γ.ns`): disjoint from the workload's and
from OsFs's. -/
def dbN : Namespace := nroot.@"etcdapiDb"

/-- **The open database's configuration**: its names, its file, and its version `ν0` when the log
had `n0` commits (so that the log's index `k` is the version `ν0 + (k - n0)`). -/
structure DbCfg where
  γ : bbolt.BoltName
  i : Fs.Ino
  ν0 : Nat
  n0 : Nat
deriving DecidableEq

instance DbCfg.countable : Pos.Countable DbCfg :=
  .ofInjective (fun c => Pos.Countable.encode (c.γ, c.i, c.ν0, c.n0))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4; rfl)

/-- **A generation's names**: its cell (`ghostVar` halves: `srvLive`, and the server's thread, then
`s.mu`), the token of its crashed side (the crash update's), the server directory's inode, and its **key
token** (`key`: a `ghostVar` of `Bool`, whole at the boot, then half in `keyInv` and half across `s.mu`'s
readers, `SrvDefs.lean`: who may take the directory's whole call key). -/
structure SrvNames where
  cell : GName
  dead : GName
  dir : Fs.Ino
  key : GName
deriving DecidableEq

section cell
variable [GooseExts]

/-- **The server's phase** (see the file header). -/
inductive SrvCell where
  | boot (evs : List Ev) (h : Fs.NamesH)
  | opening (γ : bbolt.BoltName) (i : Fs.Ino)
  | live (c : DbCfg)
  | lent (c : DbCfg) (evs : List Ev)
  | closed (evs : List Ev) (h : Fs.NamesH)

/-- A phase as a sum (for the countable instance). -/
def SrvCell.toSum : SrvCell →
    (List Ev × Fs.NamesH) ⊕ ((bbolt.BoltName × Fs.Ino) ⊕ (DbCfg ⊕ ((DbCfg × List Ev) ⊕ (List Ev × Fs.NamesH))))
  | .boot evs h => .inl (evs, h)
  | .opening γ i => .inr (.inl (γ, i))
  | .live c => .inr (.inr (.inl c))
  | .lent c evs => .inr (.inr (.inr (.inl (c, evs))))
  | .closed evs h => .inr (.inr (.inr (.inr (evs, h))))

instance SrvCell.countable : Pos.Countable SrvCell :=
  .ofInjective (fun c => Pos.Countable.encode c.toSum)
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [SrvCell.toSum])

end cell

/-- `bolt.Options` as `etcdOptions` makes them: `MAP_POPULATE`, the rest as in `optsZero` (the
fields `OptsM` records; `NoFreelistSync`, `InitialMmapSize` and the sync flags are in
`optsAtSyncs`). -/
def etcdOptsM [GooseExts] : bbolt.OptsM := { bbolt.optsZero with mmapFlags := W64 bbolt.mapPopulate }

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-- The invariant's half of the claim on the name `db` of the directory `j`, at `h`. -/
def dbClaim (j : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  Fs.osNames j (.only [dbName]) (DFrac.own (1 : Qp).half) h

/-- **What every crash leaves at the name `db`** of the directory `j`, held against a committed
bound of the file system's log and entries `X` committed one by one (persistent; the backend's
`nameCrash` at `db`, restated here so that the workload does not import the backend; `X`, #88 ask 2:
the entry that created the file, which `Open`'s sync commits, `osCommitted`). -/
def dbNameCrash (j : Fs.Ino) (h : Fs.NamesH) (P : Option Fs.Node → Prop) : IProp GF :=
  iprop(∃ (n : Nat) (X : List Nat), Fs.osCommitLb n ∗ ([∗list] x ∈ X, Fs.osCommitted x) ∗
    ⌜∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n ∨ xe.1 ∈ X → K xe.1) → P (h.valAfter j K dbName)⌝)

/-- **The open database's record** (`live`'s and `lent`'s): bbolt's crash record `(D_jx, D_n)` with
`δ ≤ jx ≤ n ≤ jx + 1` (every commit sets `jx` to the old `n`), its file `c.i` named durably by
`db`, the database syncing. -/
def srvRec (j : Fs.Ino) (c : DbCfg) (evs : List Ev) (δ : Nat) : IProp GF :=
  iprop(⌜c.n0 ≤ δ ∧ c.γ.ns = dbN ∧ c.γ.lvl = 1⌝ ∗
    (∃ jx : Nat, bbolt.boltCrashRec c.γ c.i (stOf evs jx) (stEnd evs) ∗
      ⌜δ ≤ jx ∧ jx ≤ nCommits evs ∧ nCommits evs ≤ jx + 1⌝) ∗
    bbolt.boltIno c.γ c.i ∗ bbolt.boltSyncs c.γ ∗
    ∃ h, dbClaim j h ∗ ⌜h.cur !! dbName = some (.file c.i)⌝ ∗
      dbNameCrash j h (· = some (.file c.i)))

/-- **The claim on a directory at the name `b`**: if `b` holds a directory `J` (in the claim `hs`'s current
entries), the whole claim on `J`'s names (what `os.Remove.specDirS` takes to remove it). -/
def dirClaimAt (b : GoString) (hs : Fs.NamesH) : IProp GF :=
  iprop((∃ (J : Fs.Ino) (hJ : Fs.NamesH), ⌜hs.cur !! b = some (.dir J)⌝ ∗
      Fs.osNames J (.except []) (DFrac.own 1) hJ) ∨
    ⌜∀ J, hs.cur !! b ≠ some (.dir J)⌝)

/-- The claim on a directory at `snap` (`s.snapMu`'s). -/
abbrev snapDirClaim (hs : Fs.NamesH) : IProp GF := dirClaimAt snapName hs

/-- The claim on a directory at `db.tmp` (defragmentation's, R7: Go never makes `db.tmp` a directory, but
nothing the server holds excludes one left there, and `os.Remove` of a directory takes its claim). -/
abbrev tmpDirClaim (ht : Fs.NamesH) : IProp GF := dirClaimAt tmpName ht

/-- **What only defragmentation uses**, in the `live` phase (#88 7454673781, (a)): the open database's
closer token (`Open`'s `openGot` at `.inv`), the server's half of the claim on `db` (the invariant's half is
`srvRec`'s; `Open`'s `openOut`), the whole claim on `db.tmp` with its directory's claim, if it holds one
(`tmpDirClaim`; `srvBoot`'s). Taken by the holder of the whole
cell (`s.mu` write-held: the lock's half at `q = 1` and the invariant's), through `live → lent`; deposited by
the step from `opening` to `live` (not stated yet: the note's "Not stated yet", ask 2). Without it in the
invariant, `server.defrag`'s triple would hold only under a frame owning `db.tmp`, which could remove it
between `tmpdb.Close()` and `os.Rename` (R1 of the defrag spec). -/
def srvXcl (j : Fs.Ino) (c : DbCfg) : IProp GF :=
  iprop(bbolt.boltCloser c.γ ∗ ∃ (hd ht : Fs.NamesH),
    Fs.osNames j (.only [dbName]) (DFrac.own (1 : Qp).half) hd ∗ Fs.osNames j (.only [tmpName]) (DFrac.own 1) ht ∗
    tmpDirClaim ht)

/-- **The phase's resources** (see the file header), of the log `evs` with `δ` commits durable. -/
def srvPhase (j : Fs.Ino) (evs : List Ev) (δ : Nat) : SrvCell → IProp GF
  | .boot evs0 h => iprop(⌜evs = evs0 ∧ δ = nCommits evs ∧ ∀ J, h.cur !! dbName ≠ some (.dir J)⌝ ∗ dbClaim j h ∗
      dbNameCrash j h (· = h.cur !! dbName) ∗ bbolt.openFileC h dbName (stEnd evs))
  | .opening γ i => iprop(⌜δ = nCommits evs ∧ γ.ns = dbN⌝ ∗
      bbolt.boltCrashRec γ i (stEnd evs) (stEnd evs) ∗
      ∃ h, dbClaim j h ∗ ⌜h.cur !! dbName = some (.file i)⌝ ∗
        dbNameCrash j h (fun v => v = some (.file i) ∨ (v = none ∧ stEnd evs = ∅)))
  | .live c => iprop(srvRec j c evs δ ∗
      bbolt.boltStateV c.γ (1 : Qp).half (stEnd evs) (c.ν0 + (nCommits evs - c.n0)) ∗ srvXcl j c ∗
      ∃ q : Qp, bbolt.boltWr c.γ q false)
  | .lent c evs0 => iprop(⌜evs = evs0⌝ ∗ srvRec j c evs δ ∗ ∃ q : Qp, bbolt.boltWr c.γ q false)
  | .closed evs0 h => iprop(⌜evs = evs0⌝ ∗ ∃ I : List Fs.Ino, dbClaim j h ∗
      ⌜∃ i ∈ I, h.cur !! dbName = some (.file i)⌝ ∗
      dbNameCrash j h (fun v => ∃ i ∈ I, v = some (.file i)) ∗
      [∗list] i ∈ I, bbolt.fileHoldsMDurCI i (stEnd evs))

/-- The generation's cell at fraction `q`: the server's phase `c`. -/
def srvCell (sn : SrvNames) (q : Qp) (c : SrvCell) : IProp GF := ghostVar sn.cell q c

/-- The token of the generation's crashed side (the crash update's). -/
def srvDead (sn : SrvNames) : IProp GF := token sn.dead

/-- **Generation `g`'s live server**: tied to the log (`eg.gen`'s half), its phase (`sn.cell`'s
half) and the phase's resources. -/
def srvLive (g : Nat) (sn : SrvNames) : IProp GF :=
  iprop(∃ (evs : List Ev) (δ : Nat) (c : SrvCell),
    ghostVar eg.gen (1 : Qp).half ((g, evs, δ) : Nat × List Ev × Nat) ∗
    srvCell sn (1 : Qp).half c ∗ srvPhase sn.dir evs δ c)

/-- **Generation `g`'s server invariant**: live, or crashed (with the crash update's token). -/
def srvInv (g : Nat) (sn : SrvNames) : IProp GF :=
  iprop(srvLive g sn ∨ (crashed ∗ srvDead sn))

/-- Generation `g`'s server invariant (persistent). -/
def srvCtx (g : Nat) (sn : SrvNames) : IProp GF := inv srvN (srvInv (GF := GF) g sn)

/-- **The server's start, its thread's part** (`Server`'s pre): its half of the cell at the boot,
the directory `dir` (inode `sn.dir`, a root of the shared tree's roots `R`: its path, the **whole** call permission of its key, OsFs's
invariants), the other half of the claim on `db` (`Open.spec`'s `osCrOwn (some ½)`), the whole claims on
`snap` and `db.tmp`, each with the claim on the directory it holds, if any (for `s.snapMu` and defragmentation), and the
generation's whole key token (`sn.key` at `false`: `Server` puts half and the call permission in `keyInv`,
`SrvDefs.lean`, and half in `s.mu`). -/
def srvBoot (sn : SrvNames) (dir : GoString) : IProp GF :=
  iprop(∃ (evs : List Ev) (h : Fs.NamesH) (R : Fs.Roots) (dq : DFrac)
      (hs ht : Fs.NamesH),
    srvCell sn (1 : Qp).half (.boot evs h) ∗ Fs.osInv ∗ Fs.osSharedInv R ∗
    Fs.osPathS R dir dq sn.dir ∗ ⌜(dir, sn.dir) ∈ R⌝ ∗ Fs.osCallPerm (Fs.callKey R dir) 1 ∗ dbClaim sn.dir h ∗
    Fs.osNames sn.dir (.only [snapName]) (DFrac.own 1) hs ∗ snapDirClaim hs ∗
    Fs.osNames sn.dir (.only [tmpName]) (DFrac.own 1) ht ∗ tmpDirClaim ht ∗ ghostVar sn.key (1 : Qp) false)

instance srvCtx_persistent g sn : Persistent (srvCtx (GF := GF) g sn) := by
  unfold srvCtx; infer_instance
instance dbNameCrash_persistent j h P : Persistent (dbNameCrash (GF := GF) j h P) := by
  unfold dbNameCrash; infer_instance
instance dbNameCrash_timeless j h P : Timeless (dbNameCrash (GF := GF) j h P) := by
  unfold dbNameCrash; infer_instance

/-! ## The laws (statements; proofs in the proof stage, W3c/W3d) -/

/-- The read update `DB.Begin(false)` takes (`DB.Begin.spec`, crash-aware). -/
abbrev readAUOf (γ : bbolt.BoltName) (Q : Data × Nat → IProp GF) : IProp GF :=
  bbolt.ncAUd true (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), bbolt.boltStateV γ q D ν }>
      @ ⊤ \ ↑γ.ns, ∅ <{ bbolt.boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q

/-- The commit update `Tx.Commit` takes (`Tx.Commit.spec`, crash-aware, with B8′'s mark), from `Db`
to `S`. -/
abbrev commitAUOf (γ : bbolt.BoltName) (Db S : Data) (Q : Nat → IProp GF) : IProp GF :=
  bbolt.ncAUd true (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV γ 1 D' ν }>
      @ ⊤ \ ↑γ.ns, ∅ <{ ⌜D' = Db⌝ ∗ bbolt.boltSynced γ ν ∗ bbolt.boltStateV γ 1 S (ν + 1),
        COMM Q' (ν + 1) }>)) Q

/-- What the read LP gives: the cell back, and generation `g`'s log ending with `tok`'s read at `τ`
of the data `D` read, the version `ν` read being the read's index's. -/
def readPost (sn : SrvNames) (g : Nat) (c : DbCfg) (q : Qp) (tok : Tok) (Dν : Data × Nat) : IProp GF :=
  iprop(srvCell sn q (.live c) ∗ ∃ (es0 : List Ev) (τ : Clk), evLbG g (es0 ++ [Ev.read tok τ]) ∗
    clkLb τ ∗ ⌜Dν.1 = stEnd es0 ∧ Dν.2 + c.n0 = c.ν0 + nCommits es0⌝)

/-- What the commit LP gives at the version `ν'` made: the cell back, and generation `g`'s log
ending with `tok`'s commit of `t` at `τ`, on the data `Db`; `ν'` is the commit's index's version. -/
def commitPost (sn : SrvNames) (g : Nat) (c : DbCfg) (q : Qp) (tok : Tok) (t : TxnA) (Db : Data)
    (ν' : Nat) : IProp GF :=
  iprop(srvCell sn q (.live c) ∗ ∃ (es0 : List Ev) (τ : Clk), evLbG g (es0 ++ [Ev.commit tok t τ]) ∗
    clkLb τ ∗ ⌜Db = stEnd es0 ∧ ν' + c.n0 = c.ν0 + (nCommits es0 + 1)⌝)

/-- **The read LP** (§B), in `DB.Begin(false)`'s update: the server's half of the committed data
lent; `tok`'s read appended at the clock's current reading, spending `lpR tok`. The database's namespace
`c.γ.ns = dbN` (`Open`'s `γ.ns = N`) is a premise: the update's mask `⊤ \ ↑c.γ.ns` must hold `srvN`, `logN`,
`clkN` before `srvCtx` is opened (coordinator-E, #88 7451183404). -/
abbrev srvRead.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (τc : Clk), c.γ.ns = dbN →
    srvCtx (GF := GF) g sn ∗ logCtx ∗ clkCtx ∗ srvCell sn q (.live c) ∗ lpR tok ∗ tokCall tok τc ⊢
      readAUOf c.γ (readPost sn g c q tok)

/-- **The raise** (§B): an event of generation `g` at the index `nCommits es`, whose version `ν` is
synced (`DB.Begin(false)`'s or `Tx.Commit`'s return), is durable: if the record is at `ν`,
`boltCrashRec_synced` drops its fallback (`jx := n`); otherwise `n > k` and `jx ≥ n - 1 ≥ k`; then
`δ := max δ k` (`LogWf.raise`, `prefix_durPre`). -/
abbrev srvRaise.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (es : List Ev) (ν : Nat),
    ν + c.n0 = c.ν0 + nCommits es →
    srvCtx (GF := GF) g sn ∗ logCtx ∗ srvCell sn q (.live c) ∗ evLbG g es ∗ bbolt.boltSynced c.γ ν ⊢
      |NC={⊤}=> srvCell sn q (.live c) ∗ evDur es

/-- **The data read has no empty value** (the note's "W3b–e texts", open question 3): what the read
LP and the reset give, `D = stEnd es` for a prefix `es` of the live generation's log, has `valsNE`
(`runOp`'s premise): `es` is a prefix of the log `evs` (`evLbG`, the generation pinned by the live
phase's half of `eg.gen`), so `stEnd es = stOf evs (nCommits es)`, which `LogWf.vals` covers. -/
abbrev srvVals.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (es : List Ev),
    srvCtx (GF := GF) g sn ∗ logCtx ∗ srvCell sn q (.live c) ∗ evLbG g es ⊢
      |NC={⊤}=> srvCell sn q (.live c) ∗ ⌜valsNE (stEnd es)⌝

/-- **The writer's reset** (§B), after `Begin(true)`: the transaction began at `D_n` (`boltTx_base`);
`boltCrashRec_close` then `boltCrashRec_new` set the record to `(D_n, D_n)`, so `δ := n`; `tok`'s
read is appended, durable already. `boltCrashRec_new` needs `boltSyncs c.γ ∗ boltIno c.γ c.i`: `srvRec`'s copies,
under `srvCtx`'s later, taken at once (bbolt's `Timeless` instances; the interim caller-supplied premise dropped,
#88 7451183404, option (b)). -/
abbrev srvReset.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (τc : Clk) (tx : Loc) (D : Data),
    Fs.FsNoErr →
    srvCtx (GF := GF) g sn ∗ logCtx ∗ clkCtx ∗ srvCell sn q (.live c) ∗
      bbolt.boltTx tx c.γ 1 (bbolt.TxView.wr D) ∗ lpR tok ∗ tokCall tok τc ⊢
      |NC={⊤}=> srvCell sn q (.live c) ∗ bbolt.boltTx tx c.γ 1 (bbolt.TxView.wr D) ∗
        ∃ (es0 : List Ev) (τ : Clk), evDur (es0 ++ [Ev.read tok τ]) ∗ clkLb τ ∗ ⌜D = stEnd es0⌝

/-- **The commit LP** (§B), in `Tx.Commit`'s update from `Db` to `S`: `boltCrashRec_take` and the
server's half give all of the data at `ν`; B8′'s mark of `ν` and `boltCrashHole_synced` make the
fallback `D_n`; `boltCrashRec_putStep` gives the record `(D_n, S)`, so `jx := n`, `n := n + 1`;
`tok`'s commit of `t` appended, spending `lpC tok`. The premise `c.γ.ns = dbN` as `srvRead`'s. -/
abbrev srvCommit.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (t : TxnA) (Db S : Data),
    c.γ.ns = dbN → t.writable = true ∧ t.commit = true → S = (runTxnA Db t).1 → valsNE S →
    srvCtx (GF := GF) g sn ∗ logCtx ∗ clkCtx ∗ srvCell sn q (.live c) ∗ lpC tok ∗ askedCommit tok t ⊢
      commitAUOf c.γ Db S (commitPost sn g c q tok t Db)

/-- **`Open`'s update at the boot** (boot to opening): the update `Open.spec` takes at the holder
`.inv (some ½) ½ Q`, `Q γ i := srvCell sn ½ (.opening γ i)` (`openHold`'s `.inv` update less the caller's
`osCrOwn`, by `unfold`: `srvOpenAU_hold`), an `osAUnc` at `boltAuMaskC dbN`: each opening receives the
generation's `notCrashed` (to open `srvCtx`) and gives it back at once; the commit gives the opening cell
of the outcome `x = (γ, oc, i)`. (Restated for b4r-r4's `osAUnc` holder: #88 request 7452877193,
coordinator-E OK.) -/
abbrev srvOpenAU.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (evs : List Ev) (h : Fs.NamesH),
    srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.boot evs h) ⊢
      Fs.osAUnc iprop(Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) h ∗
          bbolt.openFileC h dbName (stEnd evs))
        (fun x : bbolt.BoltName × Option (Nat × Nat × Fs.Ino) × Fs.Ino =>
          iprop(⌜x.1.ns = dbN ∧ crIno dbName h x.2.1 x.2.2⌝ ∗
            bbolt.boltCrashRec x.1 x.2.2 (stEnd evs) (stEnd evs) ∗
            crOut sn.dir (.only [dbName]) dbName h (DFrac.own (1 : Qp).half) x.2.1))
        (fun x => srvCell sn (1 : Qp).half (.opening x.1 x.2.2)) (bbolt.boltAuMaskC dbN)

/-- **`Open`'s return** (opening to live, #88 ask 2): with `Open`'s post (the other half of the committed data
`D`, the closer, `boltSyncs`, the file `i`, the server's half of the claim on `db` at `h`, now naming `i`),
the claim on `db.tmp` with its directory's (`tmpDirClaim`; `srvBoot`'s), the writer right (`boltWr γ 1 false`, R4-A) and the name's durable crash promise at `h` (the caller builds it: from
the boot promise if `Open` found the file, from the create's commit if it created it), the cell moves from
`opening γ i` to `live c` for a configuration `c` of `γ` and `i` (`c.ν0` the version of `D`, `c.n0` the log's
commits). -/
abbrev srvOpened.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (γ : bbolt.BoltName) (i : Fs.Ino) (D : Data) (h ht : Fs.NamesH),
    γ.lvl = 1 → h.cur !! dbName = some (.file i) →
    srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.opening γ i) ∗
      Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) h ∗
      dbNameCrash sn.dir h (· = some (.file i)) ∗
      Fs.osNames sn.dir (.only [tmpName]) (DFrac.own 1) ht ∗ tmpDirClaim ht ∗
      bbolt.boltIno γ i ∗ bbolt.boltState γ (1 : Qp).half D ∗ bbolt.boltCloser γ ∗ bbolt.boltSyncs γ ∗
      bbolt.boltWr γ 1 false ⊢
      |NC={⊤}=> ∃ c : DbCfg, ⌜c.γ = γ ∧ c.i = i⌝ ∗ srvCell sn (1 : Qp).half (.live c)

/-- **The claim on `db` after the rename's outcome `o`** (`renFileOut`'s target claim, `Fs.claimOut`, of
`db.tmp`'s file `i'` renamed over `db` in the directory `j`): as it was (no effect), or with the rename
logged at `x` (by a call begun at `s`), `db` naming `i'`. -/
def renDbH (j i' : Fs.Ino) (h : Fs.NamesH) : Option (Nat × Nat) → Fs.NamesH
  | none => h
  | some (x, s) => h.log x (renFileEnt j tmpName j dbName i' h s) (<[dbName := .file i']> h.cur)

/-- **The lend** (live → lent; `server.defrag`, `s.mu` write-held, W5): the holder of the cell's other half
(the lock's, `srvShare … 1`'s) takes, with the invariant's half, the phase's half of the committed data at
its version and `srvXcl`; the cell records the log `evs` it lent at (no event is appended while it is lent:
every law that appends one needs `live`), so `srvUnlend` gives back exactly what was taken. The data lent fits
bbolt's limits (`LogWf.fits` at `n`), what `defragdb` copies. -/
abbrev srvLend.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg),
    srvCtx (GF := GF) g sn ∗ logCtx ∗ srvCell sn (1 : Qp).half (.live c) ⊢
      |NC={⊤}=> ∃ evs : List Ev, srvCell sn (1 : Qp).half (.lent c evs) ∗ srvXcl sn.dir c ∗
        bbolt.boltStateV c.γ (1 : Qp).half (stEnd evs) (c.ν0 + (nCommits evs - c.n0)) ∗
        ⌜dataFits (stEnd evs)⌝

/-- **The unlend** (lent → live): what the lend took, given back (`defrag`'s failures before `db.Close()`:
`bolt.Open` of `db.tmp` or `defragdb` failed). -/
abbrev srvUnlend.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg) (evs : List Ev),
    srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.lent c evs) ∗ srvXcl sn.dir c ∗
      bbolt.boltStateV c.γ (1 : Qp).half (stEnd evs) (c.ν0 + (nCommits evs - c.n0)) ⊢
      |NC={⊤}=> srvCell sn (1 : Qp).half (.live c)

/-- **The close** (lent → closed), `DB.Close.spec`'s update at the holder `.inv true Q` (`closeHold`'s, at
`D := stEnd evs`): at `Close`'s commit point the lent phase's crash record is handed over for the durable file
`c.i`, the phase becomes `closed evs hd` with `I = [c.i]`. The writer's half of the claim on `db` (`srvXcl`'s)
comes back with the cell pinned at its history `hd` (the invariant's half agrees). The premise `c.γ.ns = dbN`
as `srvCommit`'s: the update's outer mask `⊤ \ ↑c.γ.ns` must hold `srvN`. -/
abbrev srvClose.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (c : DbCfg) (evs : List Ev) (hd : Fs.NamesH),
    c.γ.ns = dbN →
    srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.lent c evs) ∗
      Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) hd ⊢
      bbolt.ncAU true (fun Q' => iprop(AU <{ ∃∃ (Dl Dn : Data), ▷ bbolt.boltCrashRec c.γ c.i Dl Dn }>
          @ ⊤ \ ↑c.γ.ns, ∅ <{ ⌜Dn = stEnd evs⌝ ∗ bbolt.fileHoldsMDurC c.i (stEnd evs), COMM Q' }>))
        iprop(srvCell sn (1 : Qp).half (.closed evs hd) ∗
          Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) hd ∗
          ⌜hd.cur !! dbName = some (.file c.i)⌝)

/-- **The rename** of `db.tmp` (the copy's file `i'`, durable at `D_n`) over `db` (closed → closed),
`os.Rename.specFileSnc`'s update with the writer's half of `db.tmp`'s claim and the invariant's half of
`db`'s (`dbClaim`): at the rename's commit `i'` joins the files `I` `db` may name after a crash (same `n`, `X`
in `dbNameCrash`: a crash keeps the rename's entry or not, `db` naming `i'` or one of `I`); the cell moves to
the claim's new history (`renDbH`); the writer's half of `db.tmp`'s claim comes back as the outcome left it. -/
abbrev srvRename.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (evs : List Ev) (h ht : Fs.NamesH) (i' : Fs.Ino),
    srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.closed evs h) ∗
      Fs.osNames sn.dir (.only [tmpName]) (DFrac.own (1 : Qp).half) ht ∗ bbolt.fileHoldsMDurC i' (stEnd evs) ⊢
      Fs.osAUnc iprop(Fs.osNames sn.dir (.only [tmpName]) (DFrac.own (1 : Qp).half) ht ∗ dbClaim sn.dir h)
        (renFileOut sn.dir sn.dir i' (.only [tmpName]) (.only [dbName]) tmpName dbName ht h
          (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half))
        (fun o => iprop(srvCell sn (1 : Qp).half (.closed evs (renDbH sn.dir i' h o)) ∗
          Fs.claimOut sn.dir (.only [tmpName]) (DFrac.own (1 : Qp).half) ht
            (renFileEnt sn.dir tmpName sn.dir dbName i' h) (GMap.delete tmpName ht.cur) o))

/-- **`Open`'s update at the reopen** (closed → opening; `srvOpenAU.law` at the closed phase): `Open.spec` at
the holder `.inv (some ½) ½ (fun γ i => srvCell sn ½ (.opening γ i))`. The writer supplies the name's
narrowed crash promise (after the rename and `syncDir`: `db` names `i` after every crash); the update's file
is the closed phase's `i` (`openFileC`), the other files of `I` are dropped; at the commit every commit of
the log is durable (`δ := n`, the opening phase's: hence `logCtx`). -/
abbrev srvReopenAU.law : Prop :=
  ∀ (g : Nat) (sn : SrvNames) (evs : List Ev) (h : Fs.NamesH) (i : Fs.Ino),
    h.cur !! dbName = some (.file i) →
    srvCtx (GF := GF) g sn ∗ logCtx ∗ srvCell sn (1 : Qp).half (.closed evs h) ∗
      dbNameCrash sn.dir h (· = some (.file i)) ⊢
      Fs.osAUnc iprop(Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) h ∗
          bbolt.openFileC h dbName (stEnd evs))
        (fun x : bbolt.BoltName × Option (Nat × Nat × Fs.Ino) × Fs.Ino =>
          iprop(⌜x.1.ns = dbN ∧ crIno dbName h x.2.1 x.2.2⌝ ∗
            bbolt.boltCrashRec x.1 x.2.2 (stEnd evs) (stEnd evs) ∗
            crOut sn.dir (.only [dbName]) dbName h (DFrac.own (1 : Qp).half) x.2.1))
        (fun x => srvCell sn (1 : Qp).half (.opening x.1 x.2.2)) (bbolt.boltAuMaskC dbN)

end defs

/-! ## The crash -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [eg : EtcdapiGS]

/-- **The crash** (§B), in the crash update of the server machine's boot (`Net.CrashBootWpGT` at
the crash premise `Q`, which implies bbolt's `BoltCrashDb`): generation `g`'s live server is taken
out of `srvCtx` (opened with `crashed`, closed on its crashed side with its token; the kept later
credit `£ 1` strips the later off the phase's bbolt resources, as dist's `KeepB`); by its phase,
bbolt's crash (`boltCrashRec_crash`: the file holds `D_jx` or `D_n`), the name's crash promise (read
through the old generation's shared invariant `osSharedInv R`, `crashRest_region'`) and the files'
crash (`fileHoldsMDurCI` at the new generation) give the data `D'` the new generation's `db` holds; in
`logInv` the log becomes `durPre evs j'` (`j' := n` if `D' = D_n`, else `jx`; `j' ≥ δ`,
`LogWf.truncate`, `stEnd_durPre`), all durable, of generation `g + 1` (a fresh log name); a fresh
`srvCtx` in its boot phase, with the new generation's directory resources carved out of the new tree
(`crashRest_treeS'`).

The directory `dir` is a root of the roots `R`, its inode `sn.dir` (`(dir, sn.dir) ∈ R`): the crash
keeps the roots and their inodes (`crashRest`'s `st'.fs.roots = st.fs.roots`), so the directory
needs no durability argument of its own, and the new generation keeps it (`sn'.dir = sn.dir`). The
post gives back, at the new generation, what the next crash takes (`osSharedInv R`, the path at
`dq`), and the crash rest with the tree taken (`true`) and the files `Dx` the new generation's
`db` took. (#88 7451224457, coordinator-E OK 7451237260; the directory's durability as a root.) -/
abbrev srvCrash.law : Prop :=
  ∀ (Q : Fs.OsState → Fs.OsState → Prop) (L L' : GooseLocalGS GF)
    [_semL : @go.Semantics _ L.goose_go_local_context _] [_semL' : @go.Semantics _ L'.goose_go_local_context _]
    (V' : Fs.Hist) (g : Nat) (sn : SrvNames) (dir : GoString) (R : Fs.Roots) (dq : DFrac),
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ logCtx -∗ srvCtx g sn -∗ srvDead sn -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.osSharedInv (L := L) R -∗ Fs.osPathS (L := L) R dir dq sn.dir -∗ ⌜(dir, sn.dir) ∈ R⌝ -∗
      Fs.osInv (L := L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' ={⊤}=∗
      ∃ (sn' : SrvNames) (Dx : List Fs.Ino), ⌜sn'.dir = sn.dir⌝ ∗
        srvCtx (hG := ⟨G, L'⟩) (g + 1) sn' ∗ srvBoot (hG := ⟨G, L'⟩) sn' dir ∗
        srvDead (hG := ⟨G, L'⟩) sn' ∗
        Fs.osSharedInv (L := L') R ∗ Fs.osPathS (L := L') R dir dq sn'.dir ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) Dx true V'

end crash

end bbolt_etcdapi
end EtcdGrove
end Perennial
