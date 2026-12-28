/-
**The snapshotter** (`etcdserver/api/snap`, names only; D22 S-f, 2026-10-19): the vocabulary of
its trust-boundary specs. Lean-first (no Rocq counterpart).

* `isSnapshotter ss sd` (persistent): `ss` is a `*snap.Snapshotter` of the directory `sd`
  (`snap.New(lg, dir)`: its fields, the logger and the snapshot directory, set once and read-only
  after): the persistent cells of its `lg` and `dir` fields (`snapLgAddr`, `snapDirAddr`), and of its
  `fsyncDir` field, `fsyncSnapDir` (`snapshotterRO`; opaque until claim #34, 2026-11-23). (wal-link, 2026-11-19, approved by the user via
  etcd-grove-03: the directory is the `dir` field's cell, so it is fixed per execution by the heap;
  until then a pure opaque function of the location, `snapDBPath ss`, which the bootstrap contracts
  pinned per run: `notes/snapdir-crossworld.md`.)
* `snapDBPath sd i` (a definition): the path of the database snapshot of index `i` in the directory
  `sd` (`ss.dbFilePath(i)`: `<sd>/<i as 16 hex digits>.snap.db`; Go's parameter is named `id`, but it
  is the snapshot's index, not a member id). `DBFilePath` returns it
  (`Spec/.../snap/Snapshotter__DBFilePath.lean`); the transport's `SaveDBFrom` writes the file there
  (D22 S-i).
* `snapDirOwn p` (restart S6a, M1; approved by the user 2026-11-13 via etcd-grove-81; claim #34,
  2026-11-23, approved by the owner via the coordinator: a file-system claim): the claim on every name
  of the snapshot directory whose files are at the paths `p` but `db` and the canonical `.snap.db`
  names (`snapDirNames`), which `bootstrapSnapshot` carves and the directory's invariant holds
  (`snapDirInvH`, `Proof/.../rafthttp/Net.lean`). Until then `snapDirIs p γd` over the opaque
  `snapDirIsRO`, a right only `bootOk` gave.
* `msgIs m ml rc` (persistent; D22 S-i): `m` is a `*snap.Message` (`snap.NewMessage(ml, rc,
  size)`: the raft message `ml`, the reader `rc` wrapped in an exact-size reader, the total size
  and the one-slot `closeC` channel), its fields read-only for good (`NewMessage` writes them
  once; `CloseWithError` reads the reader and sends on `closeC`, `CloseNotify` reads `closeC`). An
  predicate of the fields (`msgRO`; opaque until 2026-11-19, when `snap.Message`'s
  `CloseNotify` and `CloseWithError` were translated with their bodies). `NewMessage`'s spec makes it (D22 S-h), and only it, of a reader whose `Close` returns
  (`io.rcCloseOk`; sweep repairs 1, S1) and a size in its premise's range (S2); the transport's
  `SendSnapshot` takes it.
* `msgCloseC m c` (persistent; D22 S-h): `m`'s `closeC` is the channel `c` (`NewMessage`'s
  `make(chan bool, 1)`, read by `CloseNotify`): the field, read-only (`msgCloseRO`).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Hex16
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmp
public import Proof.go_etcd_io.raft.v3.InvPb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snap

open Iris Iris.BI

/-- **The name of the database snapshot of index `i`** (`fmt.Sprintf("%016x.snap.db", id)`,
`server/etcdserver/api/snap/db.go:118`; wal-link, 2026-11-19). -/
def snapDBName (i : w64) : GoString := WalFs.hex16 (uint.nat i) ++ go!".snap.db"

/-- **The path of the database snapshot of index `i` in the snapshot directory `sd`** (restart
S6a, approved by the user 2026-11-13 via etcd-grove-81, as `snapDBPathOf dd`, opaque; wal-link,
2026-11-19, decided by etcd-grove-03, option B1: a definition; wal-link, 2026-11-19, approved by the
user via etcd-grove-03: over the directory string, `snapDBPathOf dd` gone for `snapDBPath (snapDirOf
dd)`, and the snapshotter's own opaque `snapDBPath ss` gone: `notes/snapdir-crossworld.md`):
`<sd>/<i as 16 hex digits>.snap.db`, the name `snapDBName i` in `sd`. `i` is the snapshot's index
(Go's `dbFilePath(id)` names it `id`). For a member, `sd` is `config.snapDirOf cfg.DataDir`
(`<dd>/member/snap`, where the backend's file, `config.backendPathOf dd`, is the name `db`): the
bootstrap contracts (`bootOk`, `bootOkR`) give `isSnapshotter ss (config.snapDirOf cfg.DataDir)`, so
that two incarnations of a member over one data directory write their snapshots to the same files.
Go: `bootstrapSnapshot` returns `snap.New(cfg.Logger, cfg.SnapDir())`
(`server/etcdserver/bootstrap.go:252`); `SnapDir()` is `filepath.Join(c.MemberDir(), "snap")` and
`MemberDir()` is `datadir.ToMemberDir(c.DataDir)` (`server/config/config.go:300,309`);
`dbFilePath(id)` is `filepath.Join(s.dir, fmt.Sprintf("%016x.snap.db", id))`
(`server/etcdserver/api/snap/db.go:117-119`), and `s.dir` is written only by `New`
(`snapshotter.go:34-40`). `filepath.Join` is lexical and cleans; a snapshotter's `s.dir` is some
`cfg.SnapDir()` (`isSnapshotter`), already clean and not ending in `/` (it ends in `snap`), and the
name is clean, so the join is `s.dir ++ "/" ++ name` (the Go test
`examples/etcd/snappaths/snappaths_test.go`). The equation is about strings; that equal path strings
name the same file (no change of working directory between incarnations under a relative `DataDir`,
no symbolic link or other alias of the directory, and a restart under the same `DataDir` string) is
the file-system model's assumption that a path string names one file, as for `config.backendPathOf`
and `backend.bPath`. -/
def snapDBPath (sd : GoString) (i : w64) : GoString := sd ++ slashB :: snapDBName i

/-- A map injective on a duplicate-free list keeps it duplicate-free. -/
theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (l : List α),
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, hl => by
    have hl' := List.nodup_cons.1 hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on f l (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hl'.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
    have := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    subst this
    exact hl'.1 hb

/-- A list of every `w64`, once, exists (`(List.range (2 ^ 64)).map (BitVec.ofNat 64)`). -/
theorem allW64_exists : ∃ l : List w64, (∀ i, i ∈ l) ∧ l.Nodup := by
  refine ⟨(List.range (2 ^ 64)).map (fun n => BitVec.ofNat 64 n), fun i => ?_, ?_⟩
  · exact List.mem_map.2 ⟨i.toNat, List.mem_range.2 i.isLt, BitVec.ofNat_toNat _ _⟩
  refine nodup_map_on _ _ ?_ List.nodup_range
  intro a ha b hb hab
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  have := congrArg BitVec.toNat hab
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
  exact this

/-- **Every `w64`, once** (`bootSnap.mem_allW64`, `bootSnap.allW64_nodup`): a list with each `w64`
exactly once, chosen (its order is irrelevant: `snapDirNames` is used as a set of names). Not the
literal `(List.range (2 ^ 64)).map _`: a definition the kernel can unfold made it unfold the
`2 ^ 64`-element list when checking `bootSnap.snapDir_carve` (claim #34, 2026-11-24); the kernel
cannot unfold a choice. -/
def allW64 : List w64 := Classical.choose allW64_exists

/-- **The names of a snapshot directory that are not its right's** (`snapDirOwn`; claim #34,
2026-11-23): the backend's database file `db` (`config.backendPathOf`) and every index's database
snapshot `snapDBName i`. -/
def snapDirNames : List GoString := go!"db" :: allW64.map snapDBName

/-- The address of the snapshotter `ss`'s logger field (`s.lg`; `snap.Snapshotter` is an
axiomatized type, so the field is named, not modeled). -/
abbrev snapLgAddr [GooseExts] [GoGlobalContext] [GoSemanticsFunctions] (ss : Loc) : Loc :=
  structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter go!"lg" ss

/-- The address of the snapshotter `ss`'s directory field (`s.dir`, written only by `snap.New`,
`snapshotter.go:34-40`, read by `dbFilePath`, `DBFilePath`, `SaveDBFrom`, `ReleaseSnapDBs`;
wal-link, 2026-11-19). -/
abbrev snapDirAddr [GooseExts] [GoGlobalContext] [GoSemanticsFunctions] (ss : Loc) : Loc :=
  structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter go!"dir" ss

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`ss`'s remaining field, read-only** (claim #34, 2026-11-23, approved by the owner via the
coordinator, option (a): defined, until then opaque): the `fsyncDir` field holds the package function
`fsyncSnapDir`, the value `snap.New` stores (`snapshotter.go:34-43`: `&Snapshotter{lg, dir, fsyncDir:
fsyncSnapDir}`) and `SaveDBFrom` calls on the directory (`s.fsyncDir(s.dir)`, `db.go`). Nothing writes the
field after `New` (it is unexported, and the package writes it nowhere else). -/
def snapshotterRO (ss : Loc) : IProp GF :=
  iprop(structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter
      go!"fsyncDir" ss ↦□
    functions _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.fsyncSnapDir [])

instance snapshotterRO_persistent (ss : Loc) : Persistent (snapshotterRO (GF := GF) ss) := by
  unfold snapshotterRO; infer_instance

/-- **`ss` is a snapshotter of the directory `sd`** (persistent; see the file header): its `dir`
field `sd` (wal-link, 2026-11-19), a snapshot directory of etcd's (`cfg.SnapDir()` of some data
directory: `bootstrapSnapshot`'s `snap.New(cfg.Logger, cfg.SnapDir())`, the only snapshotter etcd
makes, `server/etcdserver/bootstrap.go:252`), its logger a zap logger (`zapLoggerOk`; premise fixes 6:
`SaveDBFrom` logs through it; `snap.New(lg, dir)` stores `lg`, nil replaced by `zap.NewNop()`). -/
def isSnapshotter (ss : Loc) (sd : GoString) : IProp GF :=
  iprop(□ snapshotterRO ss ∗ snapDirAddr ss ↦□ sd ∗ ⌜∃ dd, sd = config.snapDirOf dd⌝ ∗
    ∃ lg : Loc, snapLgAddr ss ↦□ lg ∗ zapLoggerOk lg)

/-- **The snapshotter `ss`'s directory reads** (opaque, a named premise about the program's
environment; D22 receiver epochs, S8d, 2026-10-24): listing `ss`'s directory does not fail
(`DBFilePath`'s `fileutil.ReadDir`), and a `.snap.db` file the program holds there is found. The
premise excluding the failure is `storage.snapOpensOk`. -/
opaque dirReadOk (ss : Loc) : Prop

/-- **The program's right to the snapshot directory at the paths `p`, at the claim's directory `J` and history `h`** (restart S6a, M1, approved by
the user 2026-11-13 via etcd-grove-81; claim #34, 2026-11-23, approved by the owner via the coordinator:
a file-system claim, until then `∀ γd, |==> snapDirIs p γd` over the opaque `snapDirIsRO`, which `bootOk`
alone gave). `p` is the paths of a directory `sd`'s database snapshots (`p = snapDBPath sd`), and the right
is the file extension's whole claim on every name of `sd` but those `snapDirNames` lists (`db`, the
backend's file, and every index's `<16 hex>.snap.db`, whose claims go to the backend and to `snapFreeAll`),
with shares of `sd`'s path and of its root's call permission, at the program's file-extension instances.
`bootstrapSnapshot` carves it out of the snapshot directory it makes (`bootSnap.snapDir_carve`), and
`snapDir_init` puts it in the directory's invariant for good (`snapDirInvH`, `Proof/.../rafthttp/Net.lean`).

What it makes true. The claims of a directory are disjoint (the extension's `NamesCoh.disj`), so while the
invariant holds this claim no one else holds a claim on any name of `sd` outside `snapDirNames`: no
proof can have created, or can create, a file under a non-canonical `.snap.db` name (`5.snap.db`, 19
digits, uppercase hex) or a `tmp*` name there. So `ReleaseSnapDBs`'s removal of such entries and
`SaveDBFrom`'s temporary file are steps on names only the invariant claims; and a second invariant over
`sd` would need a second copy of the claim, so the directory's invariant is one per directory (M1). The
claim's history `h` is free (the axioms that act on these names inside the invariant update it) but for one
fact: **no entry of the claim but `.touch` is a directory, in any crash** (F1, 2026-12-04, coordinator-E's OK on
#50 7402337024, the form of #50 7402686018; ledger 2026-12-04): at some committed bound `n` (`osCommitLb n`), every
crash keeping the claim's entries below `n` (`backend.CrashLeaves`'s body, written out: the snapshot after the last
kept entry writing the name, `valAfter`; what `RegionCrashed` concludes of a crash) leaves no such name a
directory; with the claim's coherence (`HistCoh`, `K` all of them) the current entries are none. Not over every
`K`: the extension may reuse a removed directory's inode, whose claim keeps that directory's old entries. `.touch`,
the `TouchDirAll` probe's name, is left out: `RemoveMatchFile`'s matchers never remove it, and a probe of a
`.touch` directory fails (`EISDIR`) without changing it. etcd never creates a directory inside `member/snap`:
`SaveDBFrom` writes a temporary file and links it (`snap/db.go:39-98`), `ReleaseSnapDBs` only removes entries (it creates none)
(`snap/snapshotter.go:45-72`), `bootstrapSnapshot`'s `TouchDirAll` probe writes and removes the file `.touch`
(`fileutil.go`'s `IsDirWriteable`), and its `RemoveMatchFile` calls only remove. It is what lets
`RemoveMatchFile`'s `os.Remove` of a non-canonical name be proved over this claim alone
(`bootstrapSnapDirClean.spec`): an `rmdir` step needs a claim on the removed directory's own names, which no one
holds. A first start establishes it by carving the fresh, empty directory (`bootSnap.snapDir_carve`: `TouchDirAll`
committed every entry of the claim but `.touch`'s), a crash from the old generation's claim (`snapDir_crash.law`:
a crash's fresh claim has no entries, `n = 0`).

**Every name of the claim is at most 255 bytes, in any crash** (F1 option 2, phase B, 2026-12-04, coordinator-E's
OK on #50 7426054433; ledger 2026-12-04), in the no-directory fact's form: every crash keeping the claim's entries below
`n` leaves no name longer than 255 bytes holding anything; with the claim's coherence (`HistCoh`) no current entry's
name is. It is what lets `RemoveMatchFile`'s `filepath.Join(sd, name)` of a name `ReadDir` returns be proved
(`filepath.Join.spec` bounds the joined length): the names outside the claim are `snapDirNames`, short. True of Go:
the names etcd writes in this claim are `os.CreateTemp(s.dir, "tmp")`'s temporary files (`snap/db.go:40`: `tmp`
and a decimal number) and the probe's `.touch`; the canonical `%016x.snap.db` names are not this claim's; and ext4 on
the stock-ext4 configuration refuses a path component over 255 bytes (`ENAMETOOLONG`, `TestNoIoErrNameTooLong`,
`examples/osfs/semantics/assumption_no_io_err.go`), so no longer name ever exists there. At the committed bound, as the
no-directory fact, so that a first start's carve establishes it (the claim of a reused inode keeps old entries).

(F1 option 2, 2026-12-04, #50 7422122844) At the claim's directory `J` and history `h`: `snapDirOwnAt p J h`, which
the snapshot directory's invariant pins while a restart's prefix cleans the directory (`snapDirInvK`'s arm,
`Proof/.../rafthttp/Net.lean`); `snapDirOwn p` is it at some `J h`. -/
def snapDirOwnAt (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  backend.onFs iprop(∃ (sd : GoString) (R : Fs.Roots) (q qc : Qp) (n : Nat),
    ⌜p = snapDBPath sd⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗ Fs.osNames J (.except snapDirNames) (DFrac.own 1) h ∗
    Fs.osCommitLb n ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except snapDirNames).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except snapDirNames).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

/-- (row 6b-2, 2026-12-19, #98) **`snapDirOwnAt`'s body over the names outside `xs`**: the claim on every name of the
snapshot directory but `xs`, with `snapDirOwnAt`'s two facts over those names. `snapDirOwnAt` is it at `snapDirNames`
(`snapDirOwnAt_X`, `rfl`); `snapDirOwnAtC` at `snapDirNames ++ backend.defragTmpList`. -/
def snapDirOwnAtX (xs : List GoString) (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  backend.onFs iprop(∃ (sd : GoString) (R : Fs.Roots) (q qc : Qp) (n : Nat),
    ⌜p = snapDBPath sd⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗ Fs.osNames J (.except xs) (DFrac.own 1) h ∗
    Fs.osCommitLb n ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

theorem snapDirOwnAt_X (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) :
    snapDirOwnAt (GF := GF) p J h = snapDirOwnAtX snapDirNames p J h := rfl

/-- (row 6b-2, 2026-12-19, #98) **The snapshot directory's claim without the defragmentation's temporary names**
(`snapDirOwnAtX` at `snapDirNames ++ backend.defragTmpList`): what the snapshot directory's invariant holds once a
restart's prefix has ended (`snapDirInvK`'s open arm, `Proof/.../rafthttp/Net.lean`); the names `os.CreateTemp`
gives the defragmentation's copy (`db.tmp.<uint32>`) are the defragmentation cell's (`defragTmpOwn`). -/
def snapDirOwnAtC (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  snapDirOwnAtX (snapDirNames ++ backend.defragTmpList) p J h

/-- the defragmentation cell's share of the snapshot directory's names; with `snapDirOwnAtC`, `snapDirOwnAt`'s whole
claim -/
def defragTmpOwn (sd : GoString) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (q qc : Qp) (J : Fs.Ino) (h : Fs.NamesH) (n : Nat),
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗ Fs.osNames J (.only backend.defragTmpList) (DFrac.own 1) h ∗
    Fs.osCommitLb n ∗
    ⌜∀ b, b ∈ backend.defragTmpList → ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) →
       ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ b, b ∈ backend.defragTmpList → ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) →
       h.valAfter J K b ≠ none → b.length ≤ 255⌝)

/-- (row 6b-2, 2026-12-19) **The name part of `snapDirOwnAtX xs`**: the claim on the directory `J`'s names outside
`xs` at history `h`, a commit bound `n`, and `snapDirOwnAtX`'s two facts at `n` (no name of it but `.touch` a
directory in any crash keeping the committed entries; every name holding something at most 255 bytes). It is
`snapDirOwnAtX`'s last three conjuncts without the invariants and the path and call shares, so it is timeless: it is
what crosses the later when the snapshot directory's invariant is opened at the restart prefix's end
(`snapDirPublish`). -/
def snapDirNamesX (xs : List GoString) (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  backend.onFs iprop(∃ (n : Nat), Fs.osNames J (.except xs) (DFrac.own 1) h ∗ Fs.osCommitLb n ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

/-- **The program's right to the snapshot directory at the paths `p`** (`snapDirOwnAt`'s docstring): at some directory
and history. -/
def snapDirOwn (p : w64 → GoString) : IProp GF :=
  iprop(∃ (J : Fs.Ino) (h : Fs.NamesH), snapDirOwnAt p J h ∗
    -- (2026-12-28) no leftover probe file: a first start's `TouchDirAll` removed its own
    ⌜∀ i : Fs.Ino, h.cur !! go!".touch" ≠ some (.file i)⌝)

/-- (hNS H3, 2026-12-07) **`snapDirOwnAt` at the fraction `q0` of the claim on the directory's names**: a first start's
crash-mode `bootstrap` gives code half of it (`bootOkK`'s crash-mode `Hsdo`), the keep slot's data row keeping the other
half. `snapDirOwnAt` is `q0 = 1` (`snapDirOwnAt_Q`, `rfl`). -/
def snapDirOwnAtQ (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) (q0 : Qp) : IProp GF :=
  backend.onFs iprop(∃ (sd : GoString) (R : Fs.Roots) (q qc : Qp) (n : Nat),
    ⌜p = snapDBPath sd⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗ Fs.osNames J (.except snapDirNames) (DFrac.own q0) h ∗
    Fs.osCommitLb n ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except snapDirNames).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except snapDirNames).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

theorem snapDirOwnAt_Q (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) :
    snapDirOwnAt (GF := GF) p J h = snapDirOwnAtQ p J h 1 := rfl

/-- (row 6b-2, 2026-12-19) **`snapDirOwnAtQ`'s body over the names outside `xs`** (as `snapDirOwnAtX`):
`snapDirOwnAtQ` is it at `snapDirNames` (`snapDirOwnAtQ_X`, `rfl`). -/
def snapDirOwnAtQX (xs : List GoString) (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) (q0 : Qp) : IProp GF :=
  backend.onFs iprop(∃ (sd : GoString) (R : Fs.Roots) (q qc : Qp) (n : Nat),
    ⌜p = snapDBPath sd⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗ Fs.osNames J (.except xs) (DFrac.own q0) h ∗
    Fs.osCommitLb n ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

theorem snapDirOwnAtQ_X (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) (q0 : Qp) :
    snapDirOwnAtQ (GF := GF) p J h q0 = snapDirOwnAtQX snapDirNames p J h q0 := rfl

/-- (hNS H3) **`snapDirOwn` at the fraction `q0`** (`snapDirOwnAtQ`); `snapDirOwn` is `q0 = 1` (`snapDirOwn_Q`,
`rfl`). -/
def snapDirOwnQ (p : w64 → GoString) (q0 : Qp) : IProp GF :=
  iprop(∃ (J : Fs.Ino) (h : Fs.NamesH), snapDirOwnAtQ p J h q0 ∗
    ⌜∀ i : Fs.Ino, h.cur !! go!".touch" ≠ some (.file i)⌝)

theorem snapDirOwn_Q (p : w64 → GoString) : snapDirOwn (GF := GF) p = snapDirOwnQ p 1 := rfl

/-- **A new generation's right on the snapshot directory `sd`, before the crash law** (F1, 2026-12-04, etcd-grove-03's
OK on #50 7402458574): `snapDirOwn`'s body at the crashed history `V`'s own claim on `sd`'s directory `J`
(`namesOf V J`, nothing logged), without the no-directory fact, which only the old generation's claim and the crash
give (`snapDir_crash_law_holds` turns this into `snapDirOwn`). -/
def snapDirOwnRaw (sd : GoString) (J : Fs.Ino) (V : Fs.Hist) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (q qc : Qp),
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗
    Fs.osNames J (.except snapDirNames) (DFrac.own 1) (Fs.namesOf V J (.except snapDirNames)))

/-- (row 6b-2, 2026-12-19) **`snapDirOwnRaw`'s body over the names outside `xs`** (as `snapDirOwnAtX`):
`snapDirOwnRaw` is it at `snapDirNames` (`snapDirOwnRaw_X`, `rfl`). -/
def snapDirOwnRawX (xs : List GoString) (sd : GoString) (J : Fs.Ino) (V : Fs.Hist) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (q qc : Qp),
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗
    Fs.osNames J (.except xs) (DFrac.own 1) (Fs.namesOf V J (.except xs)))

theorem snapDirOwnRaw_X (sd : GoString) (J : Fs.Ino) (V : Fs.Hist) :
    snapDirOwnRaw (GF := GF) sd J V = snapDirOwnRawX snapDirNames sd J V := rfl

instance isSnapshotter_persistent (ss : Loc) (sd : GoString) :
    Persistent (isSnapshotter (GF := GF) ss sd) := by
  unfold isSnapshotter; infer_instance

/-- `m`'s `closeC` field, read-only (see the file header; opaque until 2026-11-19). -/
def msgCloseRO (m c : Loc) : IProp GF :=
  iprop(structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message go!"closeC" m ↦□ c)

/-- **`m`'s `closeC` is `c`** (persistent; D22 S-h; see the file header). -/
def msgCloseC (m c : Loc) : IProp GF := iprop(□ msgCloseRO m c)

instance msgCloseC_persistent (m c : Loc) : Persistent (msgCloseC (GF := GF) m c) := by
  unfold msgCloseC; infer_instance

end defs

section msgDefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What the exact-size reader's `Close` returns** (F2b-1, 2026-12-05; `examples/axiomcx/pipeclose`):
`pkg/ioutil`'s `exactReadCloser.Close` returns `rc.Close()`'s error (the pipe reader's: `nil`,
`io.rcCloseOk`), then `ErrShortRead` if fewer than the total bytes were read, else `nil`. `ErrShortRead`
is `fmt.Errorf("ioutil: short read")`, which without a verb is `errors.New`: an `*errors.errorString`
whose `Error()` returns its message. -/
def closeErr (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ ∃ (x : Loc) (msg : GoString),
    ⌜err = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x⌝ ∗
    □ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
      WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
        go!"Error" #x)) (Val #())) {{ Φ }})

/-- `m`'s fields, read-only (see the file header; opaque until 2026-11-19, when `CloseWithError` was
translated and proved): the raft message `ml`; the total size, not negative; the reader, an
exact-size wrapper whose complete streams are `rc`'s and whose `Close` returns `snap.closeErr` (F2b-1,
2026-12-05: `nil`, or `ioutil.ErrShortRead` after a short stream, an `*errors.errorString`); `closeC`, a
channel of booleans whose receives carry nothing (`isChanBag` at `True`); and (prove-grpcsmall,
2026-11-20) the raft message `ml` itself, read-only at some content (`NewMessage`'s read-only
argument, which the promoted getters read). `NewMessage` makes it
(its trust-boundary axiom, `Proof/.../snap/NewMessage.lean`). -/
def msgRO (m ml : Loc) (rc : GoInterface) : IProp GF :=
  iprop(structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message go!"Message" m ↦□ ml ∗
    (∃ tsz : w64, structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message
      go!"TotalSize" m ↦□ tsz ∗ ⌜0 ≤ sint.Z tsz⌝) ∗
    (∃ (rd : GoInterface) (ri : GoInterfaceOk),
      structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message
        go!"ReadCloser" m ↦□ rd ∗ ⌜rd = GoInterface.ok ri⌝ ∗
      □ (∀ Φ : List w8 → Prop, backend.readerStreams rc Φ -∗ backend.readerStreams rd Φ) ∗
      □ {{ (True : IProp GF) }}
          (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
        {{ (err : GoInterface), RET #err; closeErr err }}) ∗
    (∃ (c : Loc) (γc : ChanNames),
      structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message go!"closeC" m ↦□ c ∗
      isChanBag γc c (V := Bool) (fun _ => iprop(True))) ∗
    (∃ st : MsgSt, msgOwn ml DFrac.discard st))

/-- **`m` is a `*snap.Message` of the raft message `ml` and the reader `rc`** (persistent; see the
file header). -/
def msgIs (m ml : Loc) (rc : GoInterface) : IProp GF := iprop(□ msgRO m ml rc)

instance msgIs_persistent (m ml : Loc) (rc : GoInterface) :
    Persistent (msgIs (GF := GF) m ml rc) := by
  unfold msgIs; infer_instance

end msgDefs

end snap
end EtcdGrove
end Perennial
