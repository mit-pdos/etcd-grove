# B4 S1: widening `bootstrap.wp_proof_dist`'s precondition to a first start's leftovers (DRAFT, 2026-12-04)

Agent B4-2 of etcd-grove-03. **Nothing here is applied to a trusted file.** The user approved the direction on
2026-12-04 and sees this exact text before it lands; the Go claim (§3) goes to Upamanyu. The definitions it names
are in `Proof/go_etcd_io/etcd/server/v3/etcdserver/BootLeft.lean` (defs tier, compiled at 4d46736815, used by nothing yet) and
`Spec/go_etcd_io/bbolt/ApiInitLeft.lean` (bbolt's API, sealed vocabulary: an additive API change,
`etc/api/bbolt.txt`). Go: etcd fork `d60ae0595` (`/shared/tmp/b4go/etcd`), bbolt fork `c7bf5a9`.

## 1. The definition (`BootLeft.lean`)

```lean
def namesIn (h : Fs.NamesH) (l : List GoString) : Prop := ∀ b, (h.cur !! b).isSome → b ∈ l

def touchLeft (h : Fs.NamesH) : IProp GF :=           -- `.touch`: nothing, or a file with any contents
  iprop(⌜h.cur !! go!".touch" = none⌝ ∨ ∃ i, ⌜h.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False)

def dbLeft (i : Fs.Ino) (blank : Bool) : IProp GF :=  -- `member/snap/db`, every byte durable
  iprop((⌜blank = false⌝ ∗ ∃ (m : Fs.OsMeta) (bs : List w8), Fs.osMeta i (DFrac.own 1) m ∗
      Fs.osBytes i 0 (DFrac.own 1) (bs.map Fs.durB) ∗
      ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧ bbolt.initLeft bs⌝) ∨
    ∃ D : bbolt.Data, bbolt.fileHoldsMDur i D ∗
      ⌜blank = true ∨ D = ∅ ∨ D = (∅ : bbolt.Data).insert schema.metaName ∅⌝)

def snapLeft (js) (hs) (blank) := ⌜namesIn hs [".touch", "db"]⌝ ∗ touchLeft hs ∗
    (⌜hs.cur !! "db" = none⌝ ∨ ∃ i, ⌜hs.cur !! "db" = some (.file i)⌝ ∗ dbLeft i blank) ∗
    -- (B4 S7, 2026-12-04: Frans; Upamanyu #50) crash-stable: no name outside snapDirNames a directory
    ⌜∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J')⌝
def memberLeft (hm) (blank) := ⌜namesIn hm [".touch", "snap"]⌝ ∗ touchLeft hm ∗
    (⌜hm.cur !! "snap" = none ∧ blank = false⌝ ∨
     ∃ js hs, ⌜hm.cur !! "snap" = some (.dir js)⌝ ∗ Fs.osNames js (.except []) (DFrac.own 1) hs ∗ snapLeft js hs blank)
def dataLeft (h) (blank) := ⌜namesIn h [".touch", "member"]⌝ ∗ touchLeft h ∗
    (⌜h.cur !! "member" = none ∧ blank = false⌝ ∨
     ∃ jm hm, ⌜h.cur !! "member" = some (.dir jm)⌝ ∗ Fs.osNames jm (.except []) (DFrac.own 1) hm ∗ memberLeft hm blank)

-- (B): C-I3's `walAreaUnsaved` restated over the history and narrowed: Create's WAL, nothing purged, not torn
def walAreaBlankA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok)) ∗
    ∃ (id cid : w64), walFilesR a id cid walFresh [])

-- `memberAreasFresh`'s data part with `dataLeft h blank` in place of `∀ b, h.cur !! b = none`
def dataAreaLeftA (a : WalA GF) (d : GoString) (blank : Bool) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH), ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ dataLeft h blank)))

def memberAreasLeft (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, (walAreaFreshA a (srvWalDirOf d) ∗ dataAreaLeftA a d false) ∨
                       (walAreaBlankA a (srvWalDirOf d) ∗ dataAreaLeftA a d true))

def wal.bootResLeftD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ memberAreasLeft cfg.DataDir')

theorem wal.bootRes_bootResLeftD (cfg) : wal.bootRes (GF := GF) cfg ⊢ wal.bootResLeftD cfg   -- proved
```

and in bbolt's API (`ApiInitLeft.lean`, sealed over `Open/InitImage.lean` and `DB__validMetaOverPages.lean`):

```lean
@[no_expose] def initLeft (bs : List w8) : Prop := initPartial bs ∧ ∀ k < 2, ¬ metaOverPages bs k
-- initPartial bs := bs.length ≤ 16384 ∧ ∀ i b, bs[i]? = some b → b = W8 0 ∨ initImg[i]? = some b
```

**Narrowness, disjunct by disjunct** (each is a state some crash inside `NewServer` reaches, `notes/etcd-crash-b4.md` §1):
- names in `d` / `member` / `member/snap`: exactly what `TouchDirAll` (`bootstrap.go:63,67,243`), its probe
  (`fileutil.go:36-45`) and `OpenBackend` (`storage/backend.go:82`, path `member/snap/db`) create. The WAL is in its
  own root (`srvWalDirOf d`), so no `member/wal`. No `tmp*`, `db.tmp*`, `*.snap`, `<k>.snap.db`: nothing writes
  them before a first `Save` (`bootstrapSnapshot` would remove the first three anyway).
- `member`/`snap` absent only at `blank = false`: `Create` (the WAL) runs after all three `TouchDirAll`s, each of which
  syncs the parent (`fileutil.go:54-80`), so a blank WAL implies both directories durable.
- `db` at `blank = false`: created by `bolt.Open` (`O_CREATE`; empty file = `fileHoldsMDur i ∅`, `boltImage` admits the
  empty list), interrupted `init` (`initLeft`), or initialized (`∅`), or after `CreateMetaBucket`'s commit
  (`schema/cindex.go:30`) the meta bucket alone: the hooks' `UnsafeSave` writes nothing at index 0
  (`schema/cindex.go:84,102`), no `SetConfState` before the apply loop, and `bootstrapCluster`/`bootstrapStorage`
  write no backend before `Create` (`bootstrap.go:231-240, 425-460`). Membership and store buckets come after
  `Create` (`Finalize` `:560`, `server.go` ~345-440).
- `db` at `blank = true`: any database (the apply thread and the store buckets); an interrupted `init` is not in it
  (`init` only runs at the first `Open`, before `Create`; after `removeBackendDurably` the next `Open` is again before
  `Create`).
- the WAL at `blank = true`: history `[]` (`walOpenedH … walFresh []` is what `Create` gives, `WalApi.lean:751`),
  not torn and nothing purged (`walFilesR`). A torn first `Save` is excluded on purpose (S2/S6).

## 2. The trusted text, before and after

**Narrowing (B4 S7, 2026-12-04; approved by Frans, Upamanyu OK on #50).** `snapLeft` takes the snapshot directory's
inode `js` and gains the conjunct above: in no crash-kept state of the claim's history (`NamesH.valAfter js K b`, any
`K`) is a name outside `snap.snapDirNames` a directory. Before: `snapLeft (hs) (blank)` with the first three
conjuncts. It only narrows the precondition (fewer states admitted); Go: no first-start step creates a directory in
`member/snap` (`TouchDirAll` makes `member/snap` itself, `IsDirWriteable` a file, bbolt `Open` the file `db`). The
fresh case (`wal.bootRes_bootResLeftD`) builds no `snapLeft` (member absent) and is unchanged.

**Base of the before/after:** GitHub `lean` `2914b48601` (re-fetched 2026-12-04 just before writing): neither
`Spec/.../etcdserver/bootstrapDist.lean`, its proof file, nor `NewServerDistCanonical.lean` differs there from this
branch's base `ce75a30cbc`; the quoted lines are `lean`'s text (`bootstrapDist.lean:77`, `NewServerDistCanonical.lean:588`).

**Composition with #84 and #85.** The widening is one slot of the precondition, `wal.bootRes cfg` ↦
`wal.bootResLeftD cfg`, and `wal.bootResLeftD` is a standalone named definition (`BootLeft.lean`), so it applies to
whatever text owns the axiom. #84 narrows the axiom elsewhere (the round-tripper contract, so that it no longer
trusts `/members` answers): the two touch disjoint conjuncts and the post, and commute; whichever lands second
re-applies its one line. Under #85 (proving `bootstrap`'s dist contract outright) the axiom goes, and the widening
becomes a proof obligation instead of trust: the proved spec takes `wal.bootResLeftD` (or proves the fresh one and
this one as its corollary over §3's Go steps: `Unsaved` on Create's WAL, `removeBackendDurably`, `Discard`,
`Open` over `dbLeft`, `CreateBucketIfNotExists`, `Validate`), and `wal.bootRes_bootResLeftD` keeps every fresh-start
caller unchanged. If #85 lands first, S1's §2.1 is not needed at all; §1's definitions are still what B4-F's crash
side must produce.

**Case (C), an unnamed blank WAL (B4 S17, 2026-12-04; approved by Frans 2026-12-04, Upamanyu's OK on conditions, #50 7416967665: a widening of the 2026-12-04 text, interim until #85's proof of the fresh branch;
`/shared/tmp/coord-03/wn1-walnamed.md` Q4).** A crash in `wal.Create`'s window between its rename and the parent's
fsync leaves a blank WAL whose name AbsDisk does not count durable (`walCrash` keeps `named = false`, `walDurFresh`
has `named := false`), and `Create`'s error-after-rename arm (`cleanupWAL`, `dir.broken.*`) leaves one moved aside: no
source for case (B)'s `walNamed`. Case (C) pairs such a WAL with the data directory's pre-`Create` leftovers
(`dataAreaLeftA a d false`: with an unnamed WAL `Exist` may answer `false`, and then nothing removes `db`, so `db`
must be at a pre-`Create` shape; WN-1 Q1 refutes pairing it with `true`). Go: `Exist` true → `Unsaved` true →
`removeBackendDurably` → `Discard` (no name needed) → fresh branch; `Exist` false → the fresh branch over a pre-`Create`
`db`, case (A)'s run (`Create` removes a `wal.tmp`; a `wal.broken.*` stays, a name `walAreaRes` covers: every
`nm.<sfx>` of a WAL name, `BrokenSlot`). The axiom's text is unchanged; its docstring gains
one sentence for the case.

Before (`BootLeft.lean`):
```lean
def memberAreasLeft (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF,
    (walAreaFreshA a (srvWalDirOf d) ∗ dataAreaLeftA a d false) ∨
    (walAreaBlankA a (srvWalDirOf d) ∗ dataAreaLeftA a d true))
```
After:
```lean
def walAreaUnnamedA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok)) ∗
    ∃ (id cid : w64),
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗
        WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        ⌜walFilesFactsC id cid walFresh [] d ∧ d.cut = 0⌝ ∗ □ (WalFs.walTornI a.dir i -∗ False))))

def memberAreasLeft (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF,
    (walAreaFreshA a (srvWalDirOf d) ∗ dataAreaLeftA a d false) ∨
    (walAreaBlankA a (srvWalDirOf d) ∗ dataAreaLeftA a d true) ∨
    (walAreaUnnamedA a (srvWalDirOf d) ∗ dataAreaLeftA a d false))
```
(`walAreaUnnamedA` is `walAreaBlankA` with `walFilesR a id cid walFresh []` unfolded and `WalFs.walNamed a.dir i`
dropped; `walFilesR` and `walAreaBlankA` are unchanged.) Docstring sentence added to `bootstrap.wp_proof_dist`
(`Proof/.../bootstrapDist.lean`): "A third case, a blank WAL whose name may not be durable (`walAreaUnnamedA`, a
crash in `Create`'s rename-to-fsync window or its error-after-rename arm) with the data directory's pre-`Create`
leftovers: `Exist` true takes the blank-WAL path above (`Discard` needs no durable name), `Exist` false the fresh one
over a pre-`Create` `db`, whose `Create` removes a `wal.tmp` (a `wal.broken.*` stays, as after a fresh start's
`cleanupWAL`)." (B4 S18, 2026-12-04, docstring only, caveat 3 of `notes/axiom-review/b4-bootstrap-dist-three-case.md`,
verdict SOUND WITH CAVEATS) "or its error-after-rename arm" became "or after one of its two error-after-rename arms:
`cleanupWAL`'s, which moves the WAL aside to `wal.broken.*`, and `renameWAL`'s `OpenDir` failure after a successful
rename (`wal.go:376-379`), which `Create` returns before the `cleanupWAL` defer is installed, leaving the WAL at `dir`".

### 2.1 `bootstrap.wp_proof_dist` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean:77`)

Before:
```lean
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      wal.bootRes cfg ∗
```
After:
```lean
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      -- (B4 S1, 2026-12-04) a first start's leftovers: the WAL area fresh or holding Create's blank WAL, the data
      -- directory holding what a crash inside an earlier first start left (`BootLeft.lean`)
      wal.bootResLeftD cfg ∗
```
Everything else unchanged: premises, the rest of the precondition, the post (`err ≠ nil ∨ bootOk …`). Imports: the
spec file adds `public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft`. The header's bullet "a fresh WAL
area (`wal.bootRes`)" becomes "a fresh WAL area or one holding a blank WAL, and the data directory's first-start
leftovers (`wal.bootResLeftD`)", and the axiom's docstring (`Proof/.../bootstrapDist.lean:115`) gains §3's paragraph.
Users: `bootstrap.specDist_of_spec` (`dist/BootDist.lean`) and every caller pass `wal.bootRes` today: they apply
`wal.bootRes_bootResLeftD` (one line each; `BootDist.lean`'s derivation from `bootstrap.spec` no longer goes through
unless `bootstrap.spec` widens the same way: then the axiom stops being "`bootstrap.spec` at the dist shape", and
`specDist_of_spec` is restated or dropped; see §5).

### 2.2 `hNS`'s fresh arm (`NewServer.crashAware_dist.law`, `NewServerDistCanonical.lean:588`; a `.law`, class (a))

Before: `iprop(⌜kr = srvKeyF ρ⌝ ∗ wal.bootResK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗ srvKeepInv … ∗ srvKeepPh γph ½ (.first false false false))`

After: `wal.bootResK cfg` → `wal.bootResLeftK cfg`, where (the WAL area's crash token in the keep slot, as `walAreaFreshK`):
```lean
def walAreaBlankK (dir : GoString) : IProp GF :=      -- walAreaBlankA's body at some area, without `walCrashTok`
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗
    ∃ (id cid : w64), walFilesRK a id cid walFresh [])   -- B4 S4: was walFilesR (the disk fragment now in the slot)
def dataAreaLeft (d : GoString) (blank : Bool) : IProp GF :=   -- dataAreaFresh with `dataLeft`
  iprop(∃ S ok has R j h, ⌜cleanAbsPath d ∧ d.length < 4096⌝ ∗
    (letI := S; letI := ok; letI := has
     iprop(Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) j ∗
      Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames j (.except []) (DFrac.own 1) h ∗ dataLeft h blank)))
def wal.bootResLeftK (cfg) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    ((walAreaFreshK (srvWalDirOf cfg.DataDir') ∗ dataAreaLeft cfg.DataDir' false) ∨
     (walAreaBlankK (srvWalDirOf cfg.DataDir') ∗ dataAreaLeft cfg.DataDir' true)))
```
(B4 S4, 2026-12-04: `walAreaFreshK` also loses `WalFs.walAbsent a.dir`, and `walFilesRK` is `walFilesR` without
`WalFs.walDiskAtI a.dir i d`: both fragments are the keep slot's `walNoSaveF` row; packet §3. §2.1 unchanged.)
(`wal.bootResK` keeps its two areas at separate instances, unlike `wal.bootRes`; the K form follows it. S3 adds these
beside `wal.bootResK` and `wal.bootResK ⊢ wal.bootResLeftK`.) `NewServer.specArmF_dist` (today's arm, rows in the
triple) can keep `wal.bootRes` (the triple's own caller is a fresh start) or take `wal.bootResLeftD`; it is not
needed by B4-F.

## 3. What it now claims of Go, and why Go meets it

Given the WAL area fresh (a `wal.tmp` leftover allowed) or holding exactly what `wal.Create` wrote, and the data
directory holding at most `member/`, `member/snap/`, `.touch` probes and a `member/snap/db` that (with no WAL) is
absent, an interrupted bbolt `init`, the empty database or the meta bucket alone (and with the blank WAL any bbolt
database), `bootstrap` takes the first-start branch and either returns an error or returns the same `bootOk` as on
fresh areas: a new member over a backend with an empty meta bucket and a new WAL. Why: with a blank WAL, `wal.Exist`
is true (`wal/util.go:36`), `Unsaved` reads `Create`'s three records (CRC, metadata, snapshot at index 0) and then
the preallocated zeros as `io.EOF` (`unsaved.go:36-94`) and returns `(true, nil)`; `removeBackendDurably`
(`bootstrap.go:285`) removes `db` (or finds none) and syncs `member/snap`; `Discard` (`unsaved.go:103`) renames the
WAL to `wal.tmp` and syncs; `haveWAL = false` (`bootstrap.go:76-100`). Now the WAL is absent in both cases.
`TouchDirAll` accepts existing directories and syncs their parents (`fileutil.go:50-61`), `IsDirWriteable` truncates
and removes any `.touch`. `bootstrapSnapshot`'s removals match none of the leftovers. `bootstrapBackend`
(`bootstrap.go:308`): bbolt's writable `Open` initializes an `initLeft` file again (`needsInit`, bbolt `c7bf5a9`;
`TestOpen_InterruptedInit`, `issues/bbolt-init-not-crash-safe.md`) and opens a database file as it is;
`CreateMetaBucket` is `CreateBucketIfNotExists` (`backend/batch_tx.go:137`), so an existing empty meta bucket is
the same result; `beExist` makes `schema.Validate` run (`:345`), which on no storage version and term 0 warns and
returns `nil` (`schema/schema.go:35-44,92-107`); `recoverSnapshot` is skipped (no WAL). The rest of the fresh
branch reads nothing of the leftovers (`Finalize` with no WAL only sets the id and the backend, `:560-563`;
`databaseFileMissing` runs only with a WAL). `Create` removes a `wal.tmp` (`wal.go:141-147`). So the backend after
`bootstrap` holds the same data as on a fresh start, and the WAL is a new one.

**B4 S20 (2026-12-04), the slot row's pairing (internal; no trusted text changes).** `memberAreasLeft` pairs a fresh
WAL area only with `dataLeft _ false`. Choice (i) of the two: the slot's WAL row `walNoSaveF h blank` (`SrvKeep.lean`)
now says (1) no WAL in the directory only at `blank = false` (`⌜o = none ∧ blank = false⌝`), (2) its named arm holds
a WAL (`⌜o.isSome ∧ blank = true⌝ ∗ walNamed`), (3) the area root's `dirDurable h.r` (persistent). Go meets (1):
`removeBackendDurably` (`bootstrap.go:285`, `db` removed, `member/snap` synced) runs before `Discard`'s rename
(`unsaved.go:103`), so at the rename `db` is durably gone and the data row's flag can flip back to false. (2) is what
the arm meant (a named WAL is in the directory), and a named WAL survives a crash (`walDiskAt_crash_named_keep`), so
the named arms give no fresh area; (3) holds from the slot's allocation (every area case carries it) and is
persistent. The unproved named laws whose meaning this changes, statements untouched: `memberFirstCrashF0.law`
(its proof must keep the row: the flip at `Discard` is new work, against `dbKeepF`), `walNotTornBoot.law` (over the
row; weaker premises are not involved: the row only gains facts). Choice (ii) (`dataLeft _ true` with `db` gone ⊢
`dataLeft _ false`) needed the same row fact, `db` gone when the WAL is absent, and a lemma besides.

## 4. Adversarial review (the `axiom` skill, compact: by reading, no counterexample program)

**Verdict: survives the attacks tried** (2026-12-04, budget-limited: no Go test or Lean counterexample was attempted,
since no attack produced a candidate panic). R1 and R2, open at S1, are settled below (B4-3): no change.

| # | Attack | Why it fails |
|---|---|---|
| 1 | Blank WAL on which `Unsaved` errors, so Go keeps it and restarts (`bootstrap.go:89-91`): post outside `bootOk` | `walFilesR … walFresh []`: `Create`'s records only, not torn (`□ (walTornI … -∗ False)`), nothing purged (`cut = 0`); `Create` synced the file before the rename (`wal.go:217,360`) and the tail is preallocated zeros, read as `io.EOF`. A torn first `Save` (the one way to reach the error arm) is excluded by the definition |
| 2 | Blank WAL with a foreign member/cluster id in its metadata | `Unsaved`/`Discard` read no metadata field; the WAL is discarded |
| 3 | `db` an interrupted `init` on which `needsInit` says false: `Open` fails, `newBackend` panics (`backend/backend.go:235`) | bbolt `c7bf5a9` `db.go:822-857`: writable, size ≤ 4 pages, every byte zero or `initImage`'s, not the whole image (the whole image has valid metas over its pages, which `initLeft` excludes), no valid meta over its pages: `true`, then `init`. `ReadAt` errors are excluded by the no-I/O-error instances (`FsNoErr`) as everywhere |
| 4 | `db` with an existing meta bucket: `CreateMetaBucket` fails | `CreateBucketIfNotExists` (`batch_tx.go:137`) |
| 5 | `db` existing makes `beExist` true: `schema.Validate` errors or `recoverSnapshot` runs | `Validate` on no storage version and term 0 returns `nil` (`schema.go:35-44,92-107`); `recoverSnapshot` only with a WAL (`bootstrap.go:330`); `databaseFileMissing` only with a WAL (`:565-571`) |
| 6 | `.touch` a directory, or a non-empty file | not a directory (`trFile`, a regular file; nothing creates a directory there); a file of any length is truncated by `WriteFile` and removed |
| 7 | a stray name in `member/snap` (`tmp*`, `x.snap`, `<k>.snap.db`) that later code reads | `namesIn` admits only `.touch` and `db` |
| 8 | `member/snap` absent with a blank WAL (`removeBackendDurably`'s `OpenDir`) | excluded (`blank = true` requires both directories); and `Remove` on a missing path returns before `OpenDir` (`bootstrap.go:287-292`) |
| 9 | a leftover `wal.tmp` (from `Discard`, or `Create` before its rename) | `Create` removes it (`wal.go:141-147`); `Discard`'s `RemoveAll` too (`unsaved.go:110`) |
| 10 | cross-world (`crossWorld` check) | no pure equation about an opaque function of a pointer: `initLeft` is a predicate on bytes, `namesIn` on a names map |
| 11 | resources created from nothing by `bootOk` (a crash token, the directories' claims) | `walAreaBlankA` carries `walCrashTok` and the root's whole call permission (½ + `walFilesR`'s ½, one key per root); the leftover directories' whole names claims are in the precondition |

- **R1 settled (B4-3, 2026-12-04): admitted; no change to §1/§2.** Go: `Create` removes a leftover `<dir>.tmp`
  before anything else (`wal.go:140-147`: `fileutil.Exist(tmpdirpath)` then `os.RemoveAll`, plus a deferred
  `RemoveAll`), and so does `Discard` (`unsaved.go:105-107`) before renaming the WAL onto it. Lean: the `wal.tmp`
  leftover is not in `walAbsent` (ghost: `walDirIs dir none`, the WAL map, `wal/Ghost.lean:553`) but in the area's
  names claim `walAreaRes` (`wal/CreateDefs.lean:149-170`): `N` holds every `nm.<sfx>` of a WAL name
  (`nm.tmp`, `tmpName`, `:62`), whose current entry is any (only `SubCover`: the program holds the claims of whatever is under it, and `ClRanked`:
  those claims acyclic, so that `RemoveAll` applies; the docstring: `nm.tmp` "holding anything", explicitly "a leftover of a `Create` a crash interrupted"), and
  `Create.spec` meets it (`Spec/.../storage/wal/Create.lean:65-70`: `Exist(dir.tmp)`/`RemoveAll(dir.tmp)` exact,
  "whatever a crash left there", ledger 2026-11-22). `walAreaFreshA` and `walAreaBlankA` both carry `walAreaRes`,
  so (A) and (B) both admit it: the `Discard`-then-crash state and the crash inside `Create` before its rename
  (the rename itself, not yet synced, may also be lost: `wal.tmp` whole and no `wal`, the same state).
- **R2 settled (B4-3, 2026-12-04): no `bootOk` row pins the backend file's txid, size or bytes; the widening
  stands as drafted.** `bootOk` (`InvBoot.lean:310-570`) speaks of the backend only through: `Hnew`
  (`backend.newPostK`, `backend/InvNew.lean:169-186`: `isBackend`, the stop channels, `bViewC … (vData P (D,
  ⟨∅, W64 0⟩))`, whose `⟨∅, W64 0⟩` is the empty write buffer, not a txid (`Model2.lean:246`), the hook, the
  reader slots, `fkCl`, claim tokens: bbolt's txid, pages and freelist are inside `isBackend`, existential);
  `BParams` (`Model2.lean:57-65`: bucket table, hook flags, limit; no file field); `Hpath`/`Hbfile` (the path's
  claim and name, not contents); and four facts on the data `D` at `bootstrap`'s return: `Hm0` (meta keys `γA.m0`),
  `HD` (Key bucket empty), `HDr` (rest buckets absent-or-empty, membership's three present and empty), `HmEmpty`
  (Meta absent or empty). Each holds of the admitted leftovers: at `blank = false` `db` is absent, `initLeft`
  (re-`init`ed to the empty database by `Open`), `∅` or the meta bucket alone and empty, so after
  `CreateMetaBucket` (`CreateBucketIfNotExists`) and `SetBackend`'s `MustCreateBackendBuckets` `D` is exactly the
  fresh start's; at `blank = true` `removeBackendDurably` removes `db` before `Open`, so `D` is a fresh file's.
  The bigger txid of a reused file is not visible in the post. (The write-back budget `N + 7 + bootWB ≤ wbInit`
  counts the backend's sessions, which are the same: `CreateMetaBucket`'s commit runs whether or not the bucket
  existed.) So no narrower `dbLeft` and no post change.

## 5. Case (D): recommendation

**D2, folded into t7's case-2 generalization; not D1.** D1 (a raft protocol law "a node's first durable record after
`StartNode` is a state record") rests on "no `MsgSnap` before the follower's first ack", which raft's model (arbitrary
incoming messages) does not give, so it would be a trusted protocol claim. D2 is a restart-contract case, internal
(class (a) if the restart contract is proved; a statement change of S5's restart contract otherwise). Proposed text,
as a disjunct of the crash law's restart side (`memberGen_crash.law`'s split, §3.3 of the design), with Go's behaviour:

```lean
-- (D) a WAL history with a snapshot record above index 0 and no state record: `Unsaved` false (unsaved.go:72),
-- `ReadAll` drops the snapshot (commit 0; the fork records `SnapDrop`), `RestartNode` on an empty log with the
-- backend's ConfState (`buildConfStateFromV3store`, bootstrap.go:140)
⌜walNoState Hs ∧ walRead Hs = some walFresh⌝ ∗ srvCrashImageRest γ ρo id dd S σ (W64 0) [] D mb M γm
  -- with `σ = walFresh`, `mb ⊆ memBoot γ.boot` (GC-1's prefix, here possibly empty), `S = RaftState.init`
```
where `walNoState Hs := ∀ o ∈ Hs, ∀ h es, o = .save h es → es = [] ∧ hsEmptyP h` (a new pure predicate beside
`walBlank`). t7 states it inside case 2's `mb` work (`mb = ∅`, `σ.commit = 0`); decide before t7 restates `specRAtK`.

## 6. The file extension's semantics

**No new semantics example is needed.** The widening makes no claim about the kernel beyond what the extension
already models and its examples cover: a crash keeps each unsynced byte old or new (`CrashFile`), which is how
`initLeft`'s bytes arise (bbolt's `init`, two `fdatasync`ed writes: `issues/bbolt-init-not-crash-safe.md`), and a
synced directory entry survives (`TouchDirAll`'s parent sync, `Discard`'s and `Create`'s renames with the parent's
sync). The claims about which bytes `Open` accepts are about bbolt's Go code (`needsInit`, a proved spec for one
direction, read at the pin for the other: §4 row 3), not about Linux. If S4 proves `dbLeft` from a crash of `init`,
it uses the extension's existing crash rule; should it need "a validating meta's 64 checksummed bytes are all from
one write" for the second sync's window, that is `BoltCrashDb` (`Spec/go_etcd_io/bbolt/CrashPremise.lean`), already
trusted and reviewed.
