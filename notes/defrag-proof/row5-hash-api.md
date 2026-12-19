# Row 5: mvcc's hash API, stated (interface draft, for agreement; NOT BUILT)

Branch `mvcc-hash-api/2026-12-19` (off `lean` `690216f0e87`). Plan: `notes/defrag-proof/plan.md` §1, §2(d), §4
rows 5 and 7. Ledger: "2026-12-19, #92 row 5" (end of `notes/specs-only/ledger.md`). Status: **agreed with amendments (§7), not built**; stages and 5a's design: §8.
Two consumers agree on it before either writes against it: the `Maint` client/workload (row 9) and the corruption
checker (`InitialCheck`, `PeriodicCheck`, `CompactHashCheck`, `checkPeerHashes`: row 7, codex-1).

What is wanted: `HashByRev` returns the member's real hash (`hashOfLog` of its history, at a revision and compaction
revision with evidence), and `Store` takes only real hashes. Everything below is **untrusted** (proved specs, sealed
API predicates, laws to prove). **No axiom's text changes.** Eight axioms' fingerprints change (§3): they reach
`isStore` through `isMvcc`, and `isStore` holds the hash storage's lock invariant, which gains the stored hashes'
certificates.

## 0. What the Go does (fork `3677461a6`, `server/storage/mvcc/`)

* `hashStorage.HashByRev(rev)` (`hash.go`): under `hashMu.RLock`, a stored hash `h` with `h.Revision == rev` is
  returned with `currentRev` (read under `s.store.revMu`) and `nil`; else `store.hashByRev(rev)`.
* `store.hashByRev(rev)` (`kvstore.go:167-206`): reads `compactMainRev, currentRev` under `s.mu` and `s.revMu`;
  `0 < rev < compactRev`: `ErrCompacted`; `0 < rev`, `rev > currentRev`: `ErrFutureRev`; `rev == 0`: `rev :=
  currentRev`; keep set `Keep(rev)`, or `Keep(compactRev)` with `exactKeep` when empty and `compactRev > 0`; walks
  the `Key` bucket under the read transaction's lock (taken before `s.mu` is released): `KeyValueHash{Hash,
  CompactRevision: compactRev, Revision: rev}`, `currentRev`, the walk's error (`nil`).
* `store.compact` → `scheduleCompaction(rev, prev)` hashes the bucket as it deletes (keep set of `hashByRev` at
  `(rev, prev)`, the fork's `3677461a6`), and `hashes.Store(hash)` only when `prevCompactionCompleted`.
* `hashStorage.Hashes()` copies the stored hashes out under `hashMu.RLock`. It is **not translated with its body**
  today (`Code/go_etcd_io/etcd/server/v3/storage/mvcc.toml`'s list): `CompactHashCheck` reads it, so it must be.

## 1. Vocabulary

### 1a. Pure (`Proof/.../mvcc/HashModel.lean`, existing; one new definition)

Used as is: `hashOfLog L c r`, `compactHashOf L prev r`, and the proved laws `hashCut_holds'`, `hashPrefix_holds`,
`storedFresh_holds`, `kiKeepAvail_holds`. New, the shape of one answer:

```lean
-- AMENDED (§7, A1-A3; the first draft's text is in git, `f2e2bbb9bc5`)
/-- **`HashByRev(rev)`'s successful answer `(kh, cur)`, read at the log `L` and compaction revision `crev`**
(the moment it reads `s.currentRev` under `s.revMu`). A negative request is answered without a claim (Go hashes
it, `err = nil`, a revision no member has: no checker sends one). Otherwise `kh`'s hash is the hash of `L` at
`kh`'s revision `r` and compaction revision `c`, with `-1 ≤ c ≤ r < |L|` and `c ≤ crev`; asked `rev > 0`, the
answer is at `rev` and `cur` is at most `L`'s last revision (an upper bound only: a stored hash's `cur` is read
under `revMu` alone, and `Restore` resets `currentRev` before it restores it, §7 A5); asked `0`, the answer is
the current one: `r = cur = |L| - 1 ≥ 1` and `c = crev` (the fork's O1 fix skips stored hashes at `0`, so this is
always the fresh path, under `s.mu`). -/
def hashAnswerAt (L : Log) (crev : Int) (rev : w64) (kh : KeyValueHash) (cur : w64) : Prop :=
  LogB L ∧
  (sint.Z rev < 0 ∨
   (-1 ≤ sint.Z kh.CompactRevision' ∧ sint.Z kh.CompactRevision' ≤ sint.Z kh.Revision' ∧
    sint.Z kh.Revision' < L.length ∧ sint.Z kh.CompactRevision' ≤ crev ∧
    kh.Hash' = hashOfLog L (sint.Z kh.CompactRevision') (sint.Z kh.Revision') ∧
    (if rev = 0 then kh.Revision' = cur ∧ 1 ≤ sint.Z cur ∧ sint.Z cur = L.length - 1 ∧
        sint.Z kh.CompactRevision' = crev
     else kh.Revision' = rev ∧ sint.Z cur < L.length)))
```

and the specs' posts add `⌜rev = 0 → err = GoInterface.nil⌝` (asked `0`, `hashByRev` has no error path). (The
first draft's disjunct `kh.Revision' = rev` at `rev = 0`, a stored hash of a compaction at `0`, is gone: too weak,
and the harness's `InitialCheck` would panic on it, §7 A1.)

### 1b. Internal (`Proof/.../mvcc/HashDefs.lean`, defs tier)

```lean
-- AMENDED (§7, A8: the API's authorities, not `γ.idx`'s)
/-- **A real hash of the store `γ`** (persistent): of a log `L` the store notified (`nlLb γ.api L`), at `kh`'s
revision `r` and compaction revision `c`, with the store compacted at least to `r` (`crevAtLeast γ.api r`: the
compaction at `r` that stored it happened), `-1 ≤ c < r < |L|`. -/
def mvcc.hashCert (γ : StoreNames) (kh : KeyValueHash) : IProp GF :=
  iprop(∃ L : Log, api.nlLb γ.api L ∗ api.crevAtLeast γ.api (sint.Z kh.Revision') ∗
    ⌜LogB L ∧ -1 ≤ sint.Z kh.CompactRevision' ∧ sint.Z kh.CompactRevision' < sint.Z kh.Revision' ∧
     sint.Z kh.Revision' < L.length ∧
     kh.Hash' = hashOfLog L (sint.Z kh.CompactRevision') (sint.Z kh.Revision')⌝)
```

(The first draft's `idxCert γ.idx L ∗ crevLb γ.idx c` named the index's authorities; `hashOk_state.law` is read
against `mvccStateI`, which holds `γ.api`'s `crevAuth` and `nlAuth`. `nlAuth` is the notified log, which may run
ahead of the applied `σ.log`; `r ≤ σ.crev ≤ |σ.log| - 1` keeps the hash's prefix inside the applied part, so
`hashPrefix_holds` applies to `L` and `σ.log`, both prefixes of `σ.notifiedLog`, at `r`.)

`hashesR` and `hashStorageOk` take the store's names (side by side):

```lean
-- OLD
def mvcc.hashesR (h : Loc) (q : Qp) : IProp GF :=
  iprop(∃ (sl : GoSlice) (xs : List KeyValueHash),
    structFieldRef hashStorage go!"hashes" h ↦{DFrac.own q} sl ∗ sl ↦*{DFrac.own q} xs ∗
    ownSliceCap KeyValueHash sl (DFrac.own q) ∗ ⌜xs.length ≤ 10⌝)
def mvcc.hashStorageOk (h : Loc) : IProp GF := … (mvcc.hashesR h) …

-- NEW
def mvcc.hashesR (h : Loc) (γ : StoreNames) (q : Qp) : IProp GF :=
  iprop(∃ (sl : GoSlice) (xs : List KeyValueHash),
    structFieldRef hashStorage go!"hashes" h ↦{DFrac.own q} sl ∗ sl ↦*{DFrac.own q} xs ∗
    ownSliceCap KeyValueHash sl (DFrac.own q) ∗ ⌜xs.length ≤ 10⌝ ∗
    □ [∗list] kh ∈ xs, mvcc.hashCert γ kh)
def mvcc.hashStorageOk (h : Loc) (γ : StoreNames) : IProp GF := … (mvcc.hashesR h γ) …  -- otherwise unchanged
```

and `isStore`'s conjunct `"#HhsOk" ∷ mvcc.hashStorageOk shs` becomes `mvcc.hashStorageOk shs γ` (the one change
the axioms see, §3). `Restore` keeps the hash storage and the store's API names (`γ.api`, unchanged by `withPhys`), and
`nlLb`/`crevAtLeast` name only those, so the certificates survive a restore (the restored log extends the old one:
`KV.Restore.contract`'s `σ.log <+: σ'.log ∧ σ.crev ≤ σ'.crev`).

### 1c. API (`Spec/.../mvcc/Api.lean`, sealed, with laws)

```lean
/-- **`kh` is a real hash of the store `γ`** (persistent; sealed: `mvcc.hashCert`). What `Hashes` returns and
`Store` takes. -/
@[no_expose] def hashOk (γ : MvccName) (kh : KeyValueHash) : IProp GF := mvcc.hashCert (γ : StoreNames) kh

/-- (`ApiLaws`) persistent. -/
abbrev hashOk_persistent.law : Prop := ∀ γ kh, Persistent (hashOk (GF := GF) γ kh)

/-- (`ApiLaws`) **A real hash read against the store's state**: the hash of the current log at the hash's
revision and compaction revision; the revision one of the log's, the compaction revision at most the store's. -/
abbrev hashOk_state.law : Prop :=
  ∀ (γ : MvccName) (kh : KeyValueHash) (σ : MvccState),
    hashOk (GF := GF) γ kh -∗ mvccState γ σ -∗
      mvccState γ σ ∗ ⌜kh.Hash' = hashOfLog σ.log (sint.Z kh.CompactRevision') (sint.Z kh.Revision') ∧
        sint.Z kh.Revision' < σ.log.length ∧ sint.Z kh.CompactRevision' ≤ σ.crev⌝
```

`hashOk_state.law`'s proof (amended, §7 A8): `nlLb γ.api L` against `mvccStateI`'s `nlAuth` (`L <+:
σ.notifiedLog`), `crevAtLeast γ.api r` against its `crevAuth` (`r ≤ σ.crev`), `MvccReachable σ` for `σ.log <+:
σ.notifiedLog` and `σ.crev < |σ.log|`; then `L` and `σ.log` are comparable and both longer than `r`, and
`hashPrefix_holds` (at the longer one's `LogB`) makes both hashes `hashOfLog` of the shorter.

`HashModel` becomes importable vocabulary (`etc/api/mvcc.txt`: `importable`/`vocab
Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashModel`): an API change. Its public import of `Api.SnapImage`
(unlisted; `cutEntsAt`'s `KeyDel`) must go (move `KeyDel` down, or list it): `api-check` decides.

## 2. The specs, old and new

### 2a. `hashStoreOk` (API; the client-visible result)

```lean
-- OLD (Api.lean:567)
def hashStoreOk (γ : MvccName) (h : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜h = interface.mkOk ty v⌝ ∗
    (□ ∀ kh : KeyValueHash,
      {{ True }} (App (Val #(methods ty go!"Store" v)) (Val #kh)) {{ RET #(); True }}) ∗
    □ ∀ rev : w64, ⌜hashByRev.law (GF := GF)⌝ -∗ ⌜ThreadBoundLe GF (2 ^ 30)⌝ -∗
      {{ levelTok 0 ∗ mvccReaders γ 1 }} (App (Val #(methods ty go!"HashByRev" v)) (Val #rev))
      {{ (kh : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #kh #cur) #err);
          levelTok 0 ∗ mvccReaders γ 1 ∗ mvcc.hashErrOk err }})

-- NEW
/-- **The hash storage `h` of the store `γ`** (persistent): an interface value, not `nil`, whose
* `Store(kh)` takes a real hash (`hashOk`) and does not panic;
* `Hashes()` returns a fresh slice of real hashes;
* `HashByRev(rev)`, at any `rev`, linearizes at its read of the current revision (an atomic update over the store's
  state, as `KV.Range`): the error is `nil`, `ErrCompacted` or `ErrFutureRev`, and with `nil` the answer is the
  store's hash at that moment (`hashAnswerAt σ.log σ.crev`). -/
def hashStoreOk (γ : MvccName) (h : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜h = interface.mkOk ty v⌝ ∗
    (□ ∀ kh : KeyValueHash,
      {{ hashOk γ kh }} (App (Val #(methods ty go!"Store" v)) (Val #kh)) {{ RET #(); True }}) ∗
    □ (⌜hashes.law (GF := GF)⌝ -∗ ⌜ThreadBoundLe GF (2 ^ 30)⌝ -∗
      {{ levelTok 0 }} (App (Val #(methods ty go!"Hashes" v)) (Val #()))
      {{ (sl : GoSlice), RET #sl; levelTok 0 ∗
          ∃ khs : List KeyValueHash, sl ↦* khs ∗ [∗list] kh ∈ khs, hashOk γ kh }}) ∗
    □ ∀ (rev : w64) (Q : MvccState → IProp GF), ⌜hashByRev.law (GF := GF)⌝ -∗ ⌜ThreadBoundLe GF (2 ^ 30)⌝ -∗
      {{ levelTok 0 ∗ mvccReaders γ 1 ∗
          AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Q σ }> }}
        (App (Val #(methods ty go!"HashByRev" v)) (Val #rev))
      {{ (kh : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #kh #cur) #err);
          levelTok 0 ∗ mvccReaders γ 1 ∗ mvcc.hashErrOk err ∗
          ∃ σ : MvccState, Q σ ∗ ⌜(rev = 0 → err = GoInterface.nil) ∧ (err = GoInterface.nil → hashAnswerAt σ.log σ.crev rev kh cur)⌝ }})  -- AMENDED (A1)
```

`hashByRev.law` stays `mvcc.store.hashByRev.spec` (sealed; its content changes with 2c); `hashes.law` is new, the
same pattern for `hashStorage.Hashes.spec`. `KV.HashStorage.contract`'s text is unchanged (its post is
`hashStoreOk γ h`). The peer route (`hashKVHandler.ServeHTTP`, proved, linked through `NewPeerHandlerDistLinked`) must now supply the atomic
update: it opens the server's KV invariant as its KV reads do (`Q := fun _ => True` suffices for it).

### 2b. `hashStorage.HashByRev` (internal, `Spec/.../mvcc/hashStorage__HashByRev.lean`)

```lean
-- OLD
abbrev mvcc.hashStorage.HashByRev.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (hp s : Loc) (γ : mvcc.StoreNames) (rev : w64) (T : IProp GF),
  {{ isPkgInit … ∗ mvcc.hashStorageOk hp ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ mvcc.isStore s γ ∗
      levelTok 0 ∗ T ∗ mvcc.readerLoan s γ T }}
    hp.HashByRev(rev)
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      levelTok 0 ∗ T ∗ mvcc.hashErrOk err }}

-- NEW: the read callback (`readCbC`, as `store.Read`'s) run at the read of `currentRev`
abbrev mvcc.hashStorage.HashByRev.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (hp s : Loc) (γ : mvcc.StoreNames) (rev : w64) (T : IProp GF)
    (F : mvcc.Log → Int → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.hashStorageOk hp γ ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ mvcc.isStore s γ ∗
      levelTok 0 ∗ T ∗ mvcc.readerLoan s γ T ∗ mvcc.readCbC γ F }}
    (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"HashByRev")) (Val #rev))
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      levelTok 0 ∗ T ∗ mvcc.hashErrOk err ∗
      ∃ (L : mvcc.Log) (crev : Int), F L crev ∗ ⌜(rev = 0 → err = GoInterface.nil) ∧ (err = GoInterface.nil → mvcc.hashAnswerAt L crev rev h cur)⌝ }}  -- AMENDED (A1)
```

Stored branch: `hashCert` from `hashesR`, then `hashPrefix_holds` from its `L` to the log read (`idxCert` prefix),
`crevLb` against the read's compaction revision. Fresh branch: 2c.

### 2c. `store.hashByRev` (internal)

```lean
-- OLD
abbrev mvcc.store.hashByRev.spec : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev : w64),
  {{ isPkgInit … ∗ mvcc.isStore s γ ∗ mvcc.storeReaderC s γ }}
    s.hashByRev(rev)
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err }}

-- NEW
abbrev mvcc.store.hashByRev.spec : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev : w64) (F : mvcc.Log → Int → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗ mvcc.storeReaderC s γ ∗ mvcc.readCbC γ F }}
    (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"hashByRev")) (Val #rev))
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err ∗
      ∃ (L : mvcc.Log) (crev : Int), F L crev ∗
        ⌜(rev = 0 → err = GoInterface.nil) ∧ (err = GoInterface.nil → mvcc.hashAnswerAt L crev rev h cur ∧ sint.Z h.CompactRevision' = crev)⌝ }}  -- AMENDED (A1)
```

The proof: the callback at the `revMu` read (as `store.Read`'s); the walk's entries are an `entsCutAt L' crev` cut
of a later log `L'` (`bucketLog`, under the read transaction's lock, taken while `s.mu` is held, so no new
compaction starts); `hashCut_holds'` then `hashPrefix_holds` back to `L`; `r < c` only when `rev < 0` (the small
lemma of 1a).

### 2d. `hashStorage.Store` (internal) and its caller

```lean
-- OLD
abbrev mvcc.hashStorage.Store.spec : Prop :=
  ∀ (hp : Loc) (h : KeyValueHash),
  {{ isPkgInit … ∗ mvcc.hashStorageOk hp }} hp.Store(h) {{ RET #(); True }}

-- NEW: only a real hash
abbrev mvcc.hashStorage.Store.spec : Prop :=
  ∀ (hp : Loc) (γ : mvcc.StoreNames) (h : KeyValueHash),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.hashStorageOk hp γ ∗ mvcc.hashCert γ h }}
    (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"Store")) (Val #h))
  {{ RET #(); True }}
```

(`SortFunc` permutes, the trim keeps a suffix: the `[∗list]` follows.) Its one caller, `store.compact` (text
unchanged), gets the certificate from `scheduleCompaction`'s strengthened post, whose `nil` arm gains

```lean
      ∃ L : mvcc.Log, mvcc.idxCert γ.idx L ∗ mvcc.crevLb γ.idx (sint.Z prev) ∗
        ⌜h.CompactRevision' = prev ∧ h.Revision' = rev ∧ sint.Z rev < L.length ∧
         (mvcc.prevCutDone γ (sint.Z prev) → h.Hash' = mvcc.compactHashOf L (sint.Z prev) (sint.Z rev))⌝
```

with `prevCutDone γ c` (new, internal: the compaction at `c` finished its cut) given by `compact`'s proof from
`prevCompactionCompleted = true` through a new conjunct of `InvStore`'s `compactRes` ("scheduled = finished ⇒ the
bucket is the finished cut at the scheduled revision"), and `storedFresh_holds` turning `compactHashOf` into
`hashOfLog` for `hashCert`. (`prevCutDone` may be a pure premise of the `→` or an Iris fact; the builder picks.)

### 2e. `hashStorage.Hashes` (new; needs its body translated)

```lean
abbrev mvcc.hashStorage.Hashes.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (hp : Loc) (γ : mvcc.StoreNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.hashStorageOk hp γ ∗ levelTok 0 }}
    (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"Hashes")) (Val #()))
  {{ (sl : GoSlice), RET #sl; levelTok 0 ∗
      ∃ khs : List KeyValueHash, sl ↦* khs ∗ ownSliceCap KeyValueHash sl (DFrac.own 1) ∗
        [∗list] kh ∈ khs, mvcc.hashCert γ kh }}
```

### 2f. The hasher (internal; not part of the agreement, for the estimate)

As plan §2(d)'s table: `kvHasherOk h` becomes `∃ bs, kvHasherAt h bs` with

```lean
def mvcc.kvHasherAt (h : kvHasher) (bs : List w8) : IProp GF :=
  iprop(∃ (d tab : Loc),
    ⌜h.hash' = interface.mkOk (go.GoType.PointerType _root_.Perennial.hash.crc32.digest.ty) #d⌝ ∗
    d ↦ _root_.Perennial.hash.crc32.digest.mk (_root_.Perennial.hash.crc32.crc32c 0#32 (mvcc.keyName ++ bs)) tab ∗
    tab ↦□ _root_.Perennial.hash.crc32.castagnoliTableArr)
```

`newKVHasher`: post `kvHasherAt h []` (and `h.exactKeep' = false`). `WriteKeyValue`: from `kvHasherAt h bs` to
`kvHasherAt h (bs ++ if hashWrites c r K filt e then k ++ v else [])`, `e` the entry `k, v` decode to, `K` the keep
map's set, `filt = h.exactKeep' || K ≠ ∅`. `Hash`: returns `{Hash := crc32c 0 (keyName ++ bs), CompactRevision :=
h.compactRevision', Revision := h.revision'}` (SpecPlan's field claim plus the hash). `unsafeHashByRev`: for `es =
ents.map KvEnt.pair`, `r = {Hash := kvHashOf prev rev K (exactKeep || K ≠ ∅) ents, CompactRevision := prev,
Revision := rev}`.

## 3. Trusted text: which axioms change

**No axiom's TEXT changes, and no axiom is added or removed.** Every spec of 2 is proved today or new and proved;
`hashStoreOk`, `hashOk`, `hashByRev.law`, `hashes.law` and the laws of 1c are reached by no axiom (checked on the
last full `tcb.json` with a dependency graph, 2026-12-14 (`lease-timing`'s `p3bD-full2`), by walking each axiom's
deep-fingerprint graph: `mvcc.api.hashStoreOk` is in no axiom's).

**Eight axioms' FINGERPRINTS change** (their statements are unchanged; a definition they reach changes): every
current axiom reaching `mvcc.isStore`, all through `mvcc.api.isMvcc` → `isMvccPlain` → `isStore` →
`hashStorageOk` → `hashesR`:

| axiom (`etc/tcb-baseline.txt`) | path to `isMvcc` |
|---|---|
| `etcd_dist.Serve_dist.wp_proof` | `Serve_dist.spec` → `etcdstart.memberUpOnL` → `srvServeFacts` → `isMvcc` |
| `etcd_dist.Watch_dist.wp_proof` | `watchClientAt` → `isNewClient` → `isClientWatcherCore` → … → `client.srvKVFacts` → `srvKVCore` → `srvApi.kvStoreInvG` → `isMvcc` |
| `etcd_dist.RequestProgress_dist.wp_proof` | the same, through `watchClientAt` |
| `etcd_dist.authd.WatchOn_dist.wp_proof` | the same, through `authd.watchUserAt` |
| `etcd_dist.authd.Lease_GrantOn_dist.wp_proof` | the same, through `view.leaseClientAt` → `isNewClient` |
| `etcd_dist.authd.Lease_LeasesOn_dist.wp_proof` | the same |
| `etcd_dist.authd.Lease_RevokeOn_dist.wp_proof` | the same |
| `etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof` | the same |

(Three more reached it on 2026-12-14 and are theorems now: `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`,
`NewPeerHandler_dist`.) The list is from a 2026-12-14 graph: rerun `etc/tcb-report.py --check` on the built branch,
which names the changed fingerprints and the reached definitions (`.lake/tcb.prev.json`).

**Polarity.** The changed definition is the resource of a lock guard (`sync.isRWMutexGuard … (hashesR h γ)`):
mixed (a locker gets it, an unlocker owes it), so the change is neither a pure strengthening nor a weakening; the
new conjunct is persistent (`□ [∗list] … hashCert`). Its occurrences in the eight axioms are inside `isMvcc`,
inside persistent server facts (`srvServeFacts`, `srvKVCore`): in the premises (a member up, a client's handle), and
in the posts only where a handle is given back as it came in (the client axioms' `isNewClient` frame). **Producer
for each positive occurrence**: the proved store construction, `mvcc.NewHashStorage.wp_proof` (`hashesR` of the
empty slice: the new conjunct is `[∗list]` of `[]`) through `NewStore`/`New` and the server's `srvKVCore`; no
axiom produces `isStore`. The new obligation on the axioms' **consumers** is none (they never unlock `hashMu`); on
the producers, every `Store` (only `store.compact`'s) proves the certificate (2d). To confirm on the build: the
polarity walker (`etc/AxiomTokCheck.lean`, as #92's norefusal review ran it) over the eight, at `mvcc.hashesR`.

**Approval needed** (trusted text: definitions eight axioms are stated in): the eight fingerprint updates
(`--check --update`), each "`isStore`'s hash-storage conjunct: `hashStorageOk shs` → `hashStorageOk shs γ`, its lock
resource gains `□ [∗list] kh ∈ xs, hashCert γ kh`".

*Avoidable?* Only by keeping `isStore`'s body: the certificates must live with the stored slice (`HashByRev`'s
stored branch reads them under `hashMu`), and `isStore` holds `hashMu`'s guard. A second guard of the same lock is
not available. So no.

## 4. What each consumer gets

### The corruption checker (row 7, codex-1)

At the server, the atomic update of `HashByRev` is committed under the server's KV invariant (`kvApplied`: `σ.log
= kvModel γk A`, `σ.crev = crevOf γk A`, `srvRLogLb γ A`), so an answer becomes the plan's §1 server fact

```lean
/-- (server, defs; row 7's) **A member's hash answer** (persistent). -/
def hashAnswerOk (γ : ServerRaftNames) (γk : KVNames) (r c : Int) (hv : w32) : IProp GF :=
  iprop(∃ A, srvRLogLb γ A ∗
    ⌜r < (kvModel γk A).length ∧ c ≤ crevOf γk A ∧ hv = hashOfLog (kvModel γk A) c r⌝)
```

with, from `HashByRev` at the moment, also `cur = |kvModel γk A| - 1` and (fresh answer) `c = crevOf γk A`; from
`Hashes` (`hashOk_state.law` at any later moment) the same `hashAnswerOk`. **Agreement**
(`hashAnswerOk_agree`): two answers at the same `(r, c)`, from any members, have the same hash: the two `A` are
prefixes of the one committed log, so comparable; `kvModel` is monotone (`kvModel_prefix`, to state); by
`hashPrefix_holds` both hashes are `hashOfLog` of the longer model at `(c, r)`. So "same revision and compaction
revision ⇒ same hash": a mismatch, which `InitialCheck` (`corrupt.go:118-119`), `PeriodicCheck` (`:207`, `:250`) and
`checkPeerHashes` (`:315-333`) treat as corruption, is unreachable. The other two `PeriodicCheck` alarms:

* `:227` follower's `Header.Revision > rev2`: the follower's `cur = |kvModel A_f| - 1`, `A_f` committed before the
  leader's `LinearizableReadNotify` returned, the leader's `rev2 = |kvModel A_l| - 1` at a later moment with `A_f`
  a prefix of `A_l` (read index; row 7's `LinearizableReadNotify` spec).
* `:239` follower's `CompactRevision > h2.CompactRevision`: `c_f ≤ crevOf A_f ≤ crevOf A_l = h2.c` (`crevOf`
  monotone, to state), **provided `h2` is fresh**: `h2 = HashByRev(0)` is fresh unless a compaction at revision `0`
  stored a hash (§5 O1).

Cross-member agreement needs `kvModel γk_i = kvModel γk_j` (the `KVNames` fields the fold reads shared by the
cluster's members) and `srvRLogLb`'s offset `ai0` read alike: row 7's to check.

### `Maint` (row 9)

`HashKV` over gRPC → `maintenanceServer.HashKV` (row 6) → `HashStorage().HashByRev(r.Revision)`: its response
carries `hashAnswerOk γ γk h.Revision h.CompactRevision h.Hash` (plan §2(c)), and the client's `HashKV.spec`
returns it. The workload's check (any two answers at the same revision and compaction revision agree) is
`hashAnswerOk_agree`. `Maint` needs nothing of `Hashes` or `Store`.

## 5. Open points

* **O1 (DECIDED: option (a), the fork fix, §7 A9; the text below is the draft's): a stored hash at revision `0`.** `Compact(0)` on a never-compacted store is
  accepted and stores `{Revision: 0, CompactRevision: -1}`; `HashByRev(0)` then returns it, not the current hash
  (`issues/etcd-mvcc-hashbyrev-zero-stored.md`, test fails upstream). `hashAnswerAt`'s first disjunct carries it.
  For row 7 it matters: the leader's `h2` may then not be at the current compaction revision (`:239`), and a
  follower that has not yet applied `Compact(0)` answers `HashByRev(0)` fresh with the same `CompactRevision` `-1`
  and a different hash (`:250`: a false alarm; by reading, not in the issue yet). The server excludes `Compact(0)`
  (`EtcdServer.Compact.spec`'s `1 ≤ r`), but nothing carries that into mvcc: `crevLb` cannot say "a compaction at
  exactly `0` happened". Options: (a) the issue's fix in the fork (skip stored hashes at `rev == 0`; a demonstrated
  bug, approval needed), after which the first disjunct needs `rev ≠ 0`; (b) a ghost history of compaction revisions
  in mvcc so `hashCert` can say "compacted at exactly `r`", and the server shows no committed compaction is at `0`.
  Recommendation (a): one line of Go, no ghost state. The issue's `blocks-proof: no` should become `yes` once row 7
  reads `HashKV` (the issue's `## Proof` says no result reads it yet).
* **O2: `prevCompactionCompleted` ⇒ complete cut** (the new `compactRes` conjunct): the riskiest internal change
  (`InvStore`, ~60 importers: `etc/importers.py --count` first).
* **O3: the walk's cut.** That the read transaction's `Key` bucket, at `hashByRev`'s walk, is an `entsCutAt L' crev`
  cut of a log extending the one read (`bucketLog`; the read tx's lock taken before `s.mu` is released). The existing
  proof walks the bucket with `keyForEach` over an arbitrary `es`; tying `es` to the log is new.
* **O4: the API lift** of 2b's read callback to `hashStoreOk`'s atomic update, as `KV.Range`'s (`ReadOpsApi`
  `readView_Range_cb`).
* SpecPlan (`HashStorage.HashByRev.contract`: any hash; `Store`: `True`; `Hashes`: any) is weaker: to be brought to
  this when it is agreed (ledger).

## 6. Size and dependencies

Lean lines of proof, ±50%, from the existing proofs' sizes (`store.hashByRev` 285, `hashStorage.HashByRev` 135,
`WriteKeyValue` 253, `scheduleCompaction` 1021, `RangeApi`'s callback lift):

| piece | lines |
|---|---|
| `HashModel`: `hashAnswerAt`, the `r < 0` lemma, cert ⇒ answer (`hashPrefix`), `LogB` plumbing; the import split for `api-check` | 100-200 |
| hasher abstract digest (2f: `newKVHasher`, `WriteKeyValue`'s decode and keep-set lookup, `Hash`, `unsafeHashByRev`'s walk) | 350-600 |
| `store.hashByRev` (read callback, walk = cut of the log, `hashCut`) | 300-600 |
| `hashStorage.HashByRev` (stored branch's certificate, callback) | 100-200 |
| `hashesR`/`hashStorageOk` take `γ`: `NewHashStorage`, `Store` (cert, sort/trim keep it), `isStore` and its users | 150-300 |
| `Hashes`: translation (`mvcc.toml`, `etc/goose.py --project etcd`) and proof | 100-150 |
| `scheduleCompaction`'s hash post and `compact`'s `prevCutDone` (the `compactRes` conjunct, O2) | 600-1300 |
| API: `hashStoreOk`'s clauses (`CommitApi.hashStoreOk_of`), `hashOk`, `hashOk_state.law`, `hashes.law` | 250-450 |
| peer handler (`hashKVHandler.ServeHTTP`) supplies the atomic update | 50-150 |
| **total** | **2000-3950** |

(Plan §4 row 5 said 800-1500; the difference is the linearization (`readCbC`, the atomic update the checker's
`:227` needs), `Hashes`, and the `compactRes` conjunct counted here.)

**Depends on**: the proved laws (done: `hashCut_holds'`, `hashPrefix_holds`, `storedFresh_holds`); the fork at
`3677461a6` (pinned); the proved `hash/crc32` specs; `store.Read`'s read-callback mechanism (`readCbC`, `slotX`);
an approval for the eight fingerprint updates (§3); O1's decision before row 7 relies on `:239`/`:250`. Nothing in
it waits for rows 2-4 (defragmentation). Row 7 and row 9 can write against §2a, §1c and §4 once this is agreed.

## 7. Amendments (agreed with the checker's owner, codex-1, via coordinator-E, #92; 2026-12-19)

Applied above where the text says AMENDED; the ledger entry "2026-12-19, #92 row 5, amendment 1" records them.

**`hashAnswerAt` / `HashByRev`'s post** (§1a):

* **A1** At `rev = 0`: `err = nil`, and `r = cur ≥ 1`, `c = σ.crev`. The first draft's disjunct allowing
  `r = rev` at `rev = 0` (a stored hash of a compaction at `0`) is dropped: too weak, and the harness's
  `InitialCheck` would panic on it. This states the fork's O1 fix (A9).
* **A2** At `rev > 0`: success means `r = rev`.
* **A3** Both agreement arms carry `LogB L` (`mvcc.LogB`, `Compact.lean:51`), `-1 ≤ c ≤ r` and `r < |L|`.
* **A4** Negative requests keep arbitrary-input safety: no panic, `hashErrOk err`, and no claim on the answer
  (`hashAnswerAt`'s `sint.Z rev < 0` arm).

**The checker's `:227`/`:239` need committed witnesses** (§4):

* **A5** The success response keeps `header < |kvModel γk A|` and `c ≤ crevOf γk A` with a usable `srvRLogLb γ A`,
  even though the basic `hashAnswerOk` omits the header. For positive requests an upper bound on the header is
  enough, and only an upper bound is true: a stored hash's `cur` is read under `revMu` alone, and `Restore` resets
  `currentRev` (`hashAnswerAt`'s `sint.Z cur < L.length`). Producer (codex-1's detail 1, #92 7854115158):
  `RestoreMoves.restore_takeover` already returns `slotX γ 1 L' c'` and `api.nlLb γ.api L'` before it releases
  `revMu`; split `HXn` at `store__Restore` (its lines 178 and 903), put a fraction in `revMuRest` with the upper
  bound `sint.Z v ≤ L'.length - 1` (`readCbC` takes any fraction), and on reacquiring recover agreement by
  `absPart_agree` and recombine. That covers a cached header sampled while `currentRev` is reset.
* **A6** Cached `HashByRev` reads the header revision (`cur`, under `revMu`) separately from the requested
  revision's evidence (the stored `hashCert`, from `hashMu`'s resource): the spec keeps the two distinct (the
  certificate's `L` is any notified prefix; `cur`'s bound is against the log at the `revMu` read).
* **A7** Server side, the compaction floor carries into the second fresh hash (`PeriodicCheck`'s `h2`):
  `kvModel_prefix` (`etcdserver/InvRequest.lean:511`) and `crevOf_mono` (`:1946`), both proved. (codex-1's
  `CorruptionHash.lean`, branch `codex1-hashprefix/2026-12-18`, already has `hash_eq_of_comparable`,
  `hash_eq_of_committed` and `peer_bounds_*` over them.)

**One `hashAnswerOk`, one persistent `hashStorage` fact** (§4):

* **A8** `hashCert` and `hashOk_state.law` are stated against the API's authorities (codex-1's detail 2):
  `Api/StreamGhost.mvccStateI` holds `γ.api`'s `crevAuth` and `nlAuth`, not `γ.idx`'s, and `nlAuth` (the notified
  log) can run ahead of the applied part. So a stored compaction's certificate is `nlLb γ.api L` with
  `crevAtLeast γ.api r` at the target revision; `r ≤ σ.crev ≤ currentRev` keeps the hash's prefix inside the
  applied part, notifications pending or not (§1b, §1c).
* **Obligation, the auth-off server (rows 6/7)**: cross-member agreement needs common log names and the same initial
  model: every member's `kvModel γk_i` the one function of the committed prefix (the `KVNames` fields the fold reads
  shared by the cluster's members, or equal), the same initial model (the empty store `[[], []]`, `NewStoreR`), and
  `srvRLogLb`'s offset read alike. The auth-off server (`etcd_dist`'s members) must supply these with its
  `hashAnswerOk`; the server-side proof is row 6's (the Maintenance dispatch) or row 7's (the checker). Recorded
  here, not built in row 5.
* **Obligation, row 6's Maintenance dispatch**: `Alarm`'s request restriction (what the workload sends: `GET`, and no
  `ACTIVATE` of `CORRUPT`), its replay at apply, and every other proposal source (the monitors,
  `TriggerCorruptAlarm`'s callers, the request path) must preserve `noCorruptProp` (no `Alarm{ACTIVATE, CORRUPT}` is
  ever proposed). Row 6 proves it at the dispatch; row 7 relies on it.
* **A9 (O1)** The fork fix (`HashByRev` skips stored hashes at `rev == 0`) is being made by another agent, with its
  pin bump on `etcd-pin-hash0/2026-12-19`. The specs here state the fixed behaviour (A1). Not pushed yet at this
  writing (`git fetch origin`, 2026-12-19); the proofs that read `HashByRev`'s stored branch (5b) build on it.

## 8. Stages and 5a's design (2026-12-19, before building)

Two landings, each on its own branch: **5a** the store's cut invariant and `scheduleCompaction`'s hash post; **5b**
`hashCert`/`hashesR`/`hashStorageOk γ`, `Store`'s certificate premise, `Hashes` (translated), `HashByRev`
linearized, `hashOk` and its laws, `hashStoreOk`.

`etc/importers.py --count` (2026-12-19, on `f2e2bbb9bc5`): `InvStore.lean` has **63 direct importers** (25,861
lines) and **8,083 modules** (1.51 M lines) in its cone (every server module above mvcc); `CutDefs.lean` (where
`snap.cmpOk` is) 4 direct, 8,084 in its cone; `HashDefs.lean` 12 direct, 8,089. The modules that mention
`compactRes`/`cmpTrack`/`cmpRest`: 9 (11,340 lines: `InvStore`, `RestoreMoves`, `NewStoreImage`, `Api/CmpTrack`,
`Api/CmpSteps`, `Api/CmpJob`, `Api/SnapFreeze`, `Api/TxnSteps`, `Api/RestoreTimerViews`); `cmpOk`: `CutDefs`,
`InvStore`, `Api/CmpTrack`, `Api/CmpJob`, `Api/CmpSteps`, `Api/SnapFreeze`, `store__RestoreLemmas`,
`store__scheduleCompaction`. A definition change in either rebuilds the whole server cone; the edits are in those.

### What the stored hash needs (a correction to §2d's `prevCutDone`)

`hashCut_holds'` already says *any* `entsCutAt L c` cut hashes at `(c, r)` as the canonical entries, complete or
not. So the job at `(rev, prev)` stores the real hash `hashOfLog L prev rev` exactly when the bucket it walks is an
`entsCutAt L prev` cut (its walk sees each entry with main `≤ rev` once, before its own batch deletes it; writers
add only above `rev`). A complete cut is not needed; what is needed is that **no deletion so far went beyond
`prev`**. That fails only after a `restore()` that resumes an interrupted compaction at `sched > fin`: the resumed
job runs at `(sched, fin)` over a bucket partly cut at `sched` (etcd-io/etcd#15919), and there
`prevCompactionCompleted` is `false` (`fin < sched` when `compactLockfree` checks). So `compactHashOf` and
`storedFresh_holds` (the complete cut) are not on the path; `hashCut_holds'` is.

The invariant this needs is the **cut level**: the bucket is an `entsCutAt L ℓ` cut where `ℓ` is the revision of the
last job that started deleting (`ℓ ≤ rc.crev`, so it implies `cmpOk`'s cut at `rc.crev`, `KeyDel` being monotone
in `c`). The job holds `jobCur γ jc` (half of `γ.jc`, the other half in `cmpTrack`), handed job to job in
`compactTok`, whose level bounds `jc.1`. Design:

1. **The conjunct** (in `snap.cmpOk`, pure, `CutDefs.lean`): `entsCutAt L jc.1 ents`, the last job's revision as
   the cut's level (the job sets `jc.1 := rev` before its first delete, as today). Maintained by: writes (append
   above every job's revision: the existing `entsCutAt` append lemma at a fixed `c`), the job's batches (deletes of
   `KeyDel L rev`: the existing job-step lemma at `c = rev = jc.1`), `updateCompactRev` (touches neither),
   `NewStore`/`Restore`'s images (`jc` initialized at `(r.finRev, 0)` today, `NewStoreImage.lean:133`; the image's
   cut is at `r.crev`, which is `finRev` unless the image resumes).
2. **The resume**: when the image resumes (`rc.resumes`), its cut is at `schedRev > finRev`, so either `jc` starts at
   `(rc.crev, 0)` there, or the conjunct reads `entsCutAt L (if resumed-not-yet-run then rc.crev else jc.1) ents`.
   The first needs the restore's queue (`compactRightR` at `crevUB c`, `c = finRev` until `compactLockfree(sched)`
   raises it) to carry `jc.1 ≤ c`: false at `c = finRev`. **5a's riskiest point**: the restore's queue level and
   `jc` at a resuming image (`RestoreCmp.lean`, `store__Restore.lean`, `NewStoreR.lean`, `NewStoreImage.lean`).
3. **The transport to the job**: the job learns `jc.1 ≤ prev` from its token's level if `compact` hands it the queue
   at `prev` (`compactRightR`'s level is `compactMainRev`, which is `prev` before `updateCompactRev`), not at `rev`:
   `updateCompactRev`'s success post returns the queue at its old level, `compact` raises it after taking the job's
   token (`compactQueue_mono`), and `scheduleCompaction.spec` takes `compactTok γ c₀` with `c₀ ≤ rev`, its nil arm
   giving the certificate when `c₀ ≤ prev`. For the resume path, `compactLockfree`'s `pcc` must be `false` whenever
   its token is above `prev`: `checkPrevCompactionCompleted.spec` returns any `b` today, so it gains `b = true →`
   the records' `fin = sched` (its read transaction's view of `Meta` against `metaCompact`'s record: cost unknown).
4. **The hasher** (§2f; independent of `InvStore`, can land first): `kvHasherAt h bs`, `newKVHasher`,
   `WriteKeyValue` (decode `k`, `v`; the keep map's lookup; `hashWrites`), `Hash`.
5. **The walk** in `scheduleCompaction` (1,021 lines today): the batches' keys are the bucket's entries with main
   `≤ rev` at the job's start, in order, each written before its delete; the hasher's bytes are `hashInput prev rev
   K filt` of them (`K = hashKeep L prev rev` from `treeIndex.Keep`'s spec, `filt` likewise); `kvHashOf` of the walk
   is `kvHashOf` of the whole cut (entries above `rev` are not written), then `hashCut_holds'`.
6. **The nil arm** gives `∃ L, api.nlLb γ.api L ∗ api.crevAtLeast γ.api rev ∗ ⌜LogB L ∧ h.CompactRevision' = prev ∧
   h.Revision' = rev ∧ sint.Z rev < L.length ∧ (c₀ ≤ sint.Z prev → h.Hash' = hashOfLog L (sint.Z prev) (sint.Z
   rev))⌝` (the job's pre gains `crevAtLeast γ.api rev`, minted where `updateCompactRev` raises `crevAuth`), and
   `compact` assembles `hashCert` for `Store` (5b) when `pcc`.

**Estimate, 5a** (Lean lines, ±50%): hasher (4) 350-600; the walk and the nil arm (5, 6) 400-800; the conjunct and
its maintenance (1) 250-500; the resume (2) 150-500; the transport and `checkPrevCompactionCompleted` (3) 250-600;
total **1,400-3,000**. Its upper end passes the 2,500-line stop; (2) and (3)'s `checkPrevCompactionCompleted` are
the unknowns. Proposed split: **5a-0** the hasher alone (350-600; `HashDefs` and the four hasher specs, all proved:
no axiom, no `InvStore`), then **5a-1** the rest (1,050-2,400).

**Estimate, 5b**: `hashesR`/`hashStorageOk γ` and their users 150-300; `Store` 80-150; `Hashes` (translation and
proof) 100-150; `store.hashByRev` linearized (callback, walk = cut, `hashCut`) 300-600; `hashStorage.HashByRev`
(the stored branch's certificate, A5's restore fraction) 150-350; API (`hashOk`, laws, `hashStoreOk`) 250-450; peer
handler 50-150; `HashModel`'s `hashAnswerAt` lemmas 100-200; total **1,180-2,350**.

### The resume, settled on paper (2026-12-19, before building 5a-1)

The question: a store restored from an image that resumes a compaction (`rc.resumes`: `fin < sched`) has its bucket
cut at `rc.crev = schedRev`, while `cmpTrack_image` (`NewStoreImage.lean:133`) starts the job's cursor at
`(r.finRev, ⟨0, 0⟩)`. The new conjunct `entsCutAt L jc.1 ents` is false there. It closes as follows.

1. **Start the cursor at the image's cut**: `cmpTrack_image`'s `ghostVar γ.jc ½ (r.crev, ⟨0, 0⟩)`. `cmpOk`'s other
   conjuncts hold (`r.finRev ≤ r.crev ≤ r.crev`; `jobPast L r.crev ⟨0, 0⟩ ents` is vacuous, as it is today at
   `finRev`, no entry being below revision `⟨0, 0⟩`), and the conjunct is the image's cut itself (`hcut :
   entsCutAt L r.crev ents`). For an image that does not resume, `r.crev = r.finRev`: nothing changes.
2. **The token's level**: the cursor's other half is in the compaction token, whose level bounds `jc.1`
   (`compactTok γ c`: `jc.1 ≤ c`). At a resume the token is used by `compactLockfree(sched)`, whose spec already
   takes `compactRightR s γ (sint.Z rev)` at `rev = schedRev = r.crev` (`store__compactLockfree.lean`): the bound
   `r.crev ≤ r.crev` holds. Without a resume the token is at `r.crev = r.finRev`, as today. (To check while building:
   the token is made at `r.crev` in `NewStoreR`/`RestoreCmp`/`store__Restore`, not at `finRev`.)
3. **No false claim at the resumed job**: the resumed job runs at `(sched, prev = fin)` with its token at `sched >
   fin`, so the nil arm's claim (`c₀ ≤ prev → hash = hashOfLog L prev rev`) gives nothing; `compact`'s premise
   `pcc = true → c₀ ≤ prev` needs `pcc = false` there. `checkPrevCompactionCompleted.spec` gains its meaning from
   the record reads' posts, which already take the known records (`UnsafeRead{Scheduled,Finished}Compact.spec`'s `rs
   : Option CmpRecs`): with `rs = some r`, `b = true → r.fin = r.sched` (both found and equal, or both absent). A
   resuming `r` has `r.fin ≠ r.sched` (`schedRev ≠ 0` and `finRev < schedRev`), so `b = false` at the resume.
4. **The normal path needs no meaning of `pcc`**: `store.Compact`'s right is at `compactMainRev = prev`
   (`compactRightR`'s `crevUB ½ c` and `compactQueue γ c` at one level), so handing the job its token at `prev`
   (`updateCompactRev`'s success post keeps the queue at its old level; `compact` takes `compactQueue γ cq` with
   `pcc = true → cq ≤ prev` and gives it back at `rev`) gives `c₀ ≤ prev` whatever `pcc` is.

So the resume closes with one changed initial value (`NewStoreImage`), the strengthened
`checkPrevCompactionCompleted.spec` (used only by `compactLockfree`), and the queue level threaded through
`updateCompactRev`/`compact`.

### 5a-0 as built (2026-12-19; branch `mvcc-hash-5a0/2026-12-19`; ledger "row 5, landing 5a-0")

`HashDefs.lean`: `kvHasherAt h bs` (the digest's checksum `crc32c 0 ("key" ++ bs)`), `kvHasherOk h := ∃ bs,
kvHasherAt h bs`, `kvHashW h K r rest` (the Go's three tests, literally), `kvHashWk h K k` and `kvHashWk_iff` (the
key's unique split, by `revBytes_inj`), `kvHashOut h K k v` (`k ++ v` or nothing). Specs: `newKVHasher` gives
`kvHasherAt h []`; `kvHasher.WriteKeyValue` from `kvHasherAt h bs` to `kvHasherAt h (bs ++ kvHashOut h K k v)` (its
proof reads `len(keep)` with `wp_map_len_lt`, for the size bound); `kvHasher.Hash` returns `crc32c 0 ("key" ++ bs)`
and the hasher's revisions. `unsafeHashByRev` and `scheduleCompaction` open and close `kvHasherOk` around the calls
(their specs unchanged). +~190/−~80 Lean lines. Build green; `tcb-report --check` exit 0 (no fingerprint moves);
axdiff: 590 axioms, no text change.


### Row 5 checkpoint and the remaining resume obligation (2026-12-19)

At `10450a473ec`, `unsafeHashByRev` returns the CRC of the actual visited pairs and the two
revisions. `HashInputBridge` and `FreshHashAnswer` interpret that CRC given the entry cut and
the keep set. `Api/HashEvidence` supplies the compaction lower bound and validates a stored
certificate even when notification is pending. The store still has to supply those premises
at the real reads. The fresh path must sample both the revision and the compaction floor at
one cut. The cached path may read the current revision separately.

There is a gap in step 3 of the resume argument above. At the call to
`checkPrevCompactionCompleted`, `metaReadTx` gives the two reads `rs = none`.
The `some r` case of their contracts cannot be used directly. Both `NewStoreR` and
`store__Restore` have already weakened `kbRecs` to `kbMWf` for the writer invariant.
Also, `store__restore` gives the bucket view to `revUnlockW`. Carrying a bucket view
through this call would conflict with the restore handoff.

The following changes remain to be proved on the resume path.

1. Before hiding the records, derive a persistent reader for resuming images in
   `BackendRecs.keyCleanRead_of_backendC`. Use `rt_metaRecs` at the read lock with
   the existing read token and records resource. Keep the reader with `keyCleanReadR`
   and frame it in `keyCleanReadR_frame`. For the empty image its extra condition is
   vacuous, so `keyCleanReadR_empty` should still reduce to the ordinary reader.
2. Use that reader with the tokens returned by `restoreDone` to show the previous
   job was incomplete. Check all three producers, including `Api/NewStoreTimer`.
   Initialize both cursor halves at `(r.crev, ⟨0, 0⟩)`, leaving `compactMainRev` at
   `r.finRev`. Test this with a scheduled revision strictly above the finished one.
3. On the normal path retain the old queue level at successful `updateCompactRev`
   until the job receives it. Capture the cut at the old cursor before
   `Api/CmpJob.sess_open` advances it. Use the cut and the keep map in
   `scheduleCompaction` to justify the hash only when the result will be stored.

### Resume read proved (2026-12-19, #98)

Step 1 above and the metadata comparison in step 2 now have proofs.
`BackendRecs.bridge_resumeRead` reuses `rt_metaRecs` under the backend reader lock.
The lock token carries the records flag and registration resource through both reads.
`keyCleanReadR_resume` exposes the reader only for a resuming image. The check's
second spec clause proves the real Go method returns false. `ResumeCheck.restoreDone_check`
specializes it to the resources already present before the handoff and returns all of them.

The ordinary clause is still used in both `compactLockfree` proofs. For integration,
let the caller supply the check over `restoreDone` and delay `Hready` or `Hprep`
until after the check, before `updateCompactRev`. Keep the caller's remaining resources
through this transition. This allows the job to use the false result without taking
the records flag back out of the writer invariant. The cursor and normal queue changes
above are still outstanding.

### Resume check integrated in all three paths (2026-12-19, #98)

`compactLockfree.wp_atShare` now proves the full-share and fractional calls
together. `restoreDone_entry` lends the records and backend field to the read.
The check returns false, its unlock releases the records, and only then does
the caller run the writer handoff. `NewStoreR`, `Api/NewStoreTimer`, and
`store__Restore` all use this proof. The check result passed to `compact`
is now literally `false` in the shared proof. The ordinary `store.Compact`
path can still see either result.

The next obligation is the job's cut. Use the restored cursor at the scheduled
revision for the interrupted job. For normal jobs keep the previous queue
bound until passing the token to the job. This gives the implication that
whenever the result is true, the old cut is at or below the previous
compaction revision. The scheduled job can then certify its stored hash.

### Cursor cut proved (2026-12-19, #98)

The restore proofs now allocate both halves of the job cursor at the image's
`r.crev` and position zero. The in-memory `compactMainRev` still starts at
`r.finRev`. The update, scheduling, job start, per-entry loop and finish proofs
preserve the cut at the cursor's own revision as well as the one at the records'
revision. Both facts concern the same physical entries. On deletion the proof
uses `cutAt_del` at the job revision, then monotonicity for the scheduled cut.

`sess_open` returns the previous cut to `scheduleCompaction` as `HinputCut`
before advancing the cursor. For a real backend in compaction mode this gives
the physical lookup and a cut at any log revision at least as large as the
incoming job token's revision. Use this on the first batch at `prev`. The
remaining queue change must justify that lower bound whenever a hash can be
stored. The resumed branch already passes false. The hash loop must still
retain the keep map and prove the running digest tracks the scanned prefix.

### Queue and scheduled digest proved (2026-12-19, #98)

`updateCompactRev` returns the incoming queue and the fields to enqueue the
job. Its caller gets the compaction right back after it supplies the new
queue. On the ordinary path the incoming bound equals `prev`. On resume the
bound is already the target and the cache flag is false. Cancellation passes
the token on at the target. A running job retains the incoming bound through
both `Keep` calls and the first `sess_open`. The first physical cut is at
`prev` for a cacheable job. Later batches open at the target revision.

The two loops now keep one hasher and a list of the visited pairs. Inside a
batch the digest covers the earlier batches and the first `n` pairs returned
by this range read. The inner loop proves that it exhausted the batch. On
success `compactionDigest` carries both revisions and the checksum of those
pairs. Each pair belongs to the job's certified log, even if the log grew
between batches. Cacheable jobs also prove `kvHashParams` for the actual
map and flag chosen by the primary or fallback `Keep` call.

The remaining gap is coverage. Membership alone allows missing or repeated
entries. For the real backend use `HinputCut` on the first batch and the
exact range result to split the cut into a visited prefix and an unread
suffix. Preserve the unread part up through the target revision across
unlock by using the job cursor. Deletions behind the cursor and appends
above the target do not affect it. A short final batch should leave only
entries above the target, enabling `kvHashBytes_prefix_hashOfLog`. The
current `compact` proof receives `Hdigest` but the hash storage guard still
needs to carry the resulting certificate to readers.

### Ordered coverage and canonical digest proved (2026-12-19, #98)

The compaction job now proves the checksum equality in the success result
of `scheduleCompaction`. It holds when the caller may publish the hash and
the real backend tracks compaction. A resumed job skips publication. Jobs
without a tracked backend retain the byte-level result.

The job and the batch lock now share the cursor and a list of keys present
at the previous unlock. The lock guarantees that those keys are still
present. Appending a revision preserves that guarantee, as does scheduling
a later job. This is ghost state only. The Go code stores no extra list.

The proof tracks the entries selected by `hashWrites`. The first cut covers
each such entry. On a full batch its pair is either visited or still in the
saved keys at or above the next cursor. Only keys read in the batch can be
deleted. Log uniqueness rules out jumping over a tombstone at the same
revision. A short batch exhausts the remaining range. The strictly ordered
visited pairs and the log then have the same filtered sequence, giving
`hashOfLog` directly. This works even when the range also returns entries
irrelevant to the hash.

The next handoff needs the API evidence in `storedHash`. Take the compaction
floor from `slotX_crevLb` before releasing the revision lock. The notified
prefix must come from the API transition that sees the notified log. The
ordinary caller already knows the previous revision is strictly smaller.
Carry these facts with the job and retain the resulting certificate under
the hash storage guard. Today that guard still drops the digest.

### Scheduled hash certificate proved (2026-12-19, #98)

On a strict advance, the compaction callback knows there is no pending
revision. The notified log therefore equals the committed log. The callback
takes a persistent prefix witness from the notification authority before
returning it to the client. In `updateCompactRev`, the revision slot gives
the compaction lower bound before unlock. The queued job carries both facts
with the same log that the index certified. No later read of the API state
is needed to construct the certificate.

On successful completion with caching enabled and a real backend,
`scheduleCompaction` now gives `api.storedHash` for the returned value.
The ordinary caller proves strict advancement. A resumed job starts at its
target, uses the identity callback and passes false for caching. Its result
requires no notified prefix.

The remaining handoff is at `hashStorage.Store`. The compaction proof
receives the certificate at that call. The existing guard only records
the slice and length bound, and the public `hashStoreOk` allows arbitrary
insertion. Change the guard and both insertion contracts together so that
a reader can recover a certificate for every retained entry, even after
sorting and trimming. Use the stable API names across restore.

### Cache retention lemmas proved (2026-12-19, #98, 5b)

`HashCore` now defines the canonical hash below the store invariant.
`Api.HashCache` gives each member of the cached slice a persistent
certificate. A real backend uses the API names, which survive restore.
The untracked case makes no promise. Insertion uses the permutation
returned by SortFunc. Trimming uses the actual subslice, and lookup uses
the successful indexed load. Neither duplicates nor changes in order
require matching up positions.

For integration, `NewHashStorage` runs before `NewStore` allocates its
API names. Give the constructor a one-use postcondition
`∀ a : Option AbsNames, |={⊤}=> hashStorageOk h a` alongside its read-only
store field. Instantiate it after allocation in both store constructors.
This postpones the ghost initialization of the lock on the empty slice.
The physical code stays unchanged. A separate Lean trial of this constructor
and both branches of Store checked with the stronger guard. The production
guard and public insertion contract still need to change together.

### Live cache guard and Store contracts integrated (2026-12-19, #98)

The proof now instantiates the one-use initializer in both store constructors.
Every element guarded by hashMu has a storedHash certificate. The ordinary
Compact implementation gets the real backend witness from the API's open
token. Its internal scheduling contract requires that witness only when the
job may publish. Resume satisfies the contract because it skips publication.
The public Compact contract is unchanged. The public Store clause now requires
hashOk, and the compaction caller supplies the certificate from scheduleCompaction.

The guard uses only the logical API names. In particular, isStore_withPhys
still holds by reflexivity. Using an optional certificate indexed by the
physical backend would have invalidated that equality. The reader currently
returns the certificates to the lock on both exits. It still needs to connect
a cache hit to the separate header sample under revMu, including during
restore (§7 A5), and a cache miss to the fresh hash proof. The trust baseline
has not been updated.

### Cached reads through restore proved (2026-12-19, #98, A5 and A6)

Restore takes over the logical log before setting currentRev to 1. Both
restore paths now lend half of the new log slot to revMu while that counter
is visible. Its value is below the restored log's length because every
restored log starts with two entries. An intermediate round may write
compactMainRev and preserves the evidence. The final switch checks agreement
with the retained half and recombines the slot.

On a hit, HashByRev takes the certificate for the value it loaded, releases
hashMu and samples the header under revMu. In either lock state the reader
can run the client's update with a slot for the sampled log. The certificate
is checked against the notified prefix and the compaction floor while the
client's state is available. This proves the bound on the header separately
from the digest at the requested revision.

`hashStorage.HashByRev.wp_answer` proves this path and composes it with a
fresh read satisfying the same contract. Its miss premise remains open.
The current safety theorem instantiates the common proof with the weaker
fallback. The fresh path needs a connection from `keyWalkTx` in InvStore
to the entries actually walked. Today it gives only well-formed keys and
a traversal. Recover an ordered cut of a log extending the sampled log
at the read lock, then use the existing digest and prefix lemmas. No
trust baseline update or landing is included.

### Fresh reads over a later certified view (2026-12-19, #98, A6)

The backend exposes the exact list passed to UnsafeForEach. The safe
range invariant puts every buffered key above every committed key.
Consequently no committed entry is filtered out, and concatenating
the two passes gives a strictly sorted list. With the reader token and
a matching view, keyWalkView identifies this list with the physical
bucket, up to deletions certified by snapThin.

The fresh walk may see more than the sampled history. The common
hashWalk_hash lemma needs only ordered membership and coverage of all
entries selected by the hasher. snapThin_hashCoverage checks a missing
entry's deletion certificate against the bound held under s.mu and uses
prefix agreement to move the certificate to the walk's history. Such an
entry cannot contribute to the digest. keyWalkView.hash projects the
result from any certified extension back to the sampled prefix. This
gives the byte equality used by hashAnswerAt.of_walk after s.mu is
released.

The remaining obligation is to obtain that extension at tx.RLock.
The old view is returned at revMu.RUnlock. A concurrent writer can
publish a new one before tx.RLock, and the timer can commit the read
buffer. The reader needs evidence tied to publication, including the
interval between writeback and commit when the backend holds the client
share in cacheInv. Two comparable idxCert values alone do not establish
which history is newer. store.hashByRev still proves the safety contract.

### Sampling in store.hashByRev (2026-12-19, #98, A6)

store.hashByRev.wp_sample runs the caller's readCbC at the two revision
loads. Both early exits require a positive request and return a non-nil
error. On success the header is the sample's last revision, the returned
compact revision is the sampled one, and zero selects the header. For a
nonnegative request the selected revision is in bounds and the actual
map and exactKeep flag implement the sampled log's filter, including the
second Keep call. The proof retains the checksum over the actual visitor
bytes. wp_proof is the projection with a trivial callback.

The missing link is still the publication of the walk's history. At
rtRes_wb_close a reader can see a writeback before commit, with the
client share deposited in cacheInv. A publication proof must cover
that window. The natural place to record the history is readTx.mu at
writeback. At the sample the reader needs a lower bound on that history
which survives revMu.RUnlock. At tx.RLock it needs a current history
extending the lower bound and a proof that the physical keys form a
thinned bucket of that history. The reader can then finish checking
coverage while it still holds the compaction bound from s.mu.

### Publication and the linked HashByRev answer (2026-12-19, #98, A7)

The reader can now justify the bytes even if the writer unlocks into
an immediate commit. For a put session (including lease deletion),
the non-hook data visible after writeback already agrees with the
writer. The proof of backend Unlock uses this equality to publish
under readTx.mu. It borrows the remaining fraction of the key view
for the ghost update only. Other kinds of batches retain their old
commit protocol.

The revision lock pairs a bucket fraction with a persistent lower
bound on the published history. The publication invariant owns a
quarter of the view, the history authority and an index certificate.
The writer advances the history at writeback, proving extension with
its existing index authority. The reader takes a lower bound under
revMu and uses it at tx.RLock, before releasing its compaction bound.
The saved history can be shorter than the currently visible history.
The ordered walk and the permitted physical deletions suffice to
establish the digest of the selected revision in the saved history.

Api.HashByRevLinked now proves hashStorage.HashByRev.wp_linked_answer
for both hits and misses. Reachability supplies the initial revision
bound. The theorem consumes one caller update and needs no hypothesis
about a fresh read. Its axiom report contains only propext,
Classical.choice and Quot.sound. The server still needs the strengthened
accessor and a caller update relating that sample to committed entries.
