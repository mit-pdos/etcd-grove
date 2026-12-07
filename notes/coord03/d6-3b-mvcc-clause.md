# d6 (3b) step 3, §1.9: the relational `ForceCommit` clause of mvcc's key backend (exact text, before the ripple)

Branch `d6-3b-mvcc/2026-12-07` off `d6-3b-s3/2026-12-07` @ `563da2371b`. Nothing built yet; read against that head.
Ledger entry: the one this branch commits first (`notes/specs-only/ledger.md`, last entry).

## Why the clause, not only `KV.Commit.contract`

`store.Commit` (`kvstore.go:286-290`) is `s.mu.Lock(); s.b.ForceCommit()`. Its spec (`mvcc.store.Commit.spec`,
`Spec/go_etcd_io/etcd/server/v3/storage/mvcc/store__Commit.lean:36`) reaches the backend through mvcc's generic key
backend `isKeyBackendG` (`InvStore.lean:1942`; `isKeyBackendGR`, `RestoreRecs.lean:169`, the same with the records),
whose `ForceCommit` clause is
```lean
    □ (∀ (X Y : IProp GF),
      {{ RT ∗ WT ∗ X ∗ Req X Y }} (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #()))
      {{ RET #(); RT ∗ Y }}) ∗
```
with `(Req : IProp GF → IProp GF → IProp GF := fun X Y => iprop(□ (X -∗ Y)))` and, at the store, `Req := storeReq γ =
kbReq γ.kb` (`InvStore.lean:2354`: the assumed backend's (`none`) a plain wand; the real backend's (`some d`) `bkReq`,
`:2344`: a plain wand or `∃ W Pk, isBackend ∗ backend.commitReq …`). `Y` is fixed, so the store cannot hand
`ForceCommit.spec`'s new post `∃ D, Y D ∗ bSynced γ D` up to `KV.Commit.contract`.

## The change (in place: no second clause, no second predicate)

### `isKeyBackendG` / `isKeyBackendGR`: `Req` relational, a new parameter `Syn` right after it

Parameters before:
```lean
    (Req : IProp GF → IProp GF → IProp GF := fun X Y => iprop(□ (X -∗ Y)))
```
after:
```lean
    (Req : IProp GF → (backend.Data → IProp GF) → IProp GF := fun X Y => iprop(□ (X -∗ ∀ D, Y D)))
    (Syn : backend.Data → IProp GF := fun _ => iprop(True))
```
The clause before (both predicates):
```lean
    □ (∀ (X Y : IProp GF),
      {{ RT ∗ WT ∗ X ∗ Req X Y }} (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #()))
      {{ RET #(); RT ∗ Y }}) ∗
```
after:
```lean
    □ (∀ (X : IProp GF) (Y : backend.Data → IProp GF),
      {{ RT ∗ WT ∗ X ∗ Req X Y }} (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #()))
      {{ RET #(); RT ∗ ∃ D : backend.Data, Y D ∗ Syn D }}) ∗
```
Docstring sentence before: "`ForceCommit()`, for a session's token `WT` (`RT` lent), returns (the commit to disk has no effect on the
view), serving a request `X ⇒ Y` the backend serves (`Req`: by default a plain wand; the real backend's, `bkReq`: its
hooks', D22 the stored-index window, 2026-10-23)"; after: "… serving a request from `X` to `Y D` at the data `D` it
commits (`Req`: by default a plain wand into every `Y D`; the real backend's, `bkReq`: its hooks', D22 the stored-index
window, 2026-10-23; d6 (3b) step 3: relational), `D` synced as the instance says (`Syn`: by default nothing; the real
backend's, `bSynced`)".

The plain default `□ (X -∗ ∀ D, Y D)` is `commitReqD`'s plain arm (`InvBackend.lean:1694`), so a backend serving it
serves every instance's plain requests the same way.

### The instances (`InvStore.lean:2340-2358`, `:2396`)

```lean
/-- **The real backend's commit requests** (D22 the stored-index window, 2026-10-23; d6 (3b) step 3: relational, the
post at the data the commit commits): a plain wand into every `Y D`, or a request its hooks serve
(`backend.commitReqD`) for some batch-lock and hooks' resources of the backend. -/
def bkReq (γB : backend.BNames) (P : backend.BParams) (b : Loc) (X : IProp GF) (Y : backend.Data → IProp GF) :
    IProp GF :=
  iprop(□ (X -∗ ∀ D, Y D) ∨ ∃ W Pk : IProp GF, backend.isBackend γB P W Pk b ∗
    backend.commitReqD γB P Pk b X Y)

/-- The commit requests `ForceCommit` serves in the instance `kb`: mvcc's assumed backend's are plain wands (into
every `Y D`); the real backend's, `bkReq`. -/
def kbReq (kb : Option KBReal) : IProp GF → (backend.Data → IProp GF) → IProp GF :=
  match kb with
  | none => fun X Y => iprop(□ (X -∗ ∀ D, Y D))
  | some d => bkReq d.γB d.P d.be

/-- (d6 (3b) step 3) **What `ForceCommit` says of the data it committed** in the instance `kb`: nothing of mvcc's
assumed backend; of the real backend, `backend.bSynced` (plain mode, or the crash mode's sync output). -/
def kbSyn (kb : Option KBReal) : backend.Data → IProp GF :=
  match kb with
  | none => fun _ => iprop(True)
  | some d => backend.bSynced d.γB

abbrev storeReq (γ : StoreNames) : IProp GF → (backend.Data → IProp GF) → IProp GF := kbReq γ.kb
/-- The store's backend's synced data (`kbSyn`). -/
abbrev storeSyn (γ : StoreNames) : backend.Data → IProp GF := kbSyn γ.kb
```
Laws: `kbReq_persistent` (as now); `storeReq_of_wand : □ (X -∗ Y) ⊢ storeReq γ X (fun _ => Y)` (the users that ask
nothing of a commit: compaction's `CmpCb`, `CompactChan`, `scheduleCompaction`, `compactLockfree`, `updateCompactRev`,
`Restore`/`New`'s, which keep their fixed `Y` through `fun _ => Y` and drop `storeSyn`); `storeReq_true` (as now, at
`fun _ => True`); `isKeyBackendG_wand` (the store's `(storeReq γ) (storeSyn γ)` gives the defaults:
`□ (X -∗ ∀ D, Y D) ⊢ storeReq γ X Y`, and `Syn D` dropped); `bkReq_of_commitReqD` (new, the right disjunct, what
`storeReq_of_storage` uses).

### `mvcc.store.Commit.spec` (`store__Commit.lean:36`)

```lean
  ∀ (s : Loc) (γ : mvcc.StoreNames) (qf : Qp) (o : mvcc.StoreObjs) (X : IProp GF) (Y : backend.Data → IProp GF),
  {{ … ∗ X ∗ mvcc.storeReq γ X Y }}
    (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); mvcc.curAt γ (DFrac.own qf) o ∗ mvcc.storeReaderC s γ ∗ ∃ D : backend.Data, Y D ∗ mvcc.storeSyn γ D }}
```
(pre otherwise unchanged; before: `(X Y : IProp GF)`, post `… ∗ Y`). Its proof passes the request to the clause.

### `KV.Commit.contract` and the sealed names (as approved, §1.9 of the texts)

`storageReqD B Pk X Y := backend.commitReqD (B : KBReal).γB (B : KBReal).P Pk (B : KBReal).be X Y` and
`storageSynced B D := backend.bSynced (B : KBReal).γB D` (sealed, `Api.lean` beside `storageReq` `:333`);
`storageReqD_persistent`, `storageReqD_of_storageReq : storageReq B Pk X Y ⊢ storageReqD B Pk X (fun _ => Y)`;
`etcdStorage_reqD`/`etcdStorage_synced` as `etcdStorage_req` (`EtcdBackend.lean:94`). The contract: `(Y : backend.Data →
IProp GF)`, pre `storageReqD B Pk X Y`, post `… ∗ ∃ D : backend.Data, Y D ∗ storageSynced B D`. At `store`/`watchableStore`
(`CommitApi.lean`): `storeReq_of_storage` gives `bkReq`'s right disjunct from `storageReqD`; the store's post's
`storeSyn (γ.withPhys p) D` is `bSynced d.γB D` (`hpk : p.kb = some d`), which is `storageSynced (d : MvccStorage) D`.
The 13 users of the contract pass `fun _ => Y` and drop `storageSynced`. `Compact`/`Restore`/`New` keep `storageReq`.

## Where it moves the meaning

- `isKeyBackendG`/`isKeyBackendGR` are mvcc-internal: no API statement names them; they reach `isMvcc`'s sealed body
  through the store's invariants (`isStore`'s lock invariants and `storeBackend`, `InvStore.lean:5400`; the exact chains
  come from the re-scan). The clause
  is a contract the backend gives the store: in `isMvcc` it sits in the pre position of the store's own specs' use, and
  `isMvcc` gets **stronger** (the new clause implies the old: `Y := fun _ => Y0`, `Req`'s plain default implied by the
  old wand's at `fun _ => Y0`, `Syn` dropped).
- Instances: the assumed backend (`kb = none`) must now produce `∃ D, Y D ∗ True` from `□ (X -∗ ∀ D, Y D)`: any `D`
  (`backend.Data` is inhabited). The real backend's (`BackendBridge.lean`) is `ForceCommit.spec`'s post verbatim.
- Axioms: the reach re-scan adds `nomention isKeyBackendG isKeyBackendGR storageReqD storageSynced KV.Commit.contract
  store.Commit.spec` (and `kbSyn bkReq kbReq`) after the full build; each axiom found is checked as task 1's table
  (pre: generic, nothing unfolded beyond what the old wand gave; post: plain).

## Size (estimate)

`InvStore.lean`/`RestoreRecs.lean` definitions and laws 40-70 lines; `BackendBridge.lean` (the real instance, two
sites), `NewStoreSess*`, `RestoreVocab`, `ImageBridge`, `RestoreApi` (the clause's producers and the `isKeyBackendGR`
conversions) 60-120; `store.Commit` proof and spec 15-30; compaction users of `storeReq` (6 files) 15-30; `Api.lean` +
`EtcdBackend` + `CommitApi` 40-70; the 13 contract users 25-50. Total ~200-370.
