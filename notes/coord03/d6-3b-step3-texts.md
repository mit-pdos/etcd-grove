# d6 (3b) step 3: the backend API texts (D6-3B-S3, 2026-12-07, read-only draft for coordinator-E)

Read at lean `e791c20920` (fetched 2026-12-07) and `d6-3b/2026-12-07` (`db251b3371`: steps 1-2, which do not touch the
files below except `EtcdServer__snapshot.lean:370-473`). Go at the etcd pin `a86c6b486` (`upamanyus/etcd`, `etc/goose.py`).
`IB` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/InvBackend.lean`. Nothing was built; every claim is from the text.

## 0. Go/no-go: can the commit the snapshot makes give `ai ≤ idx D` for the data it syncs? **GO**, with one gap

**Go.** `server.go:2121-2160` `snapshot()`: `s.KV().Commit()` (`:2142`), then `CreateSnapshot(ep.appliedi, …)` (`:2145`),
then `SaveSnap(snap)` (`:2160`). `KV().Commit()` is `store.Commit` (`mvcc/kvstore.go:286-290`: `s.mu.Lock(); s.b.ForceCommit()`),
`backend.ForceCommit` is `b.batchTx.Commit()` (`backend.go:380-382`), and `batchTxBuffered.unsafeCommit` (`batch_tx.go:381-384`)
runs `hooks.OnPreCommitUnsafe(t)` and then `batchTx.commit` (`:281-306`: `t.tx.Commit()` `:291`, then `t.tx = begin(true)` `:306`).
The hook (`storage/hooks.go:45-54`) runs `indexer.UnsafeSave(tx)` (`cindex.go:142-150`: it loads `consistentIndex` and saves it with
`schema.UnsafeUpdateConsistentIndex`, `schema/cindex.go:101-127`: nothing for `index == 0`), then the dirty `confState` (another key
of `Meta`). `snapshot()` runs on the apply goroutine, the only one that writes `consistentIndex`, so the saved index is the apply
thread's `ci`. The data committed is what the hook leaves, and its `consistent_index` key is that `ci` (or the old key if `ci = 0`).

**Lean: the facts all exist, but no spec exposes them.**
- The snapshot spec has `uint.Z ai ≤ uint.Z (ciEff γ st.k)` and `applyThread γ st` (`S/etcdserver/EtcdServer__snapshot.lean:64`),
  and `loopOk` gives `st.pending = false` (`InvApplier.lean:111`).
- `commitReq_freeze` (`P/etcdserver/SnapSendBranch.lean:105-139`) already makes the request
  `commitReq … (applyThread γA s) (freezeY γA s)`: the hook's save stores `s.k` (`commit_freeze_au`, `InvApply.lean:1543`).
  `unfreeze` (`InvApply.lean:1626`) gives `applyThread γA s` back. The snapshot can use the pair as it is.
- After the hook, the server's hook resource `Pk = batchLockInv γA (metaTMR …)` holds `ghostVar γA.mt ½ mm.1` and
  `metaTMR … mm`, which `metaTMR_agree` (`CindexBackend.lean:368`) turns into `⌜metaIs st'.S mm⌝` against `batchLocked … st'`.
  `freezeY γA s` holds `ghostVar γA.mt ¼ (ciEff γA s.k)` (`InvApply.lean:1533`), so `mm.1 = ciEff γA s.k`, and
  `metaIs st'.S (ciEff γA s.k, mm.2)` holds, after the `confState` put as well.
- **The gap:** `hooksReq`'s post (`IB:1642-1651`), and so `commitReq`'s, `ForceCommit.spec`'s and `KV.Commit.contract`'s, is a
  fixed `Y : IProp`, with no access to `st'.S`, the data the commit then commits.

**Smallest change:** a relational request `hooksReqD`/`commitReqD` whose post is `Y st'.S`. The server proves it from the existing
`hooksReq` through a backend lemma (`hooksReqD_of_hooksReq`, §1.3) and `metaTMR_agree`. Then `Y D := freezeY γA s ∗
⌜∃ t, metaIs D (ciEff γA s.k, t)⌝` gives `ai ≤ ciEff γA s.k = metaIdxOf D` (`metaIdxOf_encMeta`). **Unchanged:**
`BackendHooks.OnPreCommitUnsafe.spec`, `saveReq`, `hooksReq`, `commitReq`, the cindex specs. Step 3's shape stands as the plan
draws it, with one simplification: the hook spec stays as it is, and only the request seen by the committer is relational.

Two things to check in step 5, not blockers: (a) `commitReq_freeze` and `unfreeze` are stated at `consInv γA Rw` with the default
`Lk`, so if d6 (A) puts `srvLink` into `isServerM`'s `consInv`, both need the `Lk` parameter (`commit_save_au` already takes it);
(b) the snapshot proof must find `commitReq_freeze`'s premises (`isBackendHooks`, `isBackendNH`, `isCI`, `srvTermPos`) where
`SnapSendBranch` finds them (`isServerM`/`applyBackend`, both in the snapshot spec's pre).

## 1. The text changes

Kinds: **API** = `IB`, importable in `etc/api/backend.txt:36`; **Spec** = a `Spec/` file; **mvcc API** =
`Spec/…/storage/mvcc/Api.lean`, importable in `etc/api/mvcc.txt`. A ledger entry (`notes/specs-only/ledger.md`) goes first.

### 1.1 `BMode.crash`: `Out`, `gout`, relational `IC` (API, `IB:2123-2126`)
Current:
```lean
  | crash (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (IC : Data → IProp GF) (gic : GName) (γt : GName)
      (hlc_eq : hlc = HasLC.hasLC) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) : BMode hlc GF
```
New:
```lean
  | crash (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
      (gic gout : GName) (γt : GName)
      (hlc_eq : hlc = HasLC.hasLC) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) : BMode hlc GF
```
The pattern matches follow (`cmtInvM` `:2155`, `tagOf`, `gicOr`, `kbIcM` `:2206`, `cmtCert` `:2212`) with one more `_`. The 21 files
that write `.crash` / `BMode.crash` (the openers `NewAlloc`, `newBackend`, `InvNew`, `InvOpen`, and the server's `srvBootMd0/1`
in `CrashContractK.lean:59-71`, `FirstContractK`, dist/crash) pass `Out`/`gout`, and `IC` lifted: `fun _ S => IC S`.

### 1.2 The tag's fourth component (API, `IB:1788-1790`, `:1810-1813`)
Current `bModeTag`: `dghostVar gt DFrac.discard ((t, gk, gic) : Option Fs.Ino × GName × GName)`. New: the value is
`((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName)`, with `∃ … gic gout`, and `bModeGic` follows. New, beside them:
```lean
def bModeGout (γ : BNames) (gout : GName) : IProp GF :=
  iprop(∃ (gm gc gt : GName) (t : Option Fs.Ino) (gk gic : GName),
    dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName) ∗
    dghostVar gt DFrac.discard ((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName))
-- + Persistent instance, bModeGout_agree (as bModeGic_agree, :1820), savedPredOwn agreement (as :1831-1834)
```
(Alternative, which the plan recommended: keep the triple and save one predicate over `Option Data × Data` at `gic`, with `none`
standing for `Out`. That changes four lines fewer, but the encoding is opaque to readers. I recommend the fourth component.)

### 1.3 The resync law and the relational step (API, `IB:2043-2044` and new)
Current: `def kbStepI (KB : Data → Data → IProp GF) (IC : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data), KB Dl Dn -∗ □ IC S ==∗ KB (if S = Dn then Dl else Dn) S)`. New:
```lean
def kbStepI (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data), KB Dl Dn -∗ □ IC Dn S ==∗ KB (if S = Dn then Dl else Dn) S)

/-- (d6 (3b)) **The payload's resync after a commit**: once the commit's data `Dn` is durable (the batch transaction's fresh
`begin` after the commit, `dbCrashKeep_dbHalf` + `dbCrashKeep_new`: the record at `(Dn, Dn)`), the payload at `(Dl, Dn)` becomes the
payload at `(Dn, Dn)`, with the client's persistent output `Out Dn`. The opener supplies it, the commit invariant keeps it. -/
def kbSyncI (KB : Data → Data → IProp GF) (Out : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn : Data), KB Dl Dn ==∗ KB Dn Dn ∗ □ Out Dn)
```

### 1.4 The certificate law sees the payload (API, `IB:2076-2078`; `kbIcLawOld` `:2087`, `kbIcLaw_old_new` `:2096` follow)
Current:
```lean
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (S : Data) (X : VData), obsInX γ P W Pk S X -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> obsInX γ P W Pk S X ∗ □ IC S)
```
New:
```lean
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB Dl Dn ∗ obsInX γ P W Pk S X ∗ □ IC Dn S)
```
`kbIcLawOld KB IC := □ ∀ Dl Dn S, KB Dl Dn -∗ obsIn γ P W Pk S -∗ □ IC Dn S`, and `kbIcLaw_old_new` follows. Lifting lemma
(new): `kbIcLaw_lift : kbIcLaw_unary γ P W Pk IC ⊢ kbIcLaw γ P W Pk KB (fun _ S => IC S)`, for the producers that ignore `Dn`. Or
keep the old text under a new name, `kbIcLawU`, for `srvICF`'s producer `kbIcLaw_srvICF` (stage (2)'s, not on lean yet).

### 1.5 `certK`, `certK_get`, `kbIcM`, `cmtCert` (API, `IB:2178-2214`)
`certK` current right disjunct `□ IC S`, new `□ IC Dn S`, with `Dn` a parameter: `def certK (γ) (P) (W Pk F : …) (Dn S : Data)
(IC : Data → Data → IProp GF)`. `certK_get` new statement:
```lean
theorem certK_get (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) (IC : Data → Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk KB IC ∗ certK γ P W Pk F Dn S IC ∗ KB Dl Dn ∗ F ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗
      KB Dl Dn ∗ F ∗ □ IC Dn S
```
`kbIcM` crash arm: `kbIcLaw γ P (W γ) (Pk γ) KB IC`. `cmtCert … (Dn S : Data)`: crash arm `certK γ P W Pk F Dn S IC`. At the
commit point, `cmtK_commitAU` (`CommitK.lean:40-114`) already holds `HK : KB Dl D` when it calls `certK_get` (`:107`), so the
call passes `HK` and gets it back. The same holds for the stopping commit point (`:198-269`). The callers of `cmtCert` (4 files)
bind `Dn`, the commit invariant's committed data. A caller that gives the right disjunct gives it at every `Dn`.

### 1.6 The commit invariant keeps the resync (API, `IB:2144-2148`)
Current: `iprop(kbStepI KB IC ∗ kbIcLaw γ P W Pk IC ∗ bModeGic γ gic ∗ savedPredOwn gic DFrac.discard IC ∗ inv cmtN …)`. New:
```lean
def cmtInvKc (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) : IProp GF :=
  iprop(kbStepI KB IC ∗ kbSyncI KB Out ∗ kbIcLaw γ P W Pk KB IC ∗
    bModeGic γ gic ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
    bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗
    inv cmtN iprop(cmtBodyK γ P W Pk i0 KB γt ∨ (crashed ∗ token γt)))
```
(`savedPredOwn` needs only `Pos.Countable` of its domain: Perennial `Ghost/SavedProp.lean:220`.)

### 1.7 The relational request (API, new, beside `hooksReq` `IB:1642` and `commitReq` `:1659`)
```lean
/-- (d6 (3b)) **A committer's request served by the hooks, relational**: `hooksReq` whose post names the data the hook leaves,
the data the commit then commits (`batchTxBuffered.unsafeCommit`). -/
def hooksReqD (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (h : GoInterface)
    (X : IProp GF) (Y : Data → IProp GF) : IProp GF :=
  iprop(∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ batchLocked γ P b st ∗ Pk ∗ X ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pk ∗ Y st'.S ∗ payIn γ st stop m u ∗
          ⌜hookStep P st st'⌝ }})

/-- (d6 (3b)) **A commit's relational request** `X ⇒ Y D` at the data `D` it commits: a plain wand at every data, or the hooks'. -/
def commitReqD (γ : BNames) (P : BParams) (Pk : IProp GF) (b : Loc) (X : IProp GF) (Y : Data → IProp GF) : IProp GF :=
  iprop(□ (X -∗ ∀ D : Data, Y D) ∨ ∃ (t : Loc) (h : GoInterface), bF go!"batchTx" b ↦□ t ∗
    bF go!"hooks" b ↦□ h ∗ hooksReqD γ P Pk b t h X Y)

theorem commitReqD_of_commitReq (γ : BNames) (P : BParams) (Pk : IProp GF) (b : Loc) (X Y : IProp GF) :
    commitReq (GF := GF) γ P Pk b X Y ⊢ commitReqD γ P Pk b X (fun _ => Y)
theorem hooksReqD_of_hooksReq (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (h : GoInterface)
    (X Y0 : IProp GF) (Y : Data → IProp GF)
    (hY : ∀ st : BSess, batchLocked (GF := GF) γ P b st ∗ Pk ∗ Y0 ⊢ |={⊤}=> batchLocked γ P b st ∗ Pk ∗ Y st.S) :
    hooksReq (GF := GF) γ P Pk b t h X Y0 ⊢ hooksReqD γ P Pk b t h X Y

/-- (d6 (3b)) **The data `D` synced, as the backend's mode says**: nothing at the plain tag; the client's output `Out D` in crash mode. -/
def bSynced (γ : BNames) (D : Data) : IProp GF :=
  iprop(bModeTag γ none ∨ ∃ (gout : GName) (Out : Data → IProp GF),
    bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗ □ Out D)
```

### 1.8 `ForceCommit.spec` (Spec, `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__ForceCommit.lean:31-35`)
Current:
```lean
abbrev backend.backend.ForceCommit.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (qo : Qp) (X Y : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReq γ P Pk b X Y }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"ForceCommit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ Y }}
```
New:
```lean
/-- `b.ForceCommit()`: the batch transaction committed (the readers' view unchanged), the caller's request served at the data
`D` the commit committed, and `D` synced (`bSynced`: in crash mode the payload's resync output). (d6 (3b), 2026-12-07: the
request relational and the sync's output; until then `commitReq γ P Pk b X Y` and the post `Y`.) -/
abbrev backend.backend.ForceCommit.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (qo : Qp) (X : IProp GF) (Y : Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReqD γ P Pk b X Y }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"ForceCommit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ ∃ D : Data, Y D ∗ bSynced γ D }}
```
Its 26 user files instantiate `Y := fun _ => Y` through `commitReqD_of_commitReq`, and drop `∃ D, … ∗ bSynced γ D`. The
`schema` wrappers `authBackend`/`alarmBackend.ForceCommit.spec` keep their texts (derived). SpecPlan's `beReq` (`SpecPlan/…/
backend/Api.lean`) also hands the per-call step the committed image, so this moves toward it (note it in the ledger entry).
**Proof side** (backend-internal): `unsafeCommit` threads `Y st'.S` from the hook to the commit point (where `S = st'.S`). At
`batchTx.commit`'s `begin(true)` (`batch_tx.go:306`), in crash mode, it opens `cmtN`: `dbCrashKeep_dbHalf` (`CrashLaws.lean:157`)
and `dbCrashKeep_new` (`:138`, over the fresh writer's `txLive … (wr S)`) give the record at `(S, S)`, and `kbSyncI` gives
`KB S S ∗ □ Out S`. The plain mode takes `bModeTag γ none`. Every crash-mode commit resyncs; only `ForceCommit` returns `Out`.

### 1.9 mvcc (mvcc API, `Spec/go_etcd_io/etcd/server/v3/storage/mvcc/Api.lean:333-334`, `:643-648`; `EtcdBackend.lean:94`)
New sealed names beside `storageReq` (`:333`):
```lean
@[no_expose] def storageReqD (B : MvccStorage) (Pk X : IProp GF) (Y : backend.Data → IProp GF) : IProp GF :=
  backend.commitReqD (B : KBReal).γB (B : KBReal).P Pk (B : KBReal).be X Y
@[no_expose] def storageSynced (B : MvccStorage) (D : backend.Data) : IProp GF :=
  backend.bSynced (B : KBReal).γB D
-- laws (ApiLaws / Api): storageReqD_persistent, storageReqD_of_storageReq : storageReq B Pk X Y ⊢ storageReqD B Pk X (fun _ => Y);
-- EtcdBackend.lean: etcdStorage_reqD, etcdStorage_synced (as etcdStorage_req, :94)
```
`KV.Commit.contract` current (`:643-648`):
```lean
abbrev KV.Commit.contract (ty : go.GoType) (v : val) : Prop :=
  ∀ (γ : MvccName) (q : Qp) (B : MvccStorage) (Pk X Y : IProp GF),
  {{ pkgInit ∗ isMvcc (interface.mkOk ty v) γ ∗ mvccReaders γ 1 ∗ mvccBackend γ q B Pk ∗
      X ∗ storageReq B Pk X Y }}
    (App (Val #(methods ty go!"Commit" v)) (Val #()))
  {{ RET #(); mvccReaders γ 1 ∗ mvccBackend γ q B Pk ∗ Y }}
```
New:
```lean
/-- **`Commit()`**: the backend's forced commit (`X` to `Y D` at the data `D` it commits, `D` synced). -/
abbrev KV.Commit.contract (ty : go.GoType) (v : val) : Prop :=
  ∀ (γ : MvccName) (q : Qp) (B : MvccStorage) (Pk X : IProp GF) (Y : backend.Data → IProp GF),
  {{ pkgInit ∗ isMvcc (interface.mkOk ty v) γ ∗ mvccReaders γ 1 ∗ mvccBackend γ q B Pk ∗
      X ∗ storageReqD B Pk X Y }}
    (App (Val #(methods ty go!"Commit" v)) (Val #()))
  {{ RET #(); mvccReaders γ 1 ∗ mvccBackend γ q B Pk ∗ ∃ D : backend.Data, Y D ∗ storageSynced B D }}
```
`store.Commit.spec`/`watchableStore.Commit.spec` (`:964`, `:977`) are this contract; their proofs pass the request to
`ForceCommit`. The other users of the contract (13 files: `srvKVCommitOk_of_kv` `SnapSendBranch.lean:68`, the snapshot's
`:286`, compaction's `applierV3backend__Compaction.lean:112`, `NewServerR.lean:1152`, …) take `fun _ => Y`. `Compact`/`Restore`/
`New` keep `storageReq` (their commits need nothing relational).

### 1.10 The server's request (internal; used in step 5, stated now so that step 3's API can be checked against it)
New lemma beside `commitReq_freeze` (`SnapSendBranch.lean:105`), with the same premises:
```lean
theorem commitReqD_freeze … (s : ApplyState) (hps : s.pending = false) :
    … ⊢ backend.commitReqD γ P (batchLockInv γA (metaTMR cl γA.ph γ P)) b (applyThread γA s)
      (fun D => iprop(freezeY γA s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝))
-- proof: commitReq_freeze's hooksReq, then hooksReqD_of_hooksReq with hY := metaTMR_agree + ghostVar γA.mt ½/¼ agreement
```
Step 5 then passes `Y` through `KV.Commit` and `unfreeze`s. It reads `storageSynced B D` with the server's `Out D :=
monoNatLbOwn γf (uint.nat (metaIdxOf D))` (`bModeGout`/`savedPredOwn` agreement, one later credit), and gets
`monoNatLbOwn γf (uint.nat ai)` by `monoNatLbOwn_le`.

## 2. Axioms the change reaches, and their polarity

Text pass: `git grep` of every `axiom` declaration in the main tree, and BFS over the `def`/`abbrev` bodies, 4 levels, by last name
component (script: `/shared/tmp/d63bs3/reach.py`; key collisions give false positives: `reflect.New`, `proto.Clone`,
`encoding.json.Marshal`, `server.defrag` (docstring) were checked and dropped). **No axiom names** `ForceCommit`, `BMode`,
`kbIcLaw`, `certK`, `cmtInvKc`, `kbStepI`, `commitReq`, `storageReq`, `KV.Commit` or `isKV` in its own statement. They reach them
through `isBackend` (∃ md, `cmtInvM md ∗ bModeTag γ md.tagOf`, `IB:2265`) and `isMvcc` (sealed, ⊇ `isKV` ⊇ `KV.Commit.contract`).

How each predicate moves:
- **`isMvcc`** gets **stronger**. The new `KV.Commit.contract` implies the old one (take `Y := fun _ => Y0`; `storageReqD_of_storageReq`;
  drop `storageSynced`). In a pre, the axiom claims less. It holds of the Go: `store.Commit` is `s.mu.Lock(); s.b.ForceCommit()`
  (`kvstore.go:286-290`), and the backend's post is proved (no axiom), including the resync, which comes from bbolt's crash API
  laws (`Spec/go_etcd_io/bbolt/ApiCrash.lean:236`, `boltCrashRec_new`, a theorem).
- **`isBackend`**'s plain arm is unchanged. Its crash arm requires `kbSyncI` (narrower) and admits relational `IC` (wider), so it is
  neither stronger nor weaker in general. **At the tag `none` it is unchanged**: `isStopChansM … none` (`InvStop.lean:155`) holds
  `bModeTag γ none` (`:140-146`), and `bModeTag_agree` (`IB:1796`) then forces `md.tagOf = none`, so `md = .plain`.

| axiom (file) | where the change reaches it | polarity | why it stays true of the Go | fresh review? |
|---|---|---|---|---|
| `bootstrap.wp_proof_dist` (`etcdserver/bootstrapDist.lean:152`), `wp_proofOne` (`bootstrapOne.lean:80`), `wp_proofUnserved` (`bootstrapUnserved.lean:91`) | post `bootOk` = `bootOkK … none` (`InvBoot.lean:637`): `newPostK` (tag `none`) ∋ `isBackend`; and `#HmetaSnap`'s `isBackend … -∗ …` (`InvBoot.lean:537`, a wand's left inside the post) | post: **none** (tag `none` ⇒ plain). `HmetaSnap`: a pre position, mode-generic | `newPostK`'s backend is plain. `HmetaSnap`'s conclusion `applyMetaAt` reads only `isBackendX`'s fields, never the mode | no; list it for coordinator-E with the tag argument |
| `bootstrap.wp_proofRestart` (`bootstrapRestart.lean:104`) | post `bootOkR` = `bootOkRK … none` (`InvRestart.lean:1009`), same two places (`:927`) | as above | as above | no; as above |
| `EtcdServer.leaseTimeToLive` (`:31`), `.rangeStream` (`:28`), `.monitorStorageVersion` (`:24`), `.monitorClusterVersions` (`:24`) `.wp_proof` | pre: `isServerReadM`/`AEnv` ∋ `isMvcc`, `mvccBackend` ∋ `isBackend` | `isMvcc` stronger in a pre ⇒ **claims less**. `isBackend`: crash payload only | these paths never commit or read the mode's payload: their backend specs are generic in `md` | no (claims less) |
| `NewPeerHandler_dist.wp_proof` (`dist/NewPeerHandlerDist.lean:61`), `Serve_dist.wp_proof` (`dist/ServeDist.lean:120`) | pre only (posts: `http.handlerOk …`; `True`) | as above | as above | no |
| `etcd_noRefusal` (`v3rpc/NoRefusal.lean:73`), `etcd_noOtherRefusal` (`:105`) | `AEnv` in the hypotheses (pre position) | as above | as above | no |
| `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` (`:64`), `etcdhttp.versionHandler.wp_proofRaft` (`:79`) | pre: `AEnv` / `verStoreOk` ∋ `isMvcc` | claims less | as above | no |
| `auth.NewAuthStore.wp_proof` (`auth/NewAuthStore.lean:26`) | pre `backend.isBackend d.γB …` (spec `:14`); its post's `authRecoverOk` etc. may hold `isBackend` in a nested pre | crash payload only, pre positions | the auth store's backend calls are mode-generic; its `ForceCommit` wrapper keeps its text | no |

**Not found:** no axiom holds `isMvcc`/`isBackend` in a post at a crash tag, or inside an `inv` (where neither direction is safe).
This is from the text, 4 levels deep. Before landing, the tcb scan the plan asks for is still needed (collection `roots .`,
`axioms ^$`, `nomention kbIcLaw kbStepI kbSyncI certK BMode cmtInvKc isBackend commitReqD storageReqD bSynced KV.Commit.contract
isMvcc`). If it finds a crash-tag post or an `inv`, that axiom needs an `axiom`-skill review. On this pass, **no axiom's meaning
moves in the risky direction**. The plan's worry (`bootstrap.wp_proof*`'s posts) does not apply, because all four post at the tag
`none`.

Laws (not axioms) whose statements move: `mvcc.api.shapes.law` (its `KV.Commit.contract` component, discharged in mvcc's Link by
the store proofs), and every `kbIcM`/`newFileM` consumer.

## 3. Size estimate (step 3 only)

| part | lines |
|---|---|
| `IB` definitions and lemmas (§1.1-1.7: `BMode`, the tag's fourth component + agreement, `kbStepI`, `kbSyncI`, `kbIcLaw`/`Old`/lift, `certK`/`_get`, `kbIcM`, `cmtCert`, `cmtInvKc`, `hooksReqD`, `commitReqD`, the two `_of_` lemmas, `bSynced`) | 150-220 |
| backend proofs: `CommitK` (two certificate sites), `unsafeCommit`/`batchTxBuffered.commit`/`ForceCommit` threading `Y st'.S`, the crash-mode resync at `begin(true)` (new) | 180-300 |
| openers and `.crash` sites (21 files; new args, `kbSyncI` premise, lifted `IC`, tag allocation with `gout`) | 80-140 |
| `ForceCommit.spec` users (26 files, mechanical) | 50-90 |
| mvcc (`Api.lean` sealed names + laws, `EtcdBackend`, `store`/`watchableStore.Commit`, 13 contract users) | 70-120 |
| crash-mode payload producers' `kbSyncI` (server `srvKB`: `srvKB_at`, `BackendKeep.lean:93`, plus the floor raised; the boot contracts pass it through) | 40-80 |
| **total** | **~570-950** |

That is above the plan's 350-600, mostly because of the resync at `begin`, which the plan counted as "derived" but which is a new
crash-mode step in `batchTx.commit`, and because of the 21 `.crash` sites. **Riskiest part: the resync at `begin(true)`**, which
needs the record, `dbOpts`/`boltIno` and the fresh writer's `txLive` in one place under `cmtN`. It is a step-0 read of
`batchTx__commit.lean` and `backend__begin.lean` before any Lean.
