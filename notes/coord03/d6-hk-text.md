# d6 hook witness Hk: exact text draft (read at d6-a3 8a5ca25156, not built)

I drafted everything below from reading the code only. Nothing was built or scanned.

Four findings first, because they change the shape of the work:
- **No crash-mode user runs with nil hooks**, so E's rule says to require non-nil hooks in crash mode. That needs one change E didn't list: `hooksOk` gains a tag parameter.
- **The requests need the witness too.** The commits that serve the apply thread's request (`ci_saveFreeze`, used by the snapshot and `ForceCommit` paths) run the hook through `hooksReq`/`hooksReqD`, not `hooksSpec`. So `hooksReq`, `hooksReqD`, `storage.saveSpec`/`saveReq`, `hookFnSpec` and the Spec text of `BackendHooks.OnPreCommitUnsafe.spec` all have to return the witness.
- **The witness can't be minted with everything the server needs.** At the save, the hook holds neither `W` (mvccW) nor the client's view, so it cannot mint the `Key`-bucket image. The server's `Hk` can carry the stored index and the meta rows, plus a save record. Turning that into `bkImg` still needs one new lemma (3a), which I haven't shown to be provable.
- **27 axioms reach the change.** They already mention `kbIcLaw` and `isBackend` (d6 notes, line 5838). The new text of `kbIcLaw`, `cmtInvKc`, `BMode`, `hooksSpec` and `bModeTag` changes what those 27 axioms state. That needs an `axiom`-skill re-review, as B1 had.

## 1. Nil hooks

Nil hooks are modeled as no hook step: `unsafeCommit` line 133–140, case `Hnil`, `hookStep_refl P (st.setHw true)`. That path yields no witness, so a crash-mode commit with nil hooks could not build `certK`'s left disjunct.

Every producer of `BMode.crash`:

| Producer | How the backend is opened | Hooks |
|---|---|---|
| `srvFirstMd` (FirstContractK:79) | `bootstrapBackend` → `storage.OpenBackend(cfg, beHooks)`; Spec `bootstrapBackendRestartAt` 147/173 has `isBackendHooks bk.beHooks'` and `hooksAt d.be (hooksIface …)` | non-nil `*BackendHooks` |
| `srvBootMd0`/`srvBootMd1` (CrashContractK:59/66), `RecPreK`'s mode family, `KBStep` 470/626/826 | `RecoverSnapshotBackend` → `OpenSnapshotBackend` → `OpenBackend` with `interface.mkOk (BackendHooks ptr) #hk` (`rsbRecPre`/`rsbRecPreM`) | non-nil (an `ok` interface) |
| `memberBackend*`, `KeepB`/`KeepBc` (BackendKeep) | do not construct a mode; they consume the modes above | n/a |
| `newFileM`/`newOutM`/`openOutM` (InvNew, InvOpen) | used only through `storage.newBackend` | n/a |
| bbolt/etcdapi | uses bbolt directly, no `BMode` | n/a |
| mvccfull (`runner__openBackend`) | `New.spec_plain` + `hooksOk_nil` | nil, but plain mode |

**Recommendation: require non-nil hooks in crash mode.** `hooksSpec`'s nil disjunct becomes `⌜h = nil⌝ ∗ bModeTag γ none`. In crash mode `unsafeCommit` refutes it with `bModeTag_agree`, since `isBackend_cmtInvE` gives the tag `some i0`.

`hooksOk_nil` can no longer be proved for every `γ`. So `hooksOk` gains `(tg : Option Fs.Ino := none)` and the premise `bModeTag γ tg -∗` before `▷ isBackend …`:
- `openPre`, `New.spec` and `newBackend.spec` pass `md.tagOf`.
- `hooksOk_nil` is stated at `none`, so mvccfull and the plain users keep their text.
- `hooksOk_backendHooks` holds at every `tg`.
- Check: `NewAlloc` must allocate the tag before the Löb step in `isBackend_of_hooks`. If it doesn't, use `▷ bModeTag`.

## 2. Old → new text (InvBackend unless noted)

**Placing the witness in `md`.** `hooksSpec` lives in `isBackendX`, outside `md`. It reaches `md`'s `Hk` the same way `bSynced` reaches `Out`: a saved predicate at a new name `ghk` in the tag's value. As a result, **`isBackendX` and `isBackend` don't change text**.

**`BMode`**
```lean
-- old
  | crash (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
      (gic gout : GName) (γt : GName)
      (hlc_eq : hlc = HasLC.hasLC) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) : BMode hlc GF
-- new
  | crash (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
      (Hk : Data → IProp GF) (gic gout ghk : GName) (γt : GName)
      (hlc_eq : hlc = HasLC.hasLC) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) : BMode hlc GF
```
- Every pattern `.crash i0 KB IC Out gic gout γt _ _` becomes `.crash i0 KB IC Out Hk gic gout ghk γt _ _`. This covers `cmtInvM`, `tagOf`, `gicOr`, `goutOr`, `kbIcM`, `cmtCert` and the Spec `openFrameM`, which becomes 11 `_`.
- New `BMode.ghkOr`, a copy of `goutOr`.

**Tag value.** In `bModeTag`, `bModeGic`, `bModeGout` and `recTokD`:
- `((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName)` becomes `((t, gk, gic, gout, ghk) : Option Fs.Ino × GName × GName × GName × GName)`.
- Each binder list gains `ghk`.

**New definitions**, placed before `hooksSpec` (move the tag block above line 1605):
```lean
def bModeGhk (γ : BNames) (ghk : GName) : IProp GF :=
  iprop(∃ (gm gc gt : GName) (t : Option Fs.Ino) (gk gic gout : GName),
    dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName) ∗
    dghostVar gt DFrac.discard ((t, gk, gic, gout, ghk) : Option Fs.Ino × GName × GName × GName × GName))
-- + bModeGhk_persistent, bModeGhk_agree, bModeGhk_savedPred_agree (copies of the gout ones)
/-- The hook's witness for the data `D`, as the backend's mode says. -/
def bHooked (γ : BNames) (D : Data) : IProp GF :=
  iprop(bModeTag γ none ∨ ∃ (ghk : GName) (Hk : Data → IProp GF),
    bModeGhk γ ghk ∗ savedPredOwn ghk DFrac.discard Hk ∗ □ Hk D)
```

**Hook contracts**
- `hooksSpec`:
  - The nil disjunct `⌜h = GoInterface.nil⌝` becomes `(⌜h = GoInterface.nil⌝ ∗ bModeTag γ none)`.
  - The post `… ∗ ⌜hookStep P st st'⌝ }})` becomes `… ∗ ⌜hookStep P st st'⌝ ∗ bHooked γ st'.S }})`.
- `hookFnSpec`, `hooksReq`, `hooksReqD`: the same post change. `hooksReqD_of_hooksReq` and `commitReqD_of_commitReq` pass the witness through.
- `storage.saveSpec` and `saveReq` (InvHooks): the post gains `∗ □ ∀ vb, bHooked γ (st'.put mvcc.metaBI schema.confStateKeyBytes vb false).S ∧ bHooked γ st'.S`. This is because `OnPreCommitUnsafe` puts `confState` after the save. The Spec text of `BackendHooks.OnPreCommitUnsafe.spec` gains `∗ bHooked γ st'.S` in its post.
- The server's theorems need no text change: `ci_hookFnSpec` and `cindex_hookFnSpec` instantiate `hookFnSpec`, and `ci_saveSpec`/`ci_saveFreeze` instantiate `saveSpec`/`saveReq`. Their proofs change (section 3).
- `ci_hook_backend(_run)` and `ci_hook_freeze_run`: the post gains `∗ □ ∀ vb, bHooked γ (…put… vb).S ∧ bHooked γ st'.S`.

**`kbStepI`, `kbSyncI`: unchanged.**

**`kbIcLaw`**
```lean
-- old
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗
-- new
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (Hk : Data → IProp GF) (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), □ Hk S -∗ KB Dl Dn -∗ obsInX γ P W Pk S X -∗
```
The last line is unchanged.

**Laws about `kbIcLaw`**
- `kbIcLaw_lift`: premise unchanged; it gains `(Hk : Data → IProp GF)` and concludes `kbIcLaw γ P W Pk KB Hk (fun _ S => IC S)`. It ignores the witness, so `kbIcLaw_floor` and `kbIcLaw_srvIcKV` need only an argument.
- New `kbIcLaw_liftH`, whose premise is `□ ∀ S X, □ Hk S -∗ obsInX … S X -∗ |={…}=> obsInX … S X ∗ □ IC S`.
- `kbIcLaw_conj`: both laws and the result at one `Hk`.
- `kbIcLaw_old_new`: concludes at any `Hk`.

**`certK`, `certK_get`**
```lean
-- certK new (gains Hk before IC)
def certK (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (Dn S : Data)
    (Hk : Data → IProp GF) (IC : Data → Data → IProp GF) : IProp GF :=
  iprop((∃ (X : VData) (R : IProp GF),
      ⌜(F ⊢ obsInX γ P W Pk S X ∗ R) ∧ (obsInX γ P W Pk S X ∗ R ⊢ F)⌝ ∗ □ Hk S) ∨ □ IC Dn S)
-- certK_get new statement
    kbIcLaw (GF := GF) γ P W Pk KB Hk IC ∗ certK γ P W Pk F Dn S Hk IC ∗ KB Dl Dn ∗ F ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗
      KB Dl Dn ∗ F ∗ □ IC Dn S
```

**Mode-indexed definitions**
- `kbIcM`: `| .crash _ KB IC _ Hk _ _ _ _ _ _ => kbIcLaw γ P (W γ) (Pk γ) KB Hk IC`.
- `cmtCert`: `| .crash _ _ IC _ Hk _ _ _ _ _ _ => certK γ P W Pk F Dn S Hk IC`.
- `cmtInvKc`:
  - Its parameters become `… (Out : Data → IProp GF) (Hk : Data → IProp GF) (gic gout ghk : GName) (γt : GName)`.
  - In the body, `kbIcLaw γ P W Pk KB IC` becomes `kbIcLaw γ P W Pk KB Hk IC`.
  - After the `gout` pair it gains `bModeGhk γ ghk ∗ savedPredOwn ghk DFrac.discard Hk ∗`.
- `cmtInvM`, `newOutM`, `openOutM`, `recInv` and `bkRecAt` (InvNew) pass `Hk ghk`.
- `newFileM` (crash case) gains `∗ savedPredOwn ghk DFrac.discard Hk`.
- **`isBackendX`, `isBackend`: unchanged text.**

**`unsafeCommit`**
1. In the no-request branch, the nil case becomes `icases Hhs with (⟨%Hnil, #Htn⟩ | …)`. Its `bHooked` comes from the left disjunct.
2. `wp_join`'s invariant at line 124 gains `∗ bHooked γ st'.S`, produced in all three branches.
3. Move `isBackend_cmtInvE` (line 246) above `hReset` (line 229). In the crash case, `bModeTag_agree` refutes `bHooked`'s left disjunct, and `bModeGhk_savedPred_agree` gives `▷ (Hk' st'.S ≡ Hk st'.S)`. The `hReset` step strips the later, leaving `□ Hk st'.S`.
4. Line 279 frames it into `certK`'s left disjunct.

The Spec text of `batchTx.commit` is unchanged (`cmtCert … md`). Its proof, `CommitK` and `RegWindow` follow `certK_get`.

**Which axioms reach each definition.** I did not run the scan.

| Reached by the 27 axioms (via `isBackend`) | Expected to reach none | To scan |
|---|---|---|
| `BMode`, `cmtInvKc`, `kbIcLaw`, `hooksSpec`, `bModeTag`, `bHooked`, `bModeGhk` | `certK`, `cmtCert`, `certK_get`, `kbIcLaw_*` (theorems); `hookFnSpec` | `kbIcM` (in the Spec `bootIcLaw`); `hooksReqD`/`hooksReq` (via `commitReqD` in `Spec/mvcc/Api.lean` 340); `hooksOk`/`openPre` (via `bootOk*`?) |

The 27 axioms are `EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}`, `auth.NewAuthStore`, the four `bootstrap.wp_proof*` (through `bootOkK`/`bootOkRK`'s backend rows), `etcd_dist.{NewPeerHandler,RequestProgress,Serve,Watch}_dist` and the 15 `authd.*_dist`.

There is no committed `nomention isBackend` collection. The only `nomention` collections are d6-4a, d6-a2 and etcd-safe-criterion. The "3b-s3" scan and B4R-N1's (`notes/axiom-review/b4r-n1-cmtinvkc.md`:99) were scratch runs.

## 3. The server's `Hk`

**Saving it.** `srvHk` is saved at `ghk` when the backend opens. `bModeGhk γB ghk ∗ savedPredOwn ghk DFrac.discard (srvHk …)` goes in the published `Ir` (`srvRowPub`, persistent), so the hook can name it. In plain mode, `bHooked`'s left disjunct comes from `isBackend`'s tag.
```lean
/-- The save's certificate of `S`: stored index `k`, its committed pair, the raft-term row, and the store's
log at the save. -/
def srvHk (cl : Cluster) (π : ApplyPhys) (γ : SrvRaft) (γw : GName) (S : Data) : IProp GF :=
  iprop(∃ (k tm : w64) (nm : SrvLate) (γr : ReadNames) (L : mvcc.Log),
    ⌜dget S schema.metaName schema.ciKeyBytes = encMeta k ∧
     dget S schema.metaName schema.termKeyBytes = encMeta tm⌝ ∗
    (⌜k = W64 0⌝ ∨ □ srvCIPair cl k tm) ∗ metaRkOk cl π (k, tm) (metaRaftTermOf S) ∗
    latePub γw nm ∗ ⌜γr.raft.raft = γ ∧ γr.kv = nm.γk ∧ γr.raft.pre = nm.pre ∧ γr.raft.ai0 = nm.ai0⌝ ∗
    srvSavedAt γr k L)   -- new, persistent: at the save at k the store's log was L = kvModel of the prefix to k
```

**Minting it** in `ci_hook_backend_run` and `ci_hook_freeze_run`, right after `metaTMR_after_save`:
- `metaAfterSave mm k tm` gives the ci and term keys.
- `hook_pairP` gives `srvCIPair`.
- The raft-term row comes from `HTMR`.
- `commit_save_au`'s `Hkd`/`Hmono` (every entry ≤ k processed, none above with buffered writes), with `kvsN` opened (hook mask `⊤`; `kvStoreInv` via `srvRow`'s `srvImgIr`), gives `srvSavedAt`. This needs `kvNxAt` (B2).
- `srvHk` mentions only rows outside the `confState` key, so it survives `OnPreCommitUnsafe`'s put. That gives the `∀ vb` conjunct.

**`kbIcLaw_srvIcKV`.** The text stays the same apart from `Hk := srvHk …`, via `kbIcLaw_lift`.

**New `kbIcLaw_srvImgK`**, via `kbIcLaw_liftH`. Under premise `□ srvHk S`, it concludes `∃ A c u, srvRLogLb A ∗ ⌜uint.Z k = ai0 + |A|⌝ ∗ □ mvccImage S (kvModel A) c u`. The proof:
- `srvIcKV_law` gives `mvccImage S σ.log`.
- The two `hkOwn` halves (`obsInX` and `metaTMR`) agree, so `mm.1 = k`.
- **Open lemma 3a:** `srvSavedAt γr k L ∗ ⌜ci S = k⌝ ∗ mvccImage S σ.log ⊢ mvccImage S L`. Candidates are an mvcc lemma ("two images of one `S` along a prefix differ by no-op entries") or a "saved, not since written" flag in `consInv`. **This is the new obligation.** Without it, the witness gives only the index tie.

**What remains for `bkImgAny`, and where each part could come from at the save**

| Part of `bkImg` | Status | Source |
|---|---|---|
| stored index `i` (`imageRestAt` .1) | available | `srvHk`'s `k` |
| term key | available | `srvHk`'s `tm` |
| `bkTermRow A D` | available | `srvCIPair cl k tm` plus `srvRLogLb A` agreement |
| rest buckets (`bkRestAtNAL`, `authBucketsAt`) | not in the hook's frame | needs a persistent per-index record `restAt γA k` in `consInv`, minted at each entry's `writes_done` (the apply thread writes those buckets) |
| `confRowW`/`confAt` | the `confState` key is written after the save | mint in `OnPreCommitUnsafe` after the put, from `isBackendHooks`' `confState` field tied to `confAt` by a stronger `BackendHooks.SetConfState` spec. The save-time `Hk` can't carry it. |
| `crevOf ρo.kv A` | `srvIcKV` gives only `crevOk` | either `kvStoreInv` ties `σ.crev = crevOf γk A` at the applied index, or `bkImg` is weakened to `crevOk` (a dist/crash text change) |

## 4. Collection `etc/tcb-collections/d6-hk-hookWitness.txt`
```
# d6 hook witness (#84, coordinator-E): BMode.crash gains Hk/ghk, the hook contracts return bHooked, kbIcLaw takes
# □ Hk S, certK's left disjunct carries it: the axioms whose statements reach the changed names, definitions unfolded
# (`nomention`; etc/tcb-report.py --help). Run at lean <sha> and after the edit; the `mention AXIOM NAME` lines must be
# the same set (the 27 axioms reaching isBackend are expected on kbIcLaw, BMode, hooksSpec, cmtInvKc; certK, cmtCert,
# hookFnSpec none; hooksReqD and kbIcM as recorded). An axiom reaching a changed name changes meaning: axiom-skill
# re-review of the 27, as B1.
# `axioms ^$`: no axiom/sorry/opaque entries, only the criterion's.
#   etc/tcb-report.py --collection etc/tcb-collections/d6-hk-hookWitness.txt
roots .
axioms ^$
nomention kbIcLaw
nomention certK
nomention cmtCert
nomention BMode
nomention hooksSpec
nomention hookFnSpec
nomention hooksReqD
nomention cmtInvKc
nomention kbIcM
# The reach recorded at lean <sha> (paste the pre-edit run's `mention` lines here):
```
I'd also add `nomention bHooked`, `bModeGhk`, `hooksOk` and `saveSpec`. They are new or changed names the 27 can reach.

## 5. Breakage per file (estimated lines)

**Backend**

| File | What changes | Lines |
|---|---|---|
| InvBackend | 8 patterns, 4 tuple sites, 6 destructurings; new `bModeGhk` + 2 laws + `bHooked`; hook contracts and `hooksReqD_of_hooksReq`; `kbIcLaw`, its laws, `certK(_get)` | about 120 changed, 50 new |
| `batchTxBuffered__unsafeCommit` | 1 pattern; 3 branches; agreement and later | +35 |
| `batchTx__commit` (3), CommitK (4), RegWindow (2) | `certK`/`kbIcLaw` arguments | +15 |
| InvNew | 4 patterns, `newFileM`/`newOutM`, `recInv`/`bkRecAt` (12 uses) | +30 |
| NewAlloc | 1 constructor, 2 tuple sites, `cmt_alloc_crash`, tag before Löb | +30 |
| newBackend (2 + 4 `recInv`) | | +15 |
| RegSnap, `backend__Close`, `backend__Snapshot` | 1 pattern each | 3 |
| HooksLaws (`hooksOk_nil` at `none`), HooksLoeb, InvBatch (destructure), NewHooks, `hooks__OnPreCommitUnsafe` | | +25 |

**Storage**

| File | What changes | Lines |
|---|---|---|
| InvHooks | `saveSpec`/`saveReq` posts, `saveReq_of_saveSpec` | +10 |
| `BackendHooks__OnPreCommitUnsafe` (Proof + Spec) | the `∀ vb` conjunct at the put | +15 |
| HooksBackend | 3 theorems | +15 |
| InvOpen | `openPre` passes `md.tagOf`; `openOutM`; `freshK_plain`; `openPre_keep` | +12 |
| Spec `backend/New`, `newBackend`, `OpenBackend` | `hooksOk … md.tagOf` | 3 |

**Server**

| File | What changes | Lines |
|---|---|---|
| CindexBackend | 6 hook theorems mint `srvHk` (or `bHooked` left in plain mode) | +60 |
| SrvIcLaw | `srvHk`, `srvSavedAt`, `kbIcLaw_srvImgK` (lemma 3a open) | +80 |
| SrvRow | `ghk` in `srvRowPub` | +15 |
| bootstrapBackend | 3 patterns, 1 tuple site | +10 |
| CrashContractK (2), FirstContractK (1) | `Hk ghk` parameters | +10 |
| Spec `bootstrapBackendRestartAt` | `openFrameM` pattern; `bootIcLaw` text unchanged | 1 |
| BuildLemmas, SnapApplyDefs | `hooksOk` uses | 4 |
| `EtcdServer__snapshot`, SnapSendBranch | already through `ci_saveFreeze`; recheck | 0–10 |

**dist/crash**

| File | What changes | Lines |
|---|---|---|
| KBStep | 4 constructor uses; `kbIcLaw_floor` gains `Hk`; generic | +12 |
| RecPreK | 5 constructor uses | +10 |
| CrashImageK, InvCrashImage (11 `bkRecAt`) | | +20 |

Total: about 40 files, roughly 700 lines. The risk is lemma 3a. Prove it (or settle the `consInv` flag) before editing the backend.

### Critical Files for Implementation
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/backend/InvBackend.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__unsafeCommit.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/CindexBackend.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvIcLaw.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/InvHooks.lean (and /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/backend/InvNew.lean)