# (S) sizing for E: spec text, reach, Finding 4, line total, unknowns

I worked read-only at `/shared/etcd-grove-ba0` (d6-a5b/2026-12-08 @ 47f2d6afd2) and edited nothing. The reach analysis comes from the reach graph in `.lake/tcb.json` (head d5ae352473, `lean` merged); 47f2d6afd2 changed no Lean, so the graph still applies.

**Short version:**
- (S) is about 450–650 lines of proof and spec work.
- (S) moves no axiom fingerprint.
- (S) alone does not close Finding 4.
- **What remains of `hR`'s backend line through `kbIcLaw` comes to about 3.6k–5.3k lines. That is above 3.5k even before a new risk I found (the rest writers have the same ordering gap as Finding 4). With that risk counted, it is about 4.2k–6.5k.**

## 1. Exact text, old → new

**Design choice.** The hook's output `Q` is *consumed* by the commit, and the commit's post carries `P`. `txn.csA` loses its closing wand. The shared `srvApi.csContractA` is **not** changed:
- About 25 writers outside mvcc (auth, alarm, membership, lessor Grant/Checkpoint) use `csContractA`, and 9 of the 27 axioms reach it.
- `mvccDeleter` is **unchanged**. It is the begin step plus the hook, like `KV.Write`; the commit belongs to `lessor.Revoke`. The spec that changes in its place is `lease.lessor.Revoke.spec`.

**`txn/ApiVocab.lean`:**
```lean
-- old
def txn.csA (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(Pre ∗ mvcc.api.hookRun P f Pre Q ∗ (Q ={⊤}=∗ P ∗ Post))
-- new: the hook only; its Q goes to the commit
def txn.csA (P : IProp GF) (f : GoFunc) (Pre Q : IProp GF) : IProp GF :=
  iprop(Pre ∗ mvcc.api.hookRun P f Pre Q)
```

`putAUW`:
- It gains the binders `(P Q : IProp GF)` before `R`.
- Its last conjunct changes:
```lean
-- old
      (lease.winWit (mvccLeases γ) w (mvcc.pendItems σ₀.log (txn.putPend o σ₀)) -∗
        txn.commitAU γ σ₀ (txn.putPend o σ₀) (R σ₀))))
-- new
      (lease.winWit (mvccLeases γ) w (mvcc.pendItems σ₀.log (txn.putPend o σ₀)) -∗ Q -∗
        txn.commitAU γ σ₀ (txn.putPend o σ₀) iprop(|={⊤}=> P ∗ R σ₀))))
```

`delAUW` and `txnBeginAUW`:
- Both gain the same `(P Q : IProp GF)` binders.
- `delAUW`:
  `∀ ok, lease.winWit … -∗ Q -∗ txn.commitAU γ σ₀ (txn.delPend o σ₀ ok) iprop(|={⊤}=> P ∗ R σ₀ ok)`
- `txnBeginAUW`:
  `(lease.winWit … -∗ Q -∗ txn.commitAU γ σ (txn.txnChs log t) iprop(|={⊤}=> P ∗ Qw σ))`
- The abbrevs follow: `putAU … := txn.putAUW γ none o L I P Q R`, and likewise `delAU` and `txnBeginAU`.

**Spec files (`txn/Put.lean`, `Txn.lean`, `DeleteRange.lean`):**
- The binder `Post` is removed.
- `txn.csA P f Pre Q Post` → `txn.csA P f Pre Q`.
- The AUW calls change:
  - `txn.putAUW γ w o L I R` → `txn.putAUW γ w o L I P Q R`
  - `Qr σ -∗ txn.txnBeginAUW γ w log t Qw` → `… txn.txnBeginAUW γ w log t P Q Qw`
  - `txn.delAUW γ w o I R` → `txn.delAUW γ w o I P Q R`
- In the posts:
  - `Post ∗ R σ₀` → `R σ₀` (Put).
  - `iprop(Post ∗ ∃ σw, …)` → `iprop(∃ σw, …)` (Txn).
  - DeleteRange's `Post ∗` before `(∃ te' …)` is dropped.
- The applier folds its `Post` into `R`.

**`lease/lessor__Revoke.lean` (spec):**
```lean
-- old
      mvccBackend γ q B P ∗ hookIs B f ∗ csContractA P f Pre Q Post ∗ …
        auBegin γ σ₀ iprop(lease.winWit γl w (…) -∗ auEnd γ σ₀ dels Y)
  … (⌜id ∈ L ∧ err = GoInterface.nil⌝ ∗ Y ∗ Post ∗ …
-- new (binder Post removed)
      mvccBackend γ q B P ∗ hookIs B f ∗ Pre ∗ mvcc.api.hookRun P f Pre Q ∗ …
        auBegin γ σ₀ iprop(lease.winWit γl w (…) -∗ Q -∗ auEnd γ σ₀ dels iprop(|={⊤}=> P ∗ Y))
  … (⌜id ∈ L ∧ err = GoInterface.nil⌝ ∗ Y ∗ …
```

**`mvcc/Api.lean:827` `Txn.End.contract`** (the write arm and the post change; the docstring's (O5) sentence becomes "the update takes the commit's `Q`"):
```lean
-- old
      | .write σ₀ pend => iprop(mvccBackend γ q B P ∗ (|={⊤}=> P ∗ Z) ∗ AU … COMM Q }> }>) }}
  … | .write _ _ => iprop(mvccBackend γ q B P ∗ Q ∗ Z) }}
-- new
      | .write σ₀ pend => iprop(mvccBackend γ q B P ∗ (Q -∗ |={⊤}=> P ∗ Z) ∗ AU … COMM Q }> }>) }}
  … | .write _ _ => iprop(mvccBackend γ q B P ∗ Z) }}
```
- The new form is strictly more general for clients: the old update `U` becomes `fun q => U ∗ q` with `Z := Q ∗ Z₀`.
- `txn` instantiates `Q := |={⊤}=> P ∗ R σ₀`, the wand is the identity, and `Z := R σ₀`.

**Same change in the leaseDelete law and the internal End spec:**
- `mvcc/EtcdBackend.lean:266` `mvccTxn_leaseDelete.law` (proved, not an axiom):
  - `(|={⊤}=> Pk ∗ Z)` → `(Q -∗ |={⊤}=> Pk ∗ Z)`
  - `mvccReaders γ 1 ∗ mvccBackend … Pk ∗ Q ∗ Z -∗ Ψ #()` → `… ∗ Z -∗ Ψ #()`
- `Api/TxnSteps.lean` (the internal `metricsTxnWrite.End.spec`):
  - `txnEndPreH γ kind (R := True) (Zu := True)` has the write arm `∃ P, hookP γ P ∗ (R -∗ |={⊤}=> P ∗ Zu) ∗ …`.
  - `txnEndXPost`'s write arm `G ∗ R ∗ Zu` → `G ∗ Zu`.
  - The spec's pre becomes `mvcc.txnEndPreH γ kind R Zu`.

**Provability.** `storeTxnWrite__End.lean` already fires the commit step `Hcb` (yielding `HR`) at :76 and :209, before `imod HPu` at :102 and :233, which comes before `Unlock`. So the reorder is local.

## 2. Reach

**Axioms.**
- None of these is a node of the reach graph: `Txn.End.contract`, `txn.*` (Put.spec, csA, putAUW, delAUW, txnBeginAUW), `lessor.Revoke.spec`, `mvccTxn_leaseDelete.law`, `txnEndPreH`, `txnEndXPost`, `endCb`.
- Abbrevs do appear when something reaches them; `*.spec` abbrevs are nodes, which is the positive control.
- The 21 axioms that reach `mvcc.api.isMvcc` reach its *body* (`isMvccPlain`/`isMvccWatchable`, internal invariants), not the contracts. The contracts live in `shapes.law` and the canonical-spec theorems.
- What (S) leaves untouched is reached: `mvccDeleter` (4 axioms), `csContractA` (9), `srvApi.auBegin`/`auEnd`, `mvccTxnI`, `isTxnWriteT`.
- **So (S) moves 0 deep fingerprints.** Of the 27: 21 reach `isMvcc`, 9 reach `csContractA` (overlapping), and `monitorStorageVersion` reaches neither. `--check` should confirm this after the build.
- Adjacent changes do move fingerprints:
  - **P1 as a new `AEnv` field** moves 24 axioms. 22 are in the 27; the other two are new: **`etcd_noRefusal`** and **`EtcdServer.monitorClusterVersions.wp_proof`**.
  - P1 as an `envAus` argument moves only 4: NewPeerHandler, Serve, rangeStream, leaseTimeToLive, all in the 27.
  - **The `confRowW` change to `isBackendHooks`/`csInv` moves the 4 `bootstrap.wp_proof*`** (in the 27).
- I recommend P1 as an `envAus` argument, so that everything stays within the 27.

**Files and estimated lines changed** (counts are grep hits of the spec names):

| Area | Files (uses) | Est. lines |
|---|---|---|
| mvcc spec and internal defs | Api.lean (End 5), EtcdBackend (2), TxnSteps defs | 40 |
| mvcc End proofs | storeTxnWrite/watchableStoreTxnWrite/metrics/txnReadWrite `__End`, Api/{EndApi 2, EndSteps 2, WsEndSteps 1, WriteViewApi 3, RoTxnApi 1, WatchTxnApi 1, LeaseDelApi 2} | 150 |
| txn | ApiVocab (3 defs), 3 Spec files, `ApiLemmas.end_write` plus an AU-frame lemma, proofs Put (2 `end_write`), Txn (1), DeleteRange (2), Write.lean, txn/Results.lean (statement at :208–243) | 130 |
| lease | Revoke spec, `lessor__Revoke.lean` (561 lines, 11 sites), MvccShapes | 50 |
| server appliers | applierV3backend__{Put 2, Txn 2, DeleteRange 2} (frame `Q` through `auEnd_wand`, fire `csContractA`'s wand inside the post's fupd), KVBuild, the LeaseRevoke applier (LessorDerive/LessorApplyReal) | 80 |
| mvccfull | runner__apply (Revoke and End), WriterLemmas (2), ReadLemmas (2), write-End sites in runner__txn/restore/open | 80 |
| **(S) total** | | **≈530 (450–650)** |

**Clients outside the server.**
- No `TopLevelRobustness` statement mentions `isMvcc` or `isKV`; the grep over `Spec/**` and `Proof/**` is empty.
- These exported statements change text: `txn/Results.lean` (the Txn instance), `mvcc/Results.lean:484` `metricsTxnWrite.End.specR` (through `txnEndPreH`), and mvccfull `Link.lean:835` (`Revoke.spec`).
- `etcdserver/Results.lean:627–633` names `isMvcc`/`mvccDeleter`, both unchanged.
- `client/v3`'s `isKV` is a different definition.
- The bbolt and backend scw do not use these specs.
- `KV.Put`, `KV.DeleteRange`, `KV.Compact` and `KV.Restore` keep the old order: they are different functions, so this is not a variant. Their proofs pass `fun q => upd ∗ q` to End.

## 3. Does (S) alone close Finding 4? No.

(S) guarantees that End's update runs on the commit's post, so it can no longer run before the bump. The server's close (`writes_done` in `hook_pre`) still cannot *know* the bump happened. Two more pieces are needed:
- **(a) A bump witness in the commit's post.** `envAus`' end builder must give back something that differs after `au_end_tie`. That could be P1's resource returned in a post-bump state, or a fragment such as "link at `p+1`" minted while `au_end_tie` holds the link's eighth. Returning `Q` unchanged would not do it: the close could not tell bumped from unbumped.
- **(b) A KV close that takes it.** The apply chain must give KV appliers a close over the commit's post, not `csContractA`'s `Q ={⊤}=∗ P ∗ Post`. That touches Contracts.lean (14 `csContractA` uses), Chain.lean (4) and `hook_pre` in `EtcdServer__applyEntryNormal.lean`.
- Writes with no changes (`pend = []`, no bump) use the existing `lkStep_srvLink_closeId`.
- Finding 3 also still needs P1, because the end builder must receive the half at `pending = true` from `Q`.
- **(a) and (b) together: about 150–300 lines on top of (S).**

## 4. Line estimate, everything left on `hR`'s backend line through `kbIcLaw`

| Item | Lines |
|---|---|
| (S) | 450–650 |
| Finding 4 closure, 3(a)+(b) | 150–300 |
| a5 parts 1–2 with P1 (as an `envAus` argument) and `stq` ⅛ | 500–800 |
| gap (ii) (`au_restore_tie`, `ci_swap`, `Close`) | 150–300 |
| owned-`Hk` (~700) plus the `consInv` flag (~100) | 800 |
| `kbIcLaw_srvImgK` (a3-class, the riskiest proof) | 250–450 |
| `restAt` | 400–600 |
| `confRowW` D2 spec change | 200–300 |
| `crevOf` (~150) plus **(S) for `KV.Compact.contract`** (new, §5) | 300 |
| 4b 150–250, 4d 20–40, a4 60–120 | 230–410 |
| a5's remaining wiring (`srvLink` into `isServerCI`, about 25 sites, step 3) | 200–400 |
| **Subtotal** | **≈3.6k–5.3k** |
| **New risk: rest writers' closes ordered after their writes (§5)** | 600–1200 |
| **Total** | **≈4.2k–6.5k, central about 5k** |

The 3.5k threshold is passed even at the low end without the new risk.

## 5. Remaining layers and unknowns

| Layer | Status | Risk |
|---|---|---|
| bbolt `Tx.Commit` (write, sync, meta) | **Examined.** It is proved (`Proof/go_etcd_io/bbolt/Tx__Commit.lean`, over the Fs model); `certK_get` runs at bbolt's commit point (`CommitK.lean:115`, `:334`) inside `hBC`, after the hook. | Low |
| The hooks' callers | **Examined.** `backend.run`'s timer (`backend__run.lean:97`), Commit/ForceCommit (`batchTxBuffered__Commit.lean:50`), `Unlock` at the batch limit (`batchTxBuffered__Unlock.lean:125`) and CommitAndStop all go `batchTxBuffered.commit` → `unsafeCommit` (hook at :143/:161, then `hBC` at :291/:418). The nil-hook and `hooksReq` request paths still need the witness; d6-hk-text already lists that. | Low |
| `restAt` writers | **Partly examined. New finding:** their closes are not ordered after their writes either. `lessor.Grant.spec` takes `csContractA`'s `(Q ={⊤}=∗ P ∗ Post)` independently of the written `Rb rb'`, which comes back only in the post. A timer commit can save between `Unlock` and the apply thread's row update, certifying `mi = i` with rows still at `i-1`. So the rows have to be updated inside the close. That needs an (S)-like change: closes taking the writer's post for about 25 `csContractA` writer specs (lessor Grant/Checkpoint/persistTo/Revoke, 15 auth, 2 membership, 4 alarm), plus AuthSteps/AuthStepsX/LatestTie/InvAuth. The 9 axioms reaching `csContractA` are within the 27. | **High** |
| `confRowW` / `SetConfState` | **Partly examined.** `confRowW` (`InvCrashImage.lean:161`) already admits the conf at `i+1`, so the de-risk's Ψ design fits. It moves the 4 bootstrap axioms. | Medium |
| Compaction vs `crevOf` | **Examined here.** Go sets `compactMainRev` before `SetScheduledCompact`'s lock and hook (`kvstore.go` updateCompactRev). The mvcc proof fires the compaction step at the scheduled-compaction put, after the hook (`store__updateCompactRev.lean` ~:280). But `KV.Compact.contract` hands the step no `Q'`, which is Finding 3's shape. A `crevOf` tie on `A` therefore needs (S) for `KV.Compact.contract` (~150 lines) or a crev case in `ixLinkOk`. | **Medium–high** |
| `KV.Restore.contract` (gap (ii)) | Unexamined: same unordered hook/step shape; `au_restore_tie` may need (S) too (+~150). | Medium |
| Writers outside apply | Briefly examined. `monitorStorageVersion` writes `meta/storageVersion`, but `restBuckets` excludes meta (`InvStore.lean:95`). | Low |
| `kbIcLaw` masks (`applyN` vs `(⊤\db.ns)\cmtN`) and a3's timelessness | Unexamined; owned-hk flagged both as unchecked. | Medium |
| P1's carrier | Not decided. As an `AEnv` field it moves 2 axioms outside the 27; as an `envAus` argument it does not. | Decision |

## 6. The threshold, and restart certification (B4-R) revisited

**At about 3.6k–5.3k lines, or 4.2k–6.5k with the rest-writer risk, the total passes 3.5k.** Per your rule, look at B4-R again before committing.

What a revisited restart-certification route would need, given d6-point1-restart (the restart cannot read the bytes↔model relation, so it must be minted at commit):
1. **A mint point that already has the ordering facts.** The apply thread's own commits (`ci_saveFreeze`, ForceCommit, CommitAndStop) qualify, because the apply thread holds the token, the link and the rows there. Hook-time minting at every commit does not.
2. **What happens to data from timer and batch-limit commits.** Go commits every ~100ms and at the batch limit, and such data can survive a crash. The restart replays only entries above `ci D`, so B4-R would have to either:
   - (a) prove that uncertified data never reaches the restart. That is false for Go, so it would have to become a deployment premise; or
   - (b) certify those commits too. That is today's route, with the same rows (point1 §4).
3. **What could actually shrink the cost:**
   - Narrow what is certified, e.g. take the auth, lease and membership rows out of the crash image's IC as a stated restart assumption. That removes `restAt`, the rest-writer reorder and part of gap (ii), roughly 1.2k–2k lines, at the price of a weaker top-level statement.
   - Use (W) in place of (S) for the KV link alone. That saves roughly (S) plus 3(b), about 600–900 lines, but its exclusion argument is not worked out.

My recommendation: B4-R as such saves nothing. The real decision for E is whether the crash image must certify the rest buckets at all.

### Critical Files for Implementation
- /shared/etcd-grove-ba0/Spec/go_etcd_io/etcd/server/v3/storage/mvcc/Api.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/txn/ApiVocab.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/mvcc/Api/TxnSteps.lean
- /shared/etcd-grove-ba0/Spec/go_etcd_io/etcd/server/v3/lease/lessor__Revoke.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/storage/mvcc/storeTxnWrite__End.lean