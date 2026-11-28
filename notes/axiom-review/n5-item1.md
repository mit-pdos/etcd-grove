# N5 item 1: `KV_DeleteOn_dist` / `Txn_CommitOn_dist` without the shape premises (2026-11-28)

An independent review, by the `axiom` skill, of commit `51de381d70` (branch `etcd-safe-n5/2026-11-28`, on lean
`de8cdefa7f`). The commit strengthens two interim trust-boundary axioms by dropping premises:

| axiom | file | dropped from the pre |
|---|---|---|
| `etcd_dist.authd.KV_DeleteOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/KVDeleteOnDist.lean` | `auth.reqShape key rangeEnd ∧ kvShapeAll (irrDeleteRange (deleteWireOf (opDeleteModel key opts)))` |
| `etcd_dist.authd.Txn_CommitOn_dist.wp_proof` | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TxnCommitOnDist.lean` | write arm: `∀ tw, tw.toModel = txnWireOf b.model → kvShapeAll (irrTxn tw)` |

Go at the pin: the etcd fork `upamanyus/etcd` at `18ab647b0` (`etc/goose.py`'s etcd project, `examples/go.mod`).

## Verdict: SOUND

No counterexample. The premises were added on 2026-11-27 (`onpairs-deleteon.md`, `txnshape-narrowing.md`)
because the auth model's verdict was then the coverage `auth.covers`, vacuously true on an empty or inverted
range, while Go's `Contains` refuses some of them. A refused request then had `grantedAt` in the model, and
`writeAuD`'s update applied its puts. Since N1b-1 the verdict in every trusted definition the two axioms reach
is `auth.coversX`. `coversX` transcribes the permission cache's query on the exact tree Go builds, and the
in-process proofs show it is Go's answer for every query. On the cases the strengthening newly admits, the model
refuses what Go refuses and grants what Go grants. The Go test (below) confirms this on 16 cases. The other
conjuncts of the success posts do not depend on the shape.

No condition beyond the standing one of every dist axiom: the cluster runs the pinned fork. One dependency
is new and worth recording for a future pin change (Remark, below).

## The claim, in plain words

For a writing request from principal `P = principalOf cfg`, auth on:

1. **Update.** `writeAuD` (`AuthViewDist.lean:151`) is `□ kvAu1G γk (kvOpStep op) (opGrantD γk P op L₀) Q`. The update
   commits only together with `opGrantD … σ`, which is `writeGrantG` (`ProposeOn.lean:351`): some committed prefix
   `L ⊒ L₀` with `grantedAt γk srvAuthSt0 (withHeader rq hm) L`, and σ is `L`'s KV state. The state becomes
   `kvOpStep op σ` only for a request the model grants after `L`.
2. **Success.** On `err = nil`: `writeCheckedD` (`AuthViewDist.lean:159`), the same `grantedAt` at a committed `L ⊒ L₀`.
   Delete also claims `m.deleted = |rangeIn σ.kvs o|`, `m.prevs`, `m.hdr.revision = (kvOpStep (.deleteRange o) σ).rev`
   and `kvLogOk`. Txn claims `m.succeeded`/`m.resps` from `srvRunTxn`, the revision, and `kvLogOk`.
3. **Error.** The error arm claims nothing.

`grantedAt` (`ProposeOn.lean:182`) is `kvGrantedL` of the auth state after `L`. `kvGranted`
(`KVAuthModelDefs.lean:239`) holds when, for every `x ∈ reqPerms rq`, auth is off, or the revision is non-zero
and not stale, and the user exists and either is root or passes `auth.coversX st u x.2.2 x.1 x.2.1`.
`reqPerms` (`KVAuthModelDefs.lean:212`) is:
- a delete: its write, plus a read under `PrevKv`;
- a txn: each comparison's read, plus `opsPerms` of both branches, recursively into nested txns. A get gives a
  read, a put gives `putPerms` (write, plus a point read under `PrevKv`), a delete as above.

The axiom is sound when, for every request that reaches the log, `grantedAt` is Go's apply-time verdict, and
the KV step and success facts are Go's outcome.

## Checks

### 1. Which requests the strengthening newly admits, and how Go handles each

`kvShapeAll rq` is `∀ x ∈ reqPerms rq, auth.reqShape x.1 x.2.1`, where `reqShape k e` is
`k ≠ [] ∧ (e = [] ∨ e = [0] ∨ k < e)` (`auth/Model.lean:235`). A request outside it has a permission with an empty
key, or with a range end `e ∉ {[], [0]}` and `e ≤ k`. The cases:

- **Empty key.** Every such request is refused by the gRPC layer before it is proposed:
  - Go: `checkDeleteRequest`, `checkRangeRequest`, `checkPutRequest`, and `checkTxnRequest`'s comparisons and
    `checkRequestOp`, recursively (`server/etcdserver/api/v3rpc/key.go:153-231, 324-339`).
  - Nothing is proposed, so the update never commits, and the client gets `ErrGRPCEmptyKey`: the error arm.
  - Delete's old `reqShape key …` was on the caller's key, not the wire key. With clientv3's options, an empty key
    changes only under `WithPrefix`/`WithFromKey`, which set the end to `"\x00"`. That end is still excluded by
    `rangeEnd ≠ [W8 0]`. Otherwise the wire key stays empty, and the request is refused as above.
- **End `"\x00"` (from-key).** Excluded, unchanged: `rangeEnd ≠ [W8 0]` (Delete) and `txnNoZeroEnd`, which covers
  comparisons and both branches, nested included (`InvRequest.lean:1463`, `opPerms_noZero`).
- **Prefix ranges.** `WithPrefix` on a non-empty key gives `k < prefixEnd k`, or `"\x00"` when the key is all
  `0xff`, which is excluded. These requests were already shaped, so nothing changes for them.
- **Empty `[k,k)` and inverted `[k,e)`, `e < k`, with `k ≠ []`.** This is the only new case. It reaches the apply
  thread:
  - Go has no pre-proposal permission check for a write. `EtcdServer.DeleteRange` and `Txn` go to `raftRequest`
    (`v3_server.go:311-324, 326`).
  - The apply-time checks are `authApplierV3.DeleteRange` (`apply/auth.go:103`) and `Txn` (`:117`), through
    `checkTxnPermission`/`checkTxnReqsPermission` (`:128, :140`; `checkPutAuth` `:73`).
  - Each check is `isOpPermitted` (`server/auth/store.go:868-907`), then `isRangeOpPermitted`
    (`range_perm_cache.go:110`). A non-empty end is answered by `checkKeyInterval` (`:73`): `Contains` of
    `NewBytesAffineInterval(key, end)` on the user's tree, which `getMergedPerms` builds (`:24`).
  - Go's `reqPerms` walk matches the model's: the delete's write then its `PrevKv` read; the comparisons; both
    branches; nested txns recursively.

### 2. `coversX` is Go's `Contains` on these ranges

- **The model.** `coversX` (`auth/Model.lean:288`), for a non-empty end, is `adt.containsT (queryIvl key end)
  (treeOf op (userPerms st u))`:
  - `treeOf` (`:276`) is the `insertRB` fold of `permIvl` over the user's roles' permissions in stored order, as
    `getMergedPerms` inserts them. A point becomes `[k, k++"\x00")`, an end `"\x00"` becomes open, and an unknown
    `PermType` is skipped.
  - `containsT` (`adt/Contains.lean:165`) is `Contains`' loop, `scanFrom`, over `RbT.visitL` (`adt/Tree.lean:428`).
  - `visitL` transcribes `intervalNode.visit` (`pkg/adt/interval_tree.go:151`), including the `v > 0` branch's
    `maxiv` test.
  - `ivlCmp` (`adt/Model.lean:43`) transcribes `Interval.Compare` (`interval_tree.go:59`). `affCmp` (`:37`)
    transcribes `BytesAffineComparable.Compare` (`:925`), with `""` as the top.
- **The proofs, for any query.** These are proved theorems, not axioms (`etc/tcb-baseline.txt` has no `adt` or
  `auth` check axiom):
  - `adt.intervalTree.Contains_bytes.spec` (`Spec/go_etcd_io/etcd/pkg/v3/adt/intervalTree__Contains_bytes.lean`)
    gives `r = containsT (bs, es) T` with no premise on the query.
  - `getMergedPerms`' spec gives `treeOf` (`Spec/go_etcd_io/etcd/server/v3/auth/getMergedPerms.lean:29`).
  - `InvAuth.lean:189`'s `cacheVerdictP` gives `coversX` for every request.
- **The stored order.** The tree's shape, and so the answer on an inverted query, depends on the order of the
  permissions. The model follows Go here:
  - **Roles.** `UserGrantRole` keeps `user.Roles` sorted (`sort.Strings`, `store.go:544`). The model's
    `userGrantRoleR` takes the unique strictly sorted permutation (`auth/Steps.lean:211`).
  - **Permissions.** The fork's `RoleGrantPermission` drops the permissions on the range, appends the new one and
    sorts by (key, range end) (`store.go:808-811, 819`). The model's `grantPerms` is `permInsert` into the sorted
    list (`Steps.lean:275`). The ranges in a role are distinct, so the order is canonical.
  - **The cache.** It is rebuilt from the backend after every admin change, at boot and at recovery
    (`refreshRangePermCache`). Every member applies the same log, so every member builds the same tree.
- **The old note's concern.** `txnshape-narrowing.md` noted that two users with the same permissions inserted
  in a different order can get different verdicts. That is now inside the model: the order is a function of the
  auth state.

### 3. Refusals are not applied; grants are

- **Refused.** `kvGranted` is false, so `grantedAt` is false, `opGrantD` cannot be supplied, and the update does
  not commit. Go returns the check's error before `applierV3.DeleteRange`/`Txn`, with no mvcc write txn and no
  revision change. The client gets `permission denied`: the error arm.
- **Granted.** `grantedAt` holds at `L`. Go runs the backend applier, and the model's step is `kvOpStep`.

### 4. The other conjuncts on empty and inverted ranges (item 2 of the brief)

- **Delete.**
  - `rangeIn` (`cache/v3/InvEtcd.lean:788`, `inRange` `:774`) is `key ≤ k ∧ k < end`, which is empty for `end ≤ key`.
    Go's `treeIndex.visit` stops at the first item not below `end`, so it returns nothing.
  - So `m.deleted = 0`, and `m.prevs = []` under `PrevKv`.
  - `kvOpStep (.deleteRange o) σ = σ.commit (delChanges …)`, and `KVState.commit σ [] = σ`
    (`KVModelDefs.lean:983`), so the claimed revision is `σ.rev`. Go's write txn with no changes does not bump
    `currentRev`.
  - `kvLogOk` is unchanged.
- **Txn.** `srvRunTxn` on a comparison or get over an empty or inverted range is the KV model's. That model is
  mode-independent and was never shape-premised (the auth-off contracts take every range), so the shape premise
  never carried it.
- **Grant.** `writeCheckedD`'s `grantedAt` is the same predicate as the update's. Its only dependence on the
  shape was `covers` versus `coversX`, which N1b-1 removed.
- **No other conjunct of either pre mentions the shape.** The remaining pure premises are `¬opDeletePanics`,
  `t = 3`, `rangeEnd ≠ [0]`, `opSizeOk`, `txnModelIn`, `txnReadonly`, `txnPlain`/`txnPlainL`, `txnNoZeroEnd`,
  `txnNestOk` and `txnSizeOk`.
- The read-only txn arm never had the premise.

### 5. The in-process counterparts and the gate

- `client.client_delete_on` (`Proof/go_etcd_io/etcd/client/v3/ResultsOn.lean:262`) and `client.client_txn_on` (`:367`)
  are proved with no shape hypothesis. So are the service specs `etcdDeleteSpecOnW`/`etcdTxnSpecOnW` that the
  server side registers, and the apply-thread specs (`notes/nomode-n1b.md`, "Statements that lost premises").
- The `dist-axiom-diff` pairs' changed `dev` lines (`etc/dist-axiom-diff-allow.txt`) now record only the end of
  the pure premises, and the write arm without `kvShapeAll`. That matches the theorems.
- Delete's any-`opts` gap (`onpairs-deleteon.md`) is unchanged in kind. The service spec takes every request, and
  the shape no longer enters it.

### 6. Go test (`examples/axiomcx/n5item1/n5item1_test.go`, build tag `n5item1`)

**Setup.** A three-member auth-on cluster at the fork `18ab647b0`, `go1.27.3`. The file's header says how to run
it. Two users:
- `alice`: READWRITE `[a,c)`, a one-node tree.
- `carol`: READWRITE `[a,b)` and `[c,d)`, a two-node tree whose root is `[a,b)` with right child `[c,d)`.

**Expected verdicts.** Derived by hand from `visitL`/`ivlCmp`/`scanFrom`, which are the Go code's transcription,
so they are the model's `coversX`. The old `covers` grants every one of these ranges.

| case | request | `coversX` | Go | store |
|---|---|---|---|---|
| D1 | alice Delete `[b,a)` | true | ok, deleted 0 | rev 6→6, unchanged |
| D2 | alice Delete `[b,a)` +PrevKV | true/true | ok, deleted 0, prevs 0 | unchanged |
| D3 | alice Delete `[b,b)` | true | ok, deleted 0 | unchanged |
| D4 | alice Delete `[z,y)` | false | permission denied | unchanged |
| D5 | alice Delete `[c,b)` | false | permission denied | unchanged |
| D6 | alice Delete `[c,c)` | false | permission denied | unchanged |
| D7 | carol Delete `[c,b)` | true | ok, deleted 0 | unchanged |
| D8 | carol Delete `[d,b)` | false | permission denied | unchanged |
| D9 | carol Delete `[b1,a)` | false | permission denied | unchanged |
| T1 | alice cmp `[z,y)` + put a1 | false | permission denied | unchanged (put not applied) |
| T2 | alice cmp `[b,a)` + put a1 | true | ok, succeeded, rev+1 | a1 written |
| T3 | alice put a1 + nested delete `[z,y)` | false | permission denied | unchanged |
| T4 | alice put a1 + nested delete `[b,a)` | true | ok, rev+1 | a1 written |
| T5 | alice put a1 + nested else-branch get `[c,c)` | false | permission denied | unchanged |
| T6 | carol cmp `[d,b)` + put a1 | false | permission denied | unchanged |
| T7 | carol cmp `[c,b)` + put a1 | true | ok, rev+1 | a1 written |

All 16 cases match (`--- PASS: TestN5Item1`; the log is `examples/axiomcx/n5item1/output.txt`). The granted deletes' header revision equals the store's
revision before and after, as `(kvOpStep …).rev = σ.rev` claims. D5/D6/D8/D9 and T6 show the tree's shape at
work: a query beginning at or past the end of the user's last interval is pruned in `visit`.

## Remark: a dependency made load-bearing (no condition)

With `covers`, a verdict on a shaped request was independent of the order of a role's permissions. With
`coversX` on inverted ranges it depends on that order, and so on the fork's (key, range end) sort (`18ab647b0`).
Upstream etcd sorts by key only, and `sort.Sort` is not stable, so the dist axioms would not be true of an
upstream binary. They are claims about the pinned fork anyway: upstream already differs on same-key grants,
`issues/etcd-auth-grant-permission-same-key.md`. A future pin change re-checks the in-process side
automatically, since the proofs of `getMergedPerms`/`RoleGrantPermission` would break. The dist axioms have no
such check: the deployed binary must stay the translated revision (`etc/goose.py --check` ties
`examples/go.mod` to it).

## Not tried

- **A Lean counterexample.** There is no candidate: every newly admitted case matched.
- **Evaluating `coversX` in Lean on the test's trees.** There is no warm `.lake`, and the expected verdicts were
  derived by hand from the transcribed definitions.
- **Lease-bearing transactions** (`txnPlainL`, revocable mode). Their lease check is the point
  `coversX k []`, whose keys come from the store, so they are non-empty and shaped. It is unaffected by this
  change, and was reviewed in `f7-txn-review.md`.
