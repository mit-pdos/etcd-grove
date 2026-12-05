# `allVoters` in the cluster's lock invariant: the four `bootstrap` axioms' posts

Review of 2026-12-05 (fresh, non-author; zeldovich coordinator session etcd-grove-f6, reviewer). Branch under
review: `i84ii/2026-12-05` @ `4e36a81edf` (#84 (ii) step 1; land request #8 7443925159). Go at the etcd fork pin
`d60ae05` (`.lake/go-src/etcd`), go1.27.3. No Lean run.

## The change

`membership.rcLockInv` (and its static side condition `rcStatic`) gains `⌜membership.allVoters mem⌝`: every member
of the cluster's map has `isLearner = false` (`api/membership/Defs.lean:218`). Through `bootOk`'s / `bootOkR`'s
`#Hrc ∷ membership.isRaftCluster bc.cl'` the posts of four trusted axioms now also claim it of the cluster Go
returns:

| axiom | statement | how the conjunct reaches it |
|---|---|---|
| `bootstrap.wp_proofOne` | `Spec/.../etcdserver/bootstrapOne.lean` | post `bootOk` → `Hrc` (produced) |
| `bootstrap.wp_proofUnserved` | `bootstrapUnserved.lean` | post `bootOk` → `Hrc` (produced) |
| `bootstrap.wp_proof_dist` | `bootstrapDist.lean` | post `bootOk` → `Hrc` (produced) |
| `bootstrap.wp_proofRestart` | `bootstrapRestart.lean` → `bootstrapRestartContract` (`InvRestart.lean`) | post `bootOkR` → `Hrc` (produced); and the contract's antecedent gains `allVoters (restModel (W64 0) γ.boot L).mem` (`InvRestart.lean:1060`) and `… Ls` (`:1118`) (consumed) |

## Verdicts

| axiom | verdict |
|---|---|
| `bootstrap.wp_proofOne` | **survives** |
| `bootstrap.wp_proofUnserved` | **survives** |
| `bootstrap.wp_proof_dist` | **survives** |
| `bootstrap.wp_proofRestart` | **survives** (the new post conjunct is implied by the new premise and the post's existing `Hmem`; it adds no claim about Go) |

No counterexample program: no covered execution has a learner in the cluster's map when the post holds.

## Q1: which executions each axiom covers, and whether a learner can be there

### The three first-start axioms (`One`, `Unserved`, `_dist`)

Scope, from their statements: the precondition's `bootCfgFresh cfg U` (`InvBoot.lean:605`) is `cfg.NewCluster' =
true ∧ DiscoveryCfg.Endpoints.len = 0 ∧ …`, and `wal.bootRes cfg` is a fresh WAL area. So `bootstrap` takes
`haveWAL = false` (or `true` and then discarded as unsaved, `bootstrap.go:81-101`, which sets `haveWAL = false`) and
`bootstrapCluster`'s `bwal == nil && cfg.NewCluster` case (`bootstrap.go:379-394`): `bootstrapNewClusterNoWAL`
(`:428-461`), discovery's re-build skipped.

| execution | covered? | learner possible? |
|---|---|---|
| first start of a new cluster | yes | **no**: `NewClusterFromURLsMap` (`cluster.go:79-95`) makes each member with `NewMember(name, urls, token, nil)` = `newMember(…, false)` (`member.go:49-54`); `isMemberBootstrapped` only reads the remote answer; `Finalize` without a WAL does `SetID`, `SetBackend` and `ValidateMaxLearnerConfig` (a read), no `Recover` (`bootstrap.go:561-576`). A stale backend file's `members` bucket is not loaded on this path. |
| join of an existing cluster (`initial-cluster-state=existing`) | **no** (`NewCluster' = true` is a premise) | even if it were: the local cluster `bootstrapExistingClusterNoWAL` returns (`bootstrap.go:396-426`) is `NewClusterFromURLsMap`'s, with only the IDs copied from the remote (`ValidateClusterAndAssignIDs`, `cluster.go:755-783`, sets `lms[j].ID` only). The learner flag arrives later, when the apply thread replays the leader's `ConfChangeAddLearnerNode` (`server.go:2070-2085`). Test `TestReviewJoinAsLearnerLocalVoters` below. |
| discovery | no (`Endpoints.len = 0`) | — (it would also use `NewClusterFromURLsMap`, voters) |
| restart, snapshot, WAL | no (fresh WAL area) | — |
| `promote` mid-life | after the axiom: the proved apply thread | on an all-voter map `ValidateConfigurationChange` returns `ErrMemberNotLearner` (`cluster.go:329`), nothing written; a successful promotion would only set `IsLearner = false`. Keeps `allVoters`. |

A nuance on the author's flag 2(a) (rule8-step1.md, rows 6-8): an existing-cluster join would **not** make
`bootOk`'s `allVoters` false at `bootstrap`'s return; it would break the invariant later, at the apply of a committed
learner add. What keeps the invariant true after the return is the proved apply thread's `ccApplyOk`/`ccWideOk` (B3,
static membership: `committed_voters`), not the first-start scope. A future join variant of these axioms would still
have a true post; the B3 policy is what a dynamic-membership change must revisit.

### `bootstrap.wp_proofRestart`

Scope: `srvFiles` at `bootGo.id cfg U` (a WAL exists, saved), the image premises of `bootstrapRestartContract`
(`imageRestAt … L D` / `… Ls Ds`, whose `bkRestAtL` pins the backend's rest buckets, `members` among them, to
`restModel γk.c0 γ.boot L`'s, with `γk.c0 = W64 0`: `InvRestart.lean:1069`, `:1128`), and now `allVoters
(restModel (W64 0) γ.boot L).mem`.

| execution | covered? | learner possible? |
|---|---|---|
| restart of a member of an all-voter cluster, kept backend (`L`) | yes | no: `Finalize` → `Recover` → `UnsafeLoad` → `MustReadMembersFromBackend` (`cluster.go:256-266`) loads the `members` bucket, which `bkRestAtL` says is `restModel L`'s, whose `.mem` is voters by the new premise |
| restart from a snapshot's backend (`Ls`) | yes | no, same argument at `Ls` |
| restart of a member added as a learner | **no** | its id is `computeMemberID(urls, "", &now)` with a time and no token (`v3rpc/member.go:52`, `membership/member.go:58-80`), not `bootGo.id`; and its backend holds its own learner record, which no `restModel γ.boot L` of a `ccApplyOk` log has: `bkRestAtL` fails, the contract is vacuous |
| restart of a cluster that contains a learner | **no**: the image premise `bkRestAtL` + the new `allVoters` premise | Go does recover the learner (`TestReviewRestartRecoversLearner` below), so this is exactly the case the premises must exclude, and they do |
| restart from a snapshot/WAL whose membership has a learner | no, as above | — |

## Q2: is `restModel` faithful to what the restart recovers?

Within the contract's scope, yes, and the new post conjunct does not depend on more than it did:

- The post's `Hmem ∷ membership.clusterMem bc.cl' (restModel (W64 0) γ.boot L).mem` (`InvRestart.lean:831`) was
  already there: half of `memAt` at `restModel L .mem`. The lock invariant's half agrees with it, so the lock
  invariant's `mem` *is* `restModel L .mem`, and its new `allVoters mem` is literally the new premise. The axiom's
  new claim is a consequence of the new premise and its old post (the proved route agrees:
  `bootstrapRestartContract_of_core` → `Finalize.spec`'s `allVoters mem'`; `NewServer.wp_proofRG` discharges the
  premise with the proved `restart_voters`, `NewServerR.lean:406`, `:527`).
- The encoding: `ccRest`'s `AddNode` puts `memberEnc (ccMemberAt m)` in the bucket and `ccMemberAt m` in `.mem` (the
  same member, the context's `isLearner` included); `memberEnc`'s learner flag round-trips (`apply.memberEnc_id_learner_holds`,
  proved since 2026-12-04). So Go's decode of the bucket gives `.mem`'s learner flags.
- **A known limit, not a falsity:** `ccRest` (`InvRest.lean:329-339`) models conf changes of types `0` (`AddNode`) and
  `1` (`RemoveNode`) only; a `ConfChangeAddLearnerNode` (type 3) or `UpdateNode` (type 2) is `else r`. Go's
  `applyConfChange` adds a learner for type 3 (`server.go:2070-2085`: `AddMember(&confChangeContext.Member)`, whose
  context says `IsLearner: true`). So for a log with a learner add, `restModel L .mem` says "all voters" while Go's
  backend holds a learner. The contract is not false there only because `bkRestAtL` pins the real `members` bucket to
  the model's, which such a disk violates, and because the committed log's policy (`ccWideOk`, B3) excludes type 3.
  The `ccRest` docstring says so ("the server's policy admits no other change, `ccApplyOk`"). Before `ccRest` or
  `allVoters` is relied on under a wider policy, model type 3 (insert `{ccMemberAt m with isLearner := true}`),
  or the new premise becomes a vacuous one.

## Q3: anything else the conjunct makes false

- `rcLockInv` is a mutex invariant: produced by these posts, it must hold at every later `Unlock`. The member
  writers (`AddMember`, `PromoteMember`, `RemoveMember`, `UpdateAttributes`, `UpdateRaftAttributes`, `Recover`) run on
  the proved apply thread or in `bootstrap`; the other axioms that hold the lock (the author's rows 1-5, 10, 11) only
  read or propose. Not re-reviewed here beyond spot checks (`RaftCluster.String`, `cluster.go:213-230`, read-only).
- The `Serve_dist` dependency on B3 (the Cluster service's `MemberAdd{IsLearner:true}` would commit a type-3 change in
  real etcd) is the one place where real etcd can produce a learner; it is outside the model because no program of the
  deployment calls the Cluster service (`etcdSvcRest`) and B3 forbids the commit. Unchanged by this branch, but
  `allVoters` now leans on B3 in one more place (the author's flag 2(b), agreed).
- Nothing found false.

## Go evidence

`server/etcdserver/review_allvoters_test.go` in a scratch worktree of the pin (`d60ae05`), run with
`GOTOOLCHAIN=go1.27.3 go test ./etcdserver/ -run TestReview -v`:

```
--- PASS: TestReviewAllVotersFirstStart        first start: 3 members, all voters
--- PASS: TestReviewJoinAsLearnerLocalVoters   remote 24e1ed20da6055a7 learner=true; local: no learner
--- PASS: TestReviewRestartRecoversLearner     recovered 24e1ed20da6055a7 learner=true, 98521e8c6c48c6da learner=false
```

```go
// first start: NewClusterFromURLsMap(lg, "tok", "a=…,b=…,c=…") -> every m.IsLearner false
// join: local := NewClusterFromURLsMap(a, d); existing := NewClusterFromMembers(7, [a, NewMemberAsLearner(d)])
//       ValidateClusterAndAssignIDs(lg, local, existing) -> every local member IsLearner false
// restart: mbe := schema.NewMembershipBackend(lg, betesting.NewDefaultTmpBackend(t)); mbe.MustCreateBackendBuckets()
//       c1.SetBackend(mbe); c1.AddMember(a, ApplyBoth); c1.AddMember(NewMemberAsLearner(d), ApplyBoth); ForceCommit
//       c2 := NewCluster(lg); c2.SetBackend(mbe); c2.Recover(nop) -> one member IsLearner true
```

The third shows that `Recover` does load a learner when the image has one: the restart axiom's voter claim stands on
its image premises, which exclude it.

## Docstring fixes suggested (no premise change needed)

1. `bootstrap.wp_proofOne`/`Unserved`/`_dist`: one sentence on the new conjunct: true because a first start's members
   are `NewMember(…, nil)` voters (`cluster.go:79-95`, `member.go:49-54`) and `Finalize` loads nothing without a WAL;
   what keeps it after the return is the apply thread's `ccApplyOk` (B3), not the first-start scope.
2. `bootstrap.wp_proofRestart`: the new conjunct of `bootOkR`'s `Hrc` is the new premise at `Hmem`'s members (no new
   claim about Go); `restModel` models no learner add (type 3), so the premise is meaningful only with `bkRestAtL`
   pinning the disk (Q2's limit).
3. The author's flag 2(a) is better phrased as above (a join's `bootstrap` returns voters too; the learner comes from
   the apply).
