# Axiom review: `membership.RaftCluster.Recover.wp_proof` against its translated body, with `clusterImageOk_restModel`

Date: 2026-12-02. Reviewed read-only in the worktree `bootrestart-s3` (branch `s4a-backend/2026-12-02`),
by the `axiom` skill, for coordinator-E's rule (#50, 7357831405): an axiom over a translated body is
proved or reviewed against the body. Go code: the etcd fork as `etc/goose.py` pins it for project
`etcd` (`d60ae0595`, the clone in `.lake/goose/etcd`): `server/etcdserver/api/membership/cluster.go:255-301`
(`UnsafeLoad`, `Recover`), `:580-587` (`Version`), `server/storage/schema/membership.go:83-120, 180-230`,
`server/storage/schema/snapshotmeta/read.go:54-79`, `server/etcdserver/version/downgrade.go:42-76`,
`server/etcdserver/api/capability.go:63-83`. Since lean `56931fab21` `Recover` and `UnsafeLoad` are
translated with their bodies (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.lean`).

- Axiom: `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`
  (`membership.RaftCluster.Recover.spec`, `Spec/.../membership/RaftCluster__Recover.lean`).
- Its premise's only source, the axiom `membership.clusterImageOk_restModel`
  (`Spec/.../membership/clusterImageOk_restModel.lean`), over the opaque `membership.memBucketsOk`
  (`Proof/.../etcdserver/InvRest.lean:659`).
- Candidate future axiom: `membership.RaftCluster.Recover.specFolded` (PROPOSED,
  `Spec/.../membership/RaftCluster__RecoverFolded.lean`; a hypothesis of
  `bootstrappedCluster.Finalize.wp_proof`'s restart arm).

## Verdict: REFUTED (the pair, at the level of the statements); Go panic shown, Lean triple outlined, not built

`Recover.spec` claims that `Recover` re-establishes the cluster's lock invariant, including the version
slot `rcVerSlot` (`Defs.lean:185`: `c.version` nil only while the monotone counter `γcv` is at `0`;
once at `1`, a version). Its docstring's reason: "nil only if the slot was at `0`, because the image's
`cluster` bucket holds a version whenever the cluster's is set (`memBucketsOk`)". That clause of
`memBucketsOk` was added on 2026-11-23 (prove-ps2-bootstage1, #34 stage 1, "Widened"), after both
earlier reviews of these axioms (`clusterimage-ids.md`, `membership-alarm.md`).

But `memBucketsOk c …` is a **pure** proposition about a location `c`, and the only axiom that yields it,
`clusterImageOk_restModel`, yields it for **any** committed log `L'` with no premise relating `L'` to
`c`'s version slot: its `L` is tied to `c` only through the **ids** of `clusterMem c mem` (the ids form,
2026-11-06), and the ids are the boot log's at every `L` (its own docstring says so). So the axiom gives
`clusterImageOk c (restModel 0 boot boot).bk (restModel 0 boot boot).mem` (the boot log's image, whose
`cluster` bucket has no `clusterVersion` key) at any time, including after `c`'s slot has moved to `1`.
`Recover.spec` then accepts that image and claims the slot is kept; Go's `UnsafeLoad` sets `c.version =
ClusterVersionFromBackend()` = nil (`schema/membership.go:184-191`: no key, `return nil`), and the next
`c.Version()` returns nil (`cluster.go:583-585`) where `Version.spec` with `monoNatLbOwn γcv 1` promises
a non-null pointer.

The etcd server itself does not reach this: its callers use `L` = the applied log and `L'` = a snapshot
extending it (`ApplyAllSnapLemmas.lean:182`, `SnapRecvOn.lean:656`, `SnapRecvFacts.lean:528`), and in Go
a snapshot raft hands the server is past its applied index, so its `cluster` bucket holds every version
the server had applied. The statements, however, are about every program and every heap.

## The counterexample

### Go (runs and panics)

A test in a copy of the pinned fork (`server/axrev/recover_test.go`, kept outside the repository, under
the session's `tmp/axrev/`), `GOTOOLCHAIN=local` go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`):

```go
lg := zap.NewNop()
be, _ := betesting.NewDefaultTmpBackend(t)
mb := schema.NewMembershipBackend(lg, be)
urls, _ := types.NewURLs([]string{"http://127.0.0.1:2380"})
m := membership.NewMember("a", urls, "tok", nil)
c := membership.NewClusterFromMembers(lg, cid, []*membership.Member{m})
c.SetID(m.ID, cid)
c.SetBackend(mb)
mb.MustSaveMemberToBackend(m)
mb.MustSaveClusterVersionToBackend(semver.MustParse("3.6.0"))   // image 1: boot log + ClusterVersionSet
be.ForceCommit()
c.Recover(api.UpdateCapability)
v1 := c.Version()
if v1 == nil { return }                                          // the triple's null branch
tx := be.BatchTx(); tx.LockOutsideApply()                        // image 2: the boot log's (no version)
tx.UnsafeDelete(schema.Cluster, schema.ClusterClusterVersionKeyName); tx.Unlock()
be.ForceCommit()
c.Recover(api.UpdateCapability)
v2 := c.Version()
x := *v2                                                         // Version.spec (known): v2 ↦□ x
```

Output, 3/3 runs:

```
recover_test.go:35: first Recover: Version() = 3.6.0
recover_test.go:49: second Recover: Version() = <nil>
panic: runtime error: invalid memory address or nil pointer dereference
	.../axrev/recover_test.go:51
```

(Instead of deleting the key, a second backend from `backend.New` holding image 2 and a second
`SetBackend` give the same run; for the Lean side either works. For the proof, the cluster would be built
with `NewClusterFromURLsMap`, which has a spec, rather than `NewClusterFromMembers`, which has none, and
the version written by a raw `UnsafePut`.)

### Lean (outlined, not built: the task allowed no Lean edits)

The triple `{{ … }} prog {{ RET #(); True }}` from `Recover.spec`, `clusterImageOk_restModel.spec` and
proved specs only:

1. **The cluster, shared, with the apply thread's resources.** `NewClusterFromURLsMap`'s post is
   `clusterOwned` (`Build.lean:93`): `memAt c 1 ms mem`, `version ↦ null`, the mutex free. `SetID` makes
   `rcLocalIDAddr c ↦□ lid`; `memAt` splits into two halves (`clusterMem c mem` is one); `rcLockInv_boot`
   (`Defs.lean`) and the mutex's initialization give `isRaftCluster c` and a γcv. This is what
   `bootstrap`'s proof does for the server's cluster (`BootFinalizeR.lean`).
2. **The backend.** `backend.New`'s post (`newPostKM`, `InvNew.lean:168`) gives `isBackend`, `rbOwn`,
   the reader tokens (`bkRPool_intro`), `bOpen`, `wbTok`; the writes go through the proved batch-tx specs;
   `SetBackend.spec` (`RaftCluster__SetBackend.lean`) returns `clusterBeOn c d.be ∗ rbOwnIn d.γB S r`,
   exactly `Recover.spec`'s resources.
3. **The images' `clusterImageOk`.** `clusterImageOk_restModel.spec` at `L = boot`, `L' = boot ++ [cvs]`
   (image 1) and `L' = boot` (image 2), the members premise holding by the ids (a one-member boot log of
   `m`'s `AddNode`, `ccBootOk`/`ccWideOk` at a `cfg` containing `m`'s id; `clusterVerLogOk` of a
   `ClusterVersionSet "3.6.0"`: `semverValid`, `semverAtMostServer` of `3.8.0-alpha.0`). Its
   `srvRLogLb γ L'` is for a `γ` the axiom does not relate to `c`: here fresh names allocated by the
   proof (`isCommittedLogLb γ.raft.cl l` is mono-list lower bounds plus `cmtFacts`, whose `ev2At` is
   vacuous on a non-empty-V2 entry; the sealed definition is opened with `import all`, which the logic
   allows and only the API checker forbids), or a real single-node raft committing the entry.
4. **The run.** `Recover.spec` twice; `Version.spec` at `known = false` (null: return; else
   `monoNatLbOwn γcv 1`); `Version.spec` at `known = true` gives `v2 ≠ null ∗ v2 ↦□ x`, so `*v2` is safe.

Step 3's freshly allocated raft names are the one unnatural step. The gap does not depend on them: with
the server's own `γ` (`srvRLogLb γ boot` is a prefix of any committed log), the axiom gives the boot
image's `clusterImageOk` to the apply thread at any time.

## The other points, against the body

Each holds, given `memBucketsOk`'s other clauses (decodes, the local member, no removed member, no
downgrade record, an accepted version), which the restModel axiom ties to `L'`'s model:

1. **The members loop** (`cluster.go:282-293`). `snapshotmeta.ReadMembers` (`read.go:54-70`) puts
   `json.Unmarshal(v, &m)`'s result in the map; a value `null` would make `m` nil and the loop's `m.ID`
   a nil dereference, and a bad key panics in `MustParseMemberID`. Both are excluded by `memBucketsOk`
   ("every `members` entry a member's key and encoding under its own id"), true of the model's
   `memberEnc`. Survives.
2. **`ClusterVersionFromBackend`** (`membership.go:180-196`): panics on more than one key (impossible,
   one key name) and in `semver.MustParse` on an unparsable value: the model stores `semverNorm v` of a
   `semverValid` `v`. Survives (but for the slot, above).
3. **`DowngradeInfoFromBackend`** (`:200-230`): panics on a bad JSON or target version; the model's
   `cluster` bucket has no downgrade key (`clusterVerLogOk`: no `DowngradeInfoSet`), so it returns nil
   and the `downgradeInfo.Enabled` branch is not taken. Survives.
4. **`MustDetectDowngrade`** (`downgrade.go:42-55`): `lg.Panic` when `major.minor.0` of `3.8.0-alpha.0`
   is below the stored version; excluded by `semverAtMostServer` over every `ClusterVersionSet` of `L'`.
   (No lower bound, no `Fatal` path.) Survives, under the restModel axiom's premise `clusterVerLogOk L'`.
5. **`api.UpdateCapability`** (`capability.go:63-83`): returns on nil; else under its own global
   `enableMapMu` compares with `curVersion` (`IsValidClusterVersionChange`, no panic: `semver.New` and
   comparisons of non-nil versions) and stores the pointer `c.version` itself in `curVersion` (shared,
   read-only on both sides). The global state is never read by `Recover` and has no spec here. Survives.
6. **The removed map.** A fresh map from the empty `members_removed` bucket: `rcLockInv`'s `∅`. Survives.
7. **The lock.** `c.Lock()`/`defer c.Unlock()` on the mutex of `isRaftCluster`; `onSet` does not take
   it; the logger is `zapLoggerOk` (non-nil). Survives.
8. **Frame: `c.downgradeInfo`** (a caveat, not exploitable today). `UnsafeLoad` writes `c.downgradeInfo`
   under the lock, but neither `Recover.spec`'s precondition nor `rcLockInv` holds that field; the cluster's
   builder holds `downgradeInfo ↦ dp ∗ dp ↦ {Enabled: false}` (`clusterOwned`) and nothing takes it from
   it when the cluster is shared. A holder keeps `↦ dp` after `Recover` stored nil. No spec of an exported
   reader (`DowngradeInfo`, `IsReadyToDowngrade`) exists, so no program reads it through a proved triple
   yet; the first such spec over the builder's points-to would be refuted the same way. Fix: put the field
   in `rcLockInv` (or take it in `Recover.spec`).
9. **Cross-world angle (not tried).** `memBucketsOk`'s "the members include `c`'s local member" is, like
   the version clause, a pure fact about heap state (`c.localID`), derived by an entailment from persistent
   resources. Since `c.localID ↦□` is read-only, the clause is stable in one execution; a fresh-world
   derivation (`ctx-descs.md`'s `crossWorld`) would need the mutex invariant and raft lower bounds in the
   fresh world. Not attempted; the restatement below removes the need to.

## `Recover.specFolded` (PROPOSED) as a candidate axiom

Its shared case is `Recover.spec` verbatim (`specFolded_shared`), so it inherits the refutation. Its owned
case has no slot (the restart makes one afterwards, `rcVerSlot_recovered`, from the loaded value), takes
`downgradeInfo ↦ dp` and gives back `↦ null` (point 8 handled), and its version post (`nil` or a parsed
version) is what Go does. The owned case is sound as far as reviewed. Its "the local member among `ms'`"
leans on `memBucketsOk`'s local-member clause with `lid` from its own `rcLocalIDAddr c ↦□ lid` (point 9).

## Proposed restatement (not applied)

Remove the version clause from `memBucketsOk`: a pure proposition cannot say anything about the slot.
Then either

- **(preferred)** give the apply thread a half of the slot's counter (the lock holding the other half
  with `c.version`), and have `Recover.spec` take that half at `n` with the pure premise
  `⌜n = 1 → clusterVerIn r⌝` (`r`'s `cluster` bucket has the `clusterVersion` key: a decidable fact about
  the image, proved by the callers from `restModel` keeping the version along `L <+: L'`, and from the
  apply thread's invariant tying `n` to its applied log), returning the half; or
- tie `clusterImageOk_restModel`'s `L` to the apply thread's applied log through a resource (not only
  the members' ids), so that the clause's argument ("`c.version` came from `L`") becomes a premise.

Results resting on the two axioms (by `etc/tcb-collections`, not re-run: no build): `server`,
`snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`, `etcd-all-single-process`, `k8s-all-single-process`.
Their runs are not affected in Go (the server's calls are true instances), but the trust base holds a
false statement.

## Not tried

The Lean proof itself (step 5 of the skill: no Lean edits in this task). The closed (adequacy) form.
Interleavings (`Recover` is under the lock; its other readers take it).
