# Proving `membership.RaftCluster.Recover` from its translated body (2026-12-03)

Goal: replace the axiom `membership.RaftCluster.Recover.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`) by a theorem
proving `membership.RaftCluster.Recover.spec` (statement unchanged: S5 uses it) from the body that
bootstrap restart S4-A translated (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.lean`,
`RaftCluster.Recover.impl`, `RaftCluster.UnsafeLoad.impl`), over its callees' specs. The axiom is in
`etc/tcb-baseline.txt` and the collections `server`, `snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`,
`etcd-all-single-process`, `k8s-all-single-process`.

**State: STOPPED at the plan (step 1).** The proof needs things the task's rules reserve for a decision
(new axioms, a change to trusted text, or a change to the lock invariant that the bootstrap axioms'
posts and the bootstrap-restart session's files name). Nothing was proved; no Lean file changed. The
needs are listed under "Blockers"; the plan below is what a proof does once they are decided.

## The body, step by step (Go at the etcd pin, `cluster.go:255-302`)

```go
func (c *RaftCluster) UnsafeLoad() {
	c.version = c.be.ClusterVersionFromBackend()
	c.members, c.removed = c.be.MustReadMembersFromBackend()
	c.downgradeInfo = c.be.DowngradeInfoFromBackend()
}
func (c *RaftCluster) Recover(onSet func(*zap.Logger, *semver.Version)) {
	c.Lock(); defer c.Unlock()
	c.UnsafeLoad()
	c.buildMembershipMetric()
	sv := semver.MustParse(version.Version)
	if c.downgradeInfo != nil && c.downgradeInfo.Enabled { c.lg.Info(...) }
	serverversion.MustDetectDowngrade(c.lg, sv, c.version)
	onSet(c.lg, c.version)                      // api.UpdateCapability
	for _, m := range c.members { if c.localID == m.ID { setIsLearnerMetric(m) }; c.lg.Info(...) }
	if c.version != nil { c.lg.Info(...); ClusterVersionMetrics.With(...).Set(1) }
}
```

`c.be` is the `MembershipBackend` interface (`clusterBeField`: `clusterBkIface mbl`, a
`*schema.membershipBackend` over `d.be`), so the three backend reads are interface calls resolved to
`*membershipBackend`'s methods.

| Step | Callee | Translated? | Spec |
|---|---|---|---|
| lock / deferred unlock | `sync.Mutex.Lock/Unlock` on `isRaftCluster c`'s mutex | Perennial | Perennial's; opens `rcLockInv c γcv` |
| `c.version = …` | `membershipBackend.ClusterVersionFromBackend` | **names only** (`schema.toml`) | **none** |
| `c.members, c.removed = …` | `membershipBackend.MustReadMembersFromBackend` | names only | axiom `schema.membershipBackend.MustReadMembersFromBackend.wp_proof`, **post too weak** (B3) |
| `c.downgradeInfo = …` | `membershipBackend.DowngradeInfoFromBackend` | **names only** | **none** (`json.Unmarshal` of `version.DowngradeInfo`, #24) |
| `buildMembershipMetric` | `RaftCluster.buildMembershipMetric` | yes | proved (`RaftCluster__buildMembershipMetric.lean`) |
| `sv := …` | load of `api/v3/version.Version`, `semver.MustParse` | yes / model | `semver.MustParse.spec` (needs `semverValid` of the server version) |
| downgrade log | `zap.Logger.Info`, `zap.String`, `Version.String` | specs exist | `Logger__Info`, `String`, `Version__String` |
| `MustDetectDowngrade` | `version.MustDetectDowngrade` | **names only** (`version.toml`) | **none** |
| `onSet(...)` | `api.UpdateCapability` | **names only** (`api.toml`) | **none**; writes `curVersion` and `enabledMap` under `enableMapMu`; `capInit` (`api/CapPool.lean`) guards `enabledMap` only, not `curVersion` |
| member loop | `map.forRange`, `setIsLearnerMetric`, `ID.String`, `zap.String/Strings/Bool'`, `Logger.Info` | yes | all exist |
| version log + metric | `version.Cluster`, `GaugeVec.With`, `Gauge.Set` | yes / model | `version.Cluster.spec`, `GaugeVec__With`, `Gauge.Set` (as `setIsLearnerMetric`'s proof uses) |

What the post needs, from the lock and the pre:

- `memAt c ½ ms mem` (lock) and `clusterMem c mem` (pre) combine to the whole `c.members` field; after
  the store, both halves at the new map `ms'` with **`memberAt m ½ (mem' !! k)`** for every member,
  which needs each fresh record's `ID`, `PeerURLs` (and elements), `IsLearner`, **`Name`, `ClientURLs`
  (elements read-only)**, with values `mem'` (`clusterImageOk c r mem'`).
- `rcLocalIn c ms'` (the local member among the loaded keys), `size ms' ≤ 2^62`, `c.removed ↦ rp' ∗
  rp' ↦$ ∅` (the loaded removed map empty).
- `rcVerSlot c γcv` at `b' := (loaded version ≠ nil)`, the apply half (`clusterBeOn`'s `rcVerApp`,
  `rcVerAppAt c γcv' b`; `ghostVar_agree`/update of the two halves, after showing `γcv' = γcv` from
  the two `isRaftClusterV`s' mutex being the same location, as `Version.wp_proof` does).
- The three reads' resources (`bkRPool`, `threadTok`, `rbOwnIn d.γB clusterBkts r`) passed through.
  `memberBkts ⊆ clusterBkts` splitting of `rbOwnIn` as in the existing callers of
  `MustReadMembersFromBackend`.

## Blockers (each needs a decision)

**B1. `membership.memBucketsOk` is opaque, with no laws** (`InvRest.lean:666`, `opaque` in
`etc/tcb-baseline.txt`). Every fact the body needs about the image comes from it: that `members`
decodes (`membersDecode`, the premise of `MustReadMembersFromBackend.spec`) to `mem'` with the local id
among the keys, that `members_removed` is empty, that `cluster`'s `clusterVersion` value (if any)
parses (`semver.MustParse`) and is accepted by `MustDetectDowngrade` (at most `3.8.0-alpha.0`'s
`major.minor.0`), and that `cluster` holds no downgrade key. Nothing in Lean yields any of them from
`clusterImageOk c r mem'`. Options: (a) define `memBucketsOk` (removes the opaque, but changes what the
axiom `clusterImageOk_restModel` claims: it would need its fresh review, and may be false as defined
if the definition is stronger than what the model gives); (b) named law axioms
`memBucketsOk → membersDecode … ∧ …`. Both are outside this task's rules.

**B2. `c.downgradeInfo` is written but owned by nobody** (point 8 of
`notes/axiom-review/recover-translated.md`). `UnsafeLoad` stores `DowngradeInfoFromBackend()`'s result
in `c.downgradeInfo` and `Recover` loads it; neither `Recover.spec`'s pre nor `rcLockInv` holds that
field (the builder's `clusterOwned`, `Build.lean:105`, keeps `downgradeInfo ↦ dp`, and nothing takes
it). So `Recover.spec` **is not provable as stated** whatever the callees' specs. Fix: put
`downgradeInfo ↦ dp ∗ (dp = nil ∨ dp ↦ …)` in `rcLockInv` (a defs change, but it strengthens what
`isRaftCluster` means in the bootstrap axioms' posts `bootOk`/`bootOkR`, and `rcLockInv_boot`,
`rcVerSlot_recovered` are built in `Finalize`'s files, which the bootstrap-restart session owns), or
take the field in `Recover.spec` (forbidden: S5 uses its statement).

**B3. `MustReadMembersFromBackend`'s axiom gives too little.** Its post `membersRead` has each record's
`ID`, `PeerURLs` and `IsLearner` only (`memberReadAt`), not `Name` or `ClientURLs`, which `memberAt`
needs, and its values are `membersOfBk bk` (peer URLs, learner flags), not the `apply.MemberM`s of
`mem'`. Options: strengthen the axiom (trusted text) to the whole record at `membersDecode`'s members,
or translate `readMembersFromBackend`/`snapshotmeta.ReadMembers` with bodies and prove them over the
backend's `UnsafeForEach` and a JSON decoder of `Member` (membership has `jdecMember`/`JsonDec` for
`ConfigChangeContext`; whether it covers the backend's encoding is unchecked).

**B4. Four callees with no spec, all names only:**

- `membershipBackend.ClusterVersionFromBackend`: translatable (a `ReadTx`, `RLock`, `UnsafeRange` of
  one key, `semver.MustParse`), provable over the existing `readTx` specs and `rbOwnIn`, once B1 gives
  "at most one key, its value parses" and "the version's presence", for the slot's `b'`.
- `membershipBackend.DowngradeInfoFromBackend`: the same read, then `json.Unmarshal` into
  `version.DowngradeInfo` (#24). With B1's "no downgrade key" the `json.Unmarshal` branch is
  unreachable, so a translation with bodies and a proof of the empty-range path suffice (the
  unmarshal still has to be translatable or names-only with a spec never applied).
- `version.MustDetectDowngrade`: translatable (`semver.New`, `Major`, `Minor`, `LessThan`, a
  `lg.Panic` excluded by B1's version bound); `semver.New` has a spec, `LessThan` too.
- `api.UpdateCapability`: translatable, but it writes `curVersion` (no guard in `capInit`) and
  `enabledMap` under the writer lock, and calls `version.IsValidClusterVersionChange` and indexes
  `capabilityMaps`; a proof needs `capInit` extended to guard `curVersion` (a proved package fact,
  so no trust change), and the write lock's protocol in `CapPool.lean`'s thread pool.

Without B1-B3, translating and proving B4 alone does not retire the axiom, so none of it was started.

## If decided

The proof file keeps its path; `RaftCluster__Recover.lean` becomes `theorem
membership.RaftCluster.Recover.wp_proof (callee specs …) : membership.RaftCluster.Recover.spec`,
importing only the callees' `Spec` files; the server Link entry comes from
`etc/link-lean-first-server.txt` (`etc/gen-link.py --server`); the `axiom … Recover.wp_proof` lines go
from `etc/tcb-baseline.txt` and the seven collections above, and whatever new axioms B1/B3/B4 bring
are added to them by `--check --update` with the decision recorded.
