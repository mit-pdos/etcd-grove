# Proving `membership.RaftCluster.Recover` from its translated body (2026-12-03)

Goal: replace the axiom `membership.RaftCluster.Recover.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`) by a theorem
proving `membership.RaftCluster.Recover.spec` (statement unchanged: S5 uses it) from the body that
bootstrap restart S4-A translated (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.lean`,
`RaftCluster.Recover.impl`, `RaftCluster.UnsafeLoad.impl`), over its callees' specs. The axiom is in
`etc/tcb-baseline.txt` and the collections `server`, `snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`,
`etcd-all-single-process`, `k8s-all-single-process`.

**State (2026-12-03, third session, fifth stop, handoff):** coordinator-E's final package (#50 7368519976,
7368975889: R-B3 option (a), R-B1, B6, R-B2, B5) was checked against the whole proof before any statement
change, and **a new blocker B7 was found: two semver facts the Recover proof needs follow from no spec or axiom,
only from a new trust-boundary statement** ("Third session" below). Per the rules (no new axiom; anything beyond
the rulings: stop), **nothing was changed**: no statement, no axiom, no baseline or collection line. The ruled
statement changes were not applied either. They would strengthen an axiom (R-B3) and the bootstrap posts (R-B2)
while the axiom they are meant to retire stays (the second session's precedent). Three smaller findings
(B8-B10) go with B7.

**Fourth stop (second session), handoff:** the coordinator's package of rulings
(#50 7368519976: R-B1, R-B2 second form, B5, B6, R-B3 option (b)) was taken up in its order. Done: B5's
check (passes, below); `api.UpdateCapability` and its four callees specified and proved, no trust
(commit `b4d470af12`, "Second session" below). **Stopped at R-B3**: option (b) as ruled (the
same-package mode registering a codec) cannot be built from a jsongen core change alone; it needs a
codec registration at run time and its Lean plumbing, outside the ruling ("R-B3, second session"
below). So R-B1/B6/R-B2's statement changes, the backend reads and the Recover proof were not started
(they are justified only by a provable Recover). The axiom stands; no baseline or collection changed.

**Third stop (first session):** R-B4 translated, `MustDetectDowngrade` proved; stopped on R-B2's
approved form, R-B3 (`**Member` outside the json model), and two new blockers B5, B6.

**Earlier (second stop): the coordinator ruled on B1-B4 (below, "Rulings"); R-B2's first
check found that moving `downgradeInfo` into `rcLockInv` makes the bootstrap axioms claim more, so the
work stopped again for that decision.** First stop: at the plan (step 1). The proof needs things the task's rules reserve for a decision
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

## Rulings (coordinator-E, #50 7368130712) and where they stand

- **R-B1**: define `memBucketsOk` as the four decidable facts, retire the opaque, fresh `axiom` review of
  `clusterImageOk_restModel` against the new meaning, packet item here. Not started (ordered after
  R-B4/R-B3's translation).
- **R-B2**: put `downgradeInfo` into `rcLockInv`, **first checking** whether the bootstrap axioms' posts
  already hand over the field (then a reorganization); stop if the move makes any axiom claim more.
  **Checked (2026-12-03): it would, so STOPPED here, reported.**
  - No axiom's post hands over `c.downgradeInfo` separately. The field appears only in the builders'
    predicates (`clusterOwned`, `Build.lean:105`; `clusterBuilt`, `BootParts.lean:386`;
    `clusterBuiltR`, `BootRestartParts.lean:75`) and in `Recover.specFolded`'s owned case (PROPOSED, no
    axiom). `bootOk`/`bootOkR` have no row for it.
  - `Finalize` (proved) **drops** it: the first-start arm discards it in `icases Hcb with ⟨…, Hrmm, -, -,
    -, Hvc⟩` (`bootstrappedCluster__Finalize.lean:75`), the restart arm leaves `Hdg` unused after
    `Recover.specFolded` (`:359-363`). So it is not a reorganization.
  - Adding it to `rcLockInv` strengthens `isRaftCluster`, which is `bootOk`'s `Hrc`
    (`InvBoot.lean:364`) and so the post of the axioms `bootstrap.wp_proofOne`, `wp_proofRestart`,
    `wp_proofUnserved`, `wp_proof_dist`: each would claim, in addition, that the cluster's lock owns
    `c.downgradeInfo ↦ dp` with its content (`nil`, or a `DowngradeInfo`). It is true of Go in the
    same sense as AR-8's half (the code making the cluster, `Finalize`, would build exactly this, and
    `Finalize` is proved), but it is a stronger claim. It also changes what the axiom
    `membership.RaftCluster.String.wp_proof` relies on through the lock (its pre's `isRaftCluster`;
    `String` does not touch the field).
  - What the move needs if approved: `rcLockInv` (and `rcLockInvG`) gain `∃ dp, downgradeInfo ↦ dp ∗
    (⌜dp = null⌝ ∨ ∃ di, dp ↦ di)`; `rcLockInv_boot` and `rcVerSlot_recovered`'s callers in `Finalize`
    pass `Hdg` (a one-line change in each arm, in the S5 session's file); the first-start arm's
    `rcLockInv_boot` takes the field; every proof that opens the lock and closes it again carries it
    (they frame it; the ones that destructure `rcLockInv` by name need one more pattern).
  **Second form, approved (#50 7368209295): `Recover.spec` takes `∃ dp, downgradeInfo ↦ dp ∗ (dp =
  null ∨ ∃ di, dp ↦ di)` in its pre and returns it at the new value. Not applied: it does not avoid
  the stronger bootstrap claim (found 2026-12-03).** `Recover.spec` is not only `Finalize`'s: through
  `membership.RaftCluster.wp_Recover` (`etcdserver/Link.lean:2920`) it is a callee of
  `EtcdServer.applySnapshot.wp_proof` (`EtcdServer__applySnapshot.lean:88, 438`; `SnapApplyWalk.lean:135`,
  the call at `:1004`), the apply thread's snapshot path in the running server, linked into the
  server's exported results. There the field would have to come from the apply thread's resources
  (`srvObjsOn`'s `clusterBeOn`, or a new row), which come from `bootOk`'s `HclBe`, i.e. from the posts of
  the axioms `bootstrap.wp_proofOne`/`wp_proofRestart`/`wp_proofUnserved`/`wp_proof_dist`: those posts
  would claim the field, the same strengthening as the first form. (`Finalize`'s restart arm calls
  `Recover.specFolded`, PROPOSED, whose owned case already takes the field; its shared case, derived
  from `Recover.spec` by `specFolded_shared`, would need the field too.) The only form that adds no
  axiom claim is one where `applySnapshot`'s proof gets the field without `bootOk`, which none of the
  current resources give.
- **R-B3**: option (b), jsongen's same-package mode on `membership.Member`. Checked: **already done**,
  #24 J3 (2026-11-23): `etc/goose.py`'s etcd project has `jsonmodel_roots` for `Member`,
  `RaftAttributes`, `Attributes`, `ConfigChangeContext`, and `Member.JSONModelUnmarshal` is translated
  (`Code/.../membership.lean:2048`); the decoder of a `Member` inside `ConfigChangeContext` is proved
  (`jdecMember_ConfigChangeContext`). So `Member` is in jsongen's subset; what is left is translating
  `readMembersFromBackend`/`snapshotmeta.ReadMembers` and proving them over the model's `json.Unmarshal`
  (a standalone `Member.JSONModelUnmarshal` spec, from the existing `jdecMember` pieces). Not started.
  **Then found (2026-12-03): `snapshotmeta.ReadMembers` is outside the model, so STOPPED for (a).**
  `ReadMembers` decodes with `m := &membership.Member{ID: memberID}; json.Unmarshal(v, &m)`: the target
  is a `**Member`. The model's `Unmarshal` (`models/encoding/json/v2_decode.go:110`) calls the value's
  own `JSONModelUnmarshal` when its dynamic type has one, else the registered codec; `**Member`'s method
  set is empty (the same-package methods are on `*Member`), and etcd registers no codec (the same-package
  mode emits none), so `getCodec` is `stuck()` (`model.go:133`). jsongen cannot help as configured: a
  pointer root is refused (`jsongen_core.py:700`, "a pointer type (name the type: the codec covers T and
  *T)"; the `*T` case of a codec is exactly the `**T` target, but only a registered codec has it). So a
  proof of `ReadMembers` over the model is impossible, and **translating `readMembersFromBackend`/
  `ReadMembers` with bodies would make the axiom `MustReadMembersFromBackend.wp_proof` false of the
  model** (its body would reach `stuck`): not translated. Choices: (a) strengthen the axiom (the
  fallback; needs the coordinator's go-ahead and an axiom-review entry), or change the model's dispatch
  (a jsongen change: e.g. the same-package mode also registering a codec for its roots, whose `*T` case
  covers the `**T` target) — a change to a trusted generator, for a decision.
- **R-B4**: translate and prove the four callees. **Translated** (commit `cd2f477f57`: schema's
  `ClusterVersionFromBackend`, `DowngradeInfoFromBackend`; version's `MustDetectDowngrade`,
  `IsValidClusterVersionChange`, `isValidDowngrade`, `allowedDowngradeVersion`; api's `UpdateCapability`,
  `curVersion`; `etc/gen-init.py`: `curVersion` a `Loc`; `goose.py --check --project etcd` and
  `gen-init.py --check` clean; the server Link and the eight PkgTables build, exit 0).
  **`MustDetectDowngrade` proved** (`Spec/.../etcdserver/version/MustDetectDowngrade.lean`, vocabulary
  `version.svAccepts xs xc`: `xs`'s `major.minor.0` not below `xc`; proof over `semver`'s `Major`,
  `Minor`, `New`, `LessThan` specs; not linked yet: its only caller is `Recover`).
  Not done:
  - `ClusterVersionFromBackend`/`DowngradeInfoFromBackend`: **blocked by B5 below** for use from
    `Recover.spec`. Their proofs follow `schema.alarmBackend.GetAllAlarms.wp_proof` (interface calls
    `ReadTx`, `reader_RLock` with one `bOpen γ rdOpen` share split from `bkRPool` by
    `bigSepL_replicate_pred`, `rtHeld_rbOwnIn_idle`, `readTx.UnsafeRange.spec`, `reader_RUnlock`).
  - `UpdateCapability`: needs `capMapP` (`api/CapPool.lean`) to also hold `curVersion ↦ cv ∗ (cv = nil
    ∨ ∃ x, cv ↦□ x)` (and `capInit_alloc` the allocation's `curVersion ↦ nil`, passed by gen-init's
    `SPECIAL[_API]` `finish`), and `capInit` to keep `capabilityMaps ↦□ m ∗ m ↦$□ …` with its inner
    maps read-only (the initializer builds them, `Hcm`, and drops them today), for
    `enabledMap = capabilityMaps[curVersion.String()]`; its writer lock through `isRWMutexGuard`;
    `IsValidClusterVersionChange` over `semver.New`/`Major`/`Minor`/`Equal`/`LessThan`; the log line over
    `version.Cluster`, `zap`. No trust involved (a proved package fact).

## New blockers found while proving (2026-12-03, need decisions)

**B5. A proved idle read needs the bucket's claim token, which `Recover.spec` does not take.** Every
proved read of a tracked bucket's idle part goes through `backend.rtHeld_rbOwnIn_idle`
(`storage/backend/IdleRead.lean:107`), which takes `rbClaimToks γ P (· = n)` with `rbOwnIn`
(`GetAllAlarms`' spec takes it). `Recover.spec` (and the axiom `MustReadMembersFromBackend.spec`) take
only `rbOwnIn d.γB clusterBkts r`. So `ClusterVersionFromBackend`/`DowngradeInfoFromBackend` cannot be
proved over `Recover.spec`'s resources. Fix: `Recover.spec` takes and returns `backend.rbClaimToks
d.γB d.P membership.clusterBkts` (a precondition strengthening of the axiom being retired). Its callers
have them: `applySnapshot`'s new backend's `rbClaimToks (fun _ => True)` (`SnapApplyWalk.lean:861`
splits off the auth and alarm buckets' and drops the rest), and `Finalize`'s backend constructor post
(`BootBackend.lean:133`). No axiom claims more, unless a bootstrap post has to carry them (to check:
does the restart's `Finalize` still hold the cluster buckets' tokens when it calls `Recover`?).

**B6. R-B1's "four decidable facts" cannot give `rcLocalIn` for the loaded members.** `memBucketsOk`
today also says "the members include `c`'s local member" (a fact about `c.localID`, heap state: not
decidable from the buckets). Without it, `Recover`'s new lock invariant needs `c.localID ∈ dom ms'`
from somewhere: the old lock's `rcLocalIn` gives `c.localID ∈ dom ms = dom mem` (`memAt`'s halves agree
with `clusterMem c mem`), so it suffices that the image's members have `mem`'s ids. Fix: `Recover.spec`
takes `⌜∀ k, (mem' !! k).isSome = (mem !! k).isSome⌝` (the ids form `clusterImageOk_restModel`
already argues from: the ids of `restModel c0 boot L` are the boot log's for every `L`), and
`memBucketsOk` drops `c` (pure in the buckets and `ms`). A `Recover.spec` change: for a decision.

## Second session (2026-12-03, coordinator-E's package #50 7368519976)

**B5's check: passes.** `Finalize`'s restart arm holds the whole `rbClaimToks d.γB d.P (fun _ => True)` when
it calls `Recover.specFolded`: `newPostKM`'s last row (`HTok`, `bootstrappedCluster__Finalize.lean:344`), given
back untouched in its post (`:481`). It can split off `membership.clusterBkts`' tokens
(`backend.rbClaimToks_split`/`_sub`, `ClaimedLemmas.lean:807-850`) for the call and rejoin them after. On the
applySnapshot path, `SnapApplyWalk.lean:861` keeps only the alarm and auth buckets' tokens of the new backend
(`rbClaimToks_sub` drops the rest): it would keep `clusterBkts`' too.

**`api.UpdateCapability`: proved, no trust (commit `b4d470af12`).**
- New specs and proofs: `semver.Version.Equal` (over `Compare`; returns `decide (compare x y = 0)` for distinct
  pointers), `version.allowedDowngradeVersion` (a fresh `major.(minor-1).0`), `version.isValidDowngrade` and
  `version.IsValidClusterVersionChange` (some boolean, no panic, the versions read-only), `api.UpdateCapability`
  (`lg` nil or `zapLoggerOk`, `v` nil or `↦□`; returns, `True`). Not linked yet: their only caller is `Recover`
  (with `MustDetectDowngrade`, to add to `etc/link-lean-first-server.txt` with Recover's proof).
- The thread bound: `capInit` gave the write guard only under `threadBound GF ≤ 2 ^ 30` (the readers' pool's
  bound), which `Recover.spec` does not have (an instance premise would have been another spec change). The
  guard needs no bound (Perennial's `sync.init_RWMutex` makes the slots unconditionally; the guard comes from one
  of them), so `capInit` now holds it outside the bound.
- Packet item (a defs change, proved package fact; no axiom, no trusted text): `api.capInit`/`capMapP`
  (`Proof/.../etcdserver/api/CapPool.lean`):

  ```lean
  -- before
  capMapP q := ∃ m, enabledMap ↦{q} m ∗ (⌜m = map.nil⌝ ∨ ∃ mm, m ↦$□ mm)
  capInit := ∀ (_ : threadBound GF ≤ 2 ^ 30), ∃ γ, isRWMutexGuard enableMapMu capMapP ∗
    isThreadPoolL capPoolN 0 γ (ownRWMutex enableMapMu capMapP)
  -- after
  capMapP q := ∃ m cv, enabledMap ↦{q} m ∗ curVersion ↦{q} cv ∗ (⌜m = map.nil⌝ ∨ ∃ mm, m ↦$□ mm) ∗
    (⌜cv = null⌝ ∨ ∃ x, cv ↦□ x)
  capInit := isRWMutexGuard enableMapMu capMapP ∗ capMapsOk ∗
    ∀ (_ : threadBound GF ≤ 2 ^ 30), ∃ γ, isThreadPoolL capPoolN 0 γ (ownRWMutex enableMapMu capMapP)
  capMapsOk := ∃ cm cmm, capabilityMaps ↦□ cm ∗ cm ↦$□ cmm ∗ capMapsAcc cmm   -- every value a read-only map
  ```
  `capInit_alloc` takes the allocations' `curVersion ↦ nil` and the capability table (`etc/gen-init.py`'s
  `SPECIAL[_API]` finish builds `capMapsAcc` from its nine inner maps); `IsCapabilityEnabled`'s proof adjusted.

### R-B3, second session: option (b) needs more than a jsongen core change (STOPPED, for a decision)

What the ruling asks: the same-package mode also *registers* a codec whose `*T` case covers `**T` targets. Why
that is not a core-plus-testgen change:

1. **The model's dispatch is fixed** (`models/encoding/json/v2_decode.go:110`, `model.go`). `Unmarshal(data, v)`
   calls `v`'s `JSONModelUnmarshal` if `v`'s dynamic type has it, else `getCodec().Unmarshal`. `**Member` has no
   methods and none can be declared on it, so the only route for `ReadMembers`' `json.Unmarshal(v, &m)` is a
   registered codec. The regular mode's codec already has that case: a closure type `*T` gives `case **T`
   (`unmarshal_cases`), e.g. `examples/models/jsonetcd/json_gen.go`'s `case **membership.Member`. So the
   generator side is easy; registering is the problem.
2. **A codec is registered by running `json.SetCodec`** (one per program: a second registration is `stuck`,
   `model.go`). In the same-package mode nothing runs it: the mode emits methods only, and etcd's programs call
   no `RegisterJSON`. To register, the mode would have to emit an `init()` into membership (model build) that
   calls `SetCodec`. Consequences outside the ruling:
   - Go side: every program importing membership then has a codec registered at init. One that also registers its
     own (a `RegisterJSON` in its main, in a `netmodel` build) would get stuck at the second `SetCodec`.
   - Lean side: membership's initializer would run `SetCodec`, which needs `codecUnset` (half of the model's
     `codec` variable at nil, a boot resource today: "what a deployment that registers a codec takes from its
     boot", `Proof/encoding/json/Registry.lean`) and json's `codecMu`. So membership's `wp_initialize'` would take
     a new init resource (the `PkgInitRes` machinery, propagated through every importer's `InitLinked`), and its
     package fact would gain `codecSetWith fm fu` for the codec's functions, with `unmarshalOk` proofs of the
     generated `jsonUnmarshal` (all its cases, not only `**Member`'s). None of the etcd proofs has a registered
     codec today (no `codecSetWith`/`codecUnset` outside `Proof/encoding/json`).
   - The alternatives that avoid an init-time registration are also outside the ruling: the driver calling a
     codec's `RegisterJSON` (a driver and top-level statement change), or a model change (e.g. a registry of
     per-package codecs that `getCodec` consults; `model.go` is trusted text).
3. So the jsongen core change was not made, no reviewer was spawned, and `readMembersFromBackend`/`ReadMembers`
   were not translated (translated over today's model they would reach `stuck`, which would make the axiom
   `MustReadMembersFromBackend.wp_proof` false of the model).

Choices for the coordinator: (a) the ruling's fallback, strengthen `MustReadMembersFromBackend`'s axiom to the
whole record at `membersDecode`'s members (`Name`, `ClientURLs` too, values `mem'`), with an `axiom`-skill entry;
(b′) option (b) with its init-time registration and the Lean plumbing above (a larger stage of its own); (c) a
model change that dispatches `**T` without a registered codec.

Next once decided (unchanged order): R-B1 (`memBucketsOk` defined, the opaque retired) + B6 + R-B2 + B5 statement
changes; `ClusterVersionFromBackend`/`DowngradeInfoFromBackend` (pattern: `schema.alarmBackend.GetAllAlarms`,
with `readTx.UnsafeRange.spec` of one key over `rtHeld_rbOwnIn_idle`'s view); the Recover proof; link.

## Third session (2026-12-03): stopped before the statement changes, blocker B7

Before editing, every step of the body was checked against the specs it would use, under the rulings.

**B7 (blocks retirement; needs a new trust-boundary fact).** Two facts about the versions `semver.MustParse`
returns. Neither follows from any spec or axiom in the tree:

1. **`MustDetectDowngrade`'s premise.** `Recover` calls `MustDetectDowngrade(c.lg, sv, c.version)`, where
   `sv := semver.MustParse(version.Version)` and `c.version` is `ClusterVersionFromBackend()`'s
   `MustParse(stored)`. Its proved spec (second session) needs `version.svAccepts xs xc` between the two
   **values**. But `semver.NewVersion.wp_proof`, the axiom that `MustParse`'s proof rests on, says only
   `∃ x, v ↦□ x ∗ apply.semverIs v s`, where `semverIs` has an opaque core (`apply.semverIsCore`) and no law.
   Nothing relates `x` to `s`. R-B1's "the stored version passes `MustDetectDowngrade`" can only be said over
   the string (the opaque `apply.semverAtMostServer s`, as `clusterVerLogOk` says it). Nothing turns that into
   `svAccepts` of the parsed values. (`svAccepts` occurs only in `MustDetectDowngrade.lean`.)
2. **The version slot.** `rcVerSlot` (AR-8) needs `semverValid (semver.render x)` for the loaded version `x`.
   `Version.wp_proof`'s `MustParse(c.version.String())` relies on it. Today only `SetVersion`'s trusted row
   provides it. For `Recover`'s `x` (a fresh `MustParse` value) nothing does: no lemma says that the rendering
   of a parsed version parses.

Routes, each a decision for the coordinator:
- **(a) Two named law axioms** over the existing opaques. This is the smallest route, and each law has a Go
  test to try to refute it:
  - `semverIs v s ∗ v ↦□ x ⊢ ⌜semverValid (semver.render x)⌝`: Masterminds' `String()` of a parsed version
    is accepted by `NewVersion`.
  - `semverAtMostServer s → semverIs v s ∗ v ↦□ x ∗ semverIs v' go!"3.8.0-alpha.0" ∗ v' ↦□ x' ⊢
    ⌜version.svAccepts x' x⌝`: exactly the opaque's docstring meaning.
- **(b) Strengthen `semver.NewVersion.wp_proof`'s post** so that it says which value `x` it returns (a pure
  parse model, at least on `semverSimple` strings). Then both facts become lemmas. But the stored string
  reaches `Recover` through the opaques `semverNorm`/`semverAtMostServer`, so this route also needs those
  related to the model. It is larger.
- **(c) Define `semverAtMostServer`** as the `svAccepts` law above (this retires an opaque, but changes what
  the trusted `clusterVerLogOk`/monitor premises claim; needs a review). This covers item 1 only. Item 2 still
  needs (a)'s first law, or (b).

**B8 (small; a pure premise, unruled).** The proved reads `ClusterVersionFromBackend` and
`DowngradeInfoFromBackend` go through `readTx.UnsafeRange.spec`, which needs `P.has mvcc.clusterBI`. The idle
law `rtHeld_rbOwnIn_idle` also needs the table entry. `Recover.spec` quantifies over any `d : mvcc.KBReal` and
does not take the premise, so `Recover.spec` would also take `d.P.has mvcc.clusterBI`.
`MustReadMembersFromBackend` is an axiom and does not need it. The callers have it: `applySnapshot`'s `hmbP`;
for `Finalize`, `BootKB.lean`'s `bootKB_P`. Same class as B5.

**B9 (for `Recover.specFolded`, PROPOSED, not trust).** B6 drops `c` from `memBucketsOk`. The owned case of
`specFolded` (bootstrap restart) claims `ms' !! lid ≠ none ∧ size ms' ≤ 2^62`. Until now its only basis was
`memBucketsOk c`'s local-member clause. With B6, the owned case needs a premise of its own too (`(mem' !! lid)
.isSome` and the size). `Finalize`'s restart arm would discharge it. This is for the bootstrap-restart session.
In the shared case, B6's ids premise plus the old lock's `rcLocalIn` and `memDom` give both.

**B10 (plumbing, costly).** The package fact `schemaInit` (`etcdserver/Base.lean`) does not keep
`ClusterClusterVersionKeyName`/`ClusterDowngradeKeyName` (`InitLinked.lean:229` drops the `"clusterVersion"`
bytes). The two backend-read proofs need those bytes, so `schemaInit` gains two rows: the `etc/gen-init.py`
schema entry and `Base.lean`. Appending them keeps the positional `icases` patterns, which end in `-`. But
`Base.lean` sits under nearly all of the etcd tree, so this rebuilds it. Do it once, with the statement changes.

**B7 proposal (2026-12-04, branch `b7-semver/2026-12-04`, `notes/axiom-review/semver-parse.md`).** Route (b), with definitions: `semver.parse`, a pure model of `NewVersion` (`Proof/github_com/Masterminds/semver/v3/Parse.lean`), pins the axiom's result. `semverValid`, `semverNorm` and `semverAtMostServer` become definitions over it (`semverAtMostServer` adds "its `String()` is at most 256 bytes", without which the stored version may not parse back: `nonissues/etcd-cluster-version-string-reload-too-long.md`). `semverIs` and `semverValid_simple` go. Facts 1 and 2 then follow from three untrusted lemmas (`parseFields_wf`, `parse_render`, `lessThan` ignoring `original`), given B6's cluster clause "`clusterVersionKey ↦ semverNorm v` with `semverValid v ∧ semverAtMostServer v`, or absent". The proposal waits for coordinator-E. **Applied 2026-12-04** (approved verbatim by coordinator-E, #50 7399957543; branch `b7-semver/2026-12-04`): the restatement is in the built tree; the three lemmas and B6's cluster clause are still to do.

**Order once B7 is decided** (unchanged otherwise): the B7 laws (with an `axiom`-skill review in the same entry
as the three ruled items), then the statement changes R-B3/R-B1/B6/R-B2/B5 (+B8) and their callers, B10, the two
backend reads, the Recover proof, link, baselines. Pieces ready for it:
- the read pattern: `schema.alarmBackend.GetAllAlarms.wp_proof`, with `rtRange_single` + `kvsOutRd_nil`/
  `kvsOutRd_single` as in `mvcc/BackendBridge.lean`'s `rt_metaWf`;
- R-B3's post: `memberAt l 1 mm` per record (it implies the old `memberReadAt`, so the callers
  `applyConfChange` and `buildConfStateFromV3store` change by one lemma);
- `memBucketsOk`'s members clause: the bucket's entries exactly `memberKey mm.id ↦ memberEnc mm` for `mm ∈
  mem'`, with `mem' !! id = some mm → mm.id = id`, and **every string valid UTF-8** (name, peer and client URLs:
  `json.Marshal` coerces invalid UTF-8, `notes/axiom-review/members-decode.md`). R-B3's strengthened post can
  hold only under that;
- the size bound `size ms' ≤ 2^62` follows from B6's ids premise and the old lock's `memDom`. No new clause.

## If decided

The proof file keeps its path; `RaftCluster__Recover.lean` becomes `theorem
membership.RaftCluster.Recover.wp_proof (callee specs …) : membership.RaftCluster.Recover.spec`,
importing only the callees' `Spec` files; the server Link entry comes from
`etc/link-lean-first-server.txt` (`etc/gen-link.py --server`); the `axiom … Recover.wp_proof` lines go
from `etc/tcb-baseline.txt` and the seven collections above, and whatever new axioms B1/B3/B4 bring
are added to them by `--check --update` with the decision recorded.

## B3 (2026-12-04): proving `MustReadMembersFromBackend` over a jsongen codec — plan, STOPPED (needs trusted text)

Direction: coordinator-E, #50 7399466943 ("prove it over the backend read plus a `jsongen` codec for
`membership.Member`, the codec approval in #85 7399234737 covers it; don't widen the trusted restatement").
Branch `recover-b3/2026-12-04` (notes only; to be rebased onto `recover-b1v2/2026-12-04` once it exists).
**Result: the plan finds that the proof needs trusted text the codec approval does not cover, so per the task
nothing was implemented.** The R-B3 blocker of the second session still stands.

### 1. The Go at the pin (etcd fork `d60ae0595`)

`schema/membership.go:84-117`: `MustReadMembersFromBackend` → `readMembersFromBackend` (`be.ReadTx()`, `RLock`,
deferred `RUnlock`, `UnsafeReadMembers(lg, tx)`, then `UnsafeForEach(MembersRemoved, …)` with
`mustParseMemberIDFromBytes`) → `snapshotmeta.ReadMembers` (`schema/snapshotmeta/read.go:54-70`):
`UnsafeForEach(Members, …)`, per entry `MustParseMemberID(k)` (`types.IDFromString`), `m :=
&membership.Member{ID: memberID}; json.Unmarshal(v, &m)`, `members[memberID] = m`.

| callee | translated | spec |
|---|---|---|
| `MustReadMembersFromBackend`, `readMembersFromBackend`, `UnsafeReadMembers`, `mustParseMemberIDFromBytes` | **names only** (`schema.toml`) | the axiom (B3) |
| `snapshotmeta.ReadMembers`, `MustParseMemberID` | **with bodies** (`snapshotmeta.toml`: `*`) | none |
| `backend.ReadTx`, `readTx.RLock/RUnlock` | yes | proved (the `GetAllAlarms` pattern) |
| `readTx.UnsafeForEach` | yes | `backend.readTx.UnsafeForEach.spec` (proved) |
| idle read of a tracked bucket | — | `backend.rtHeld_rbOwnIn_idle`, needs `rbClaimToks` and `P.has bi` (B5/B8's class) |
| `types.IDFromString` | yes | `Spec/.../client/pkg/v3/types/IDFromString.lean` |
| `json.Unmarshal(v, &m)`, target **`**Member`** | the model's (`models/encoding/json`) | `encoding.json.Unmarshal.spec` covers `*ConfigChangeContext` only |
| `Member.JSONModelUnmarshal` (same-package mode, on `*Member`) | yes (`membership.lean:2094`) | none standalone (`jdecMember` pieces exist, `jdecMember_ConfigChangeContext`) |

### 2. The codec, and the registration blocker (still standing)

- What jsongen gives `Member`: in the same-package mode (`etc/goose.py`'s `jsonmodel_roots`, #24 J3) the methods
  `JSONModelMarshal` on `Member`, `JSONModelMarshalPtr`/`JSONModelUnmarshal` on `*Member`, already translated; in
  the regular (codec) mode a `jsonUnmarshal` with `case *membership.Member` and `case **membership.Member`
  (`examples/models/jsonetcd/json_gen.go:65,97`; the `**T` case is the closure type `*T`'s). The fields: `id`
  (number), embedded `RaftAttributes` (`peerURLs`, `isLearner,omitempty`), embedded `Attributes` (`name,omitempty`,
  `clientURLs,omitempty`).
- The model's dispatch is unchanged since the second session (`git log` of `models/encoding/json/` and
  `jsongen_core.py`: only the READS precondition work since): `Unmarshal(data, v)` (`v2_decode.go:110`) calls `v`'s
  `JSONModelUnmarshal` if `v`'s dynamic type has it, else `getCodec()`, which is `stuck` when no codec is registered
  (`model.go:128-133`). `**Member` has no methods and none can be declared on it.
- A regular-mode codec is used only once a program runs its `RegisterJSON` (`json.SetCodec`). In the main tree no
  etcd program does (`RegisterJSON` occurs only in `vsrnet` and in the tests of `examples/models/jsonetcd`, `models/
  internal/jsonvsr`); no etcd proof holds `codecSetWith`/`codecUnset` (only `Proof/encoding/json`, `Net/`'s rpc
  driver, `Vr/`, `Hraft/`, `Epaxos/`).
- So **the codec the approval covers exists but cannot be reached** from `ReadMembers`: a proof of
  `MustReadMembersFromBackend` over the model's `json.Unmarshal` reaches `stuck`. Translating
  `readMembersFromBackend` with bodies today would make the axiom false of the model (as found 2026-12-03).

### 3. The target post, and the callers

- `Recover` needs, per record, `membership.memberAt l 1 mm` with `mm` the decoded member (`ID`, `PeerURLs` and
  elements, `IsLearner`, `Name`, `ClientURLs` and elements), i.e. the records equal to `memBucketsOk`'s `ms`, and
  the removed map empty; this holds only under `memBucketsOk`'s UTF-8 clause (`mm.utf8Ok`, `json.Marshal`'s
  coercion: `notes/axiom-review/members-decode.md`). The new spec's pre is the old one's with the claim tokens
  and the table entries below; the post `membersRead … (membersOfBk bk).1` stays (`ccValidOn`,
  `ValidateConfigurationChange.spec` are stated over `membersOfBk`) plus, under a UTF-8 premise on the decoded
  members, the whole records (`memberAt l 1 mm`, which implies `memberReadAt`).
- Callers of the current post: `EtcdServer.applyConfChange` (through `ValidateConfigurationChange`, which calls
  the read: `RaftCluster__ValidateConfigurationChange.lean`, 3 uses of `membersRead`), `buildConfStateFromV3store`
  (5 uses), and `Recover` (axiom). With the old conjunct kept, the first two need no change to their reasoning,
  only to the pre (below).
- A proof also needs, at every caller: **`rbClaimToks d.γB d.P membership.memberBkts`** and **`d.P.has` of both
  buckets' infos** (`rtHeld_rbOwnIn_idle`'s premises; the axiom never needed them): B5/B8 again, now for
  `applyConfChange`'s and `buildConfStateFromV3store`'s specs too. Whether the apply thread holds the
  `members`/`members_removed` tokens at `applyConfChange` is unchecked.

### 4. Feasibility, and what needs trusted text

Not covered by the codec approval (each needs coordinator-E first):

1. **Reaching a decoder for the `**Member` target** — one of:
   - (a) **a fork rewrite of `snapshotmeta.ReadMembers`** (the code under test; the CLAUDE.md rule "maybe if a
     self-contained part uses Go semantics Perennial does not support (marshalling)"), decoding into `m` (`*Member`,
     dispatched to the translated `JSONModelUnmarshal`) instead of `&m`, with the JSON `null` case kept (`&m` sets
     `m = nil` on `null`; into `m` it is a no-op): e.g. `err := json.Unmarshal(v, m)` then `m = nil` when `v` is
     `null` up to JSON whitespace. A Go test against the original on objects, `null`, whitespace, and invalid input.
     Smallest Lean side (no codec registration, no init resource); a fork commit and a pin bump of project etcd;
   - (b′) the same-package mode also registering a codec at init (a change to the trusted `jsongen_core.py`, a new
     init resource `codecUnset` through every etcd importer's `InitLinked`, and a stuck second `SetCodec` in any
     program that registers its own);
   - (c) a model change (`model.go`, trusted text) dispatching `**T` without a registered codec;
   - (d) every etcd driver calling `RegisterJSON` (a driver and top-level statement change: "the driver stays
     fixed").
2. **`apply.memberEnc` is an opaque** (`apply/RestModel.lean:67`; with the axiom `apply.memberEnc_id_learner`), and
   the writer `MustSaveMemberToBackend.wp_proof` (an axiom) writes `memberEnc mm`. Decoding the stored bytes needs
   them to be the codec's encoding: `memberEnc mm := membership.memberJson …` (the definition
   `MarshalMemberPtr.spec` already uses). That changes what the writer axiom claims (true of Go by jsongen's
   claim, but an axiom's meaning: an `axiom`-skill entry), and makes `memberEnc_id_learner` a lemma to prove or
   keep. (−1 opaque, possibly −1 axiom.)
3. `membership.membersOf` (opaque, axioms `membersOfBk_empty`, `membersOf_decode`) stays as is if the post keeps
   its `membersOfBk` conjunct, but then the proved read must still show `membersRead mp (membersOfBk bk).1`, which
   no proof can do of an opaque beyond its two laws: `membersOfBk` would have to become the definition (the
   decoder's fold over the bucket), retiring the opaque and both axioms but changing `ccValidOn`'s meaning and the
   statements that use it. Without that, the old conjunct can only be given under `membersOf_decode`'s premises
   (`membersDecode`'s witnesses distinct, UTF-8), which `applyConfChange`'s callers do not all have.

Untrusted work once 1-3 are decided (estimate 1500-2500 lines): `Member.JSONModelUnmarshal`'s standalone spec
from the `jdecMember` pieces, with a round-trip lemma `decode (memberJson mm) = mm` under `utf8Ok`; specs and
proofs of `ReadMembers` (the `UnsafeForEach` invariant: the map so far, one fresh record per visited entry),
`MustParseMemberID`/`mustParseMemberIDFromBytes` (over `IDFromString` and `memberKey`'s hex), `UnsafeReadMembers`,
`readMembersFromBackend` (the `GetAllAlarms` pattern, two idle reads), `MustReadMembersFromBackend` (the `lg.Panic`
branch unreachable); `schema.toml` translating the four; the callers' pre (claim tokens, `P.has`); Link entries.

## B3 implementation (2026-12-04, after coordinator-E's approval #50 7404037429): STOPPED before any trusted or Lean change

Approved: (c) the `encoding/json` model's `Unmarshal` handling a `**T` target as Go does; `apply.memberEnc :=
membership.memberJson`; `membersOf` the decoder's fold. Branch `recover-b3/2026-12-04` (on `9a87aa3258` with `lean`
merged; no `recover-b1v2/2026-12-04` exists yet). The implementation stopped at three findings, two of which make an
approved step unsound or unprovable as stated. Nothing in `models/`, `Spec/`, `Proof/` or `Code/` changed; the Go
evidence is `examples/axiomcx/memberencnil` (`go test` passes at go1.27.3, the examples' etcd pin).

1. **`apply.memberEnc := memberJson` makes `MustSaveMemberToBackend.wp_proof` false** (the ledger's open entry of
   2026-11-24, "`MustSaveMemberToBackend.spec`'s post does not see the peer-URL slice's nil-ness", and
   `notes/axiom-review/member-save-nil-peerurls.md`, both still open; the B3 plan above missed them). `memberJson`
   reads the `PeerURLs` slice's nil-ness off the Go value; `apply.MemberM` and `membership.memberAt` do not keep it.
   `json.Marshal` writes `"peerURLs":null` for a nil slice and `"peerURLs":[]` for an empty non-nil one
   (`TestPeerURLsNilVsEmpty`), and `applyConfChange` saves both kinds (a context `{"id":5}` or `"peerURLs":null`
   leaves the decoded slice nil, `"peerURLs":[]` makes it empty). Any definition of `memberEnc : MemberM → GoString`
   picks one rendering, so the defined axiom proves a no-panic triple for a program that saves both kinds under one id
   and panics when the two bucket reads differ (the bucket's bytes are readable through the proved
   `readTx.UnsafeForEach`). Needs a decision between the ledger entry's (a) (the premise `mm.peerURLs ≠ []` on the
   writer, `memberEnc mm := memberJsonM mm`, the non-nil rendering; `ccApplyOk` gains `(ccMemberOf ctx).peerURLs ≠ []`
   and the cluster's members keep non-empty peer URLs for `UpdateAttributes`' save) and (b) (`memberAt` records the
   nil-ness and `memberEnc` takes it).
2. **The model's decoder cannot read back every member the apply thread saves.** The read would run the members'
   `JSONModelUnmarshal` over `models.lab/jsoncodec`'s decoders, which are stuck (not modelled) on a string with an
   escape or a non-ASCII byte (`jsoncodec.go:636-637`, the plain subset; #85's `notes/json-codecs-85.md`, "Decoding:
   the plain subset"). `json.Marshal` escapes `&`, `<`, `>`, `"`, `\` and control bytes and writes non-ASCII UTF-8 raw,
   and `ClusterMemberAttrSet`'s name and client URLs are any strings (`TestNotPlainNames`: a name `a&b<c"é` and a
   client URL with `&`, read back by the real `snapshotmeta.ReadMembers`). So `MustReadMembersFromBackend` over the
   model is stuck on such a bucket: a proof needs every stored member plain (`membership.memberPlain`), which
   `membersDecode` would have to carry and `restUpdateAttrs`' save cannot establish. The proof waits on #85's escape
   decoding in `jsoncodec.Str` (the "decoder escapes" coordinator-E names; on no pushed branch yet: no `origin/i85-*`
   branch touches `models/jsoncodec`, `models/json` or `models/encoding`), or on a plain premise no caller can supply.
3. **(c)'s mechanism needs more than `model.go`.** Go cannot dereference a `**T` held in an `any` without reflection.
   Perennial's `reflect` model proves `ValueOf`, `Kind`, `IsNil`, `Elem` and `Interface`, but `Value.Set`, `New` and
   `Zero` are not modelled (`Perennial/Code/reflect.toml` at the pin `c01dcf33b`), and `internal/reflectcore`'s
   `Alloc`/`Store` panic in a Go build (so the model would not run in its difftests). So the model cannot allocate
   through the outer pointer or set it to nil itself. A design that works: jsongen's same-package mode emits, for a
   root `*T`, a method `(*T).JSONModelUnmarshalPtr(data []byte, v any) error` that is the codec mode's `case **T`
   (`jdec_P_T`: `null` sets `*p = nil`, a nil `*p` gets `new(T)`, then `jdec_T`; validity checked first); the model's
   `Unmarshal` asks, after `v`'s own method and before the codec, whether `v` is a non-nil pointer to a pointer whose
   pointee (`reflect.ValueOf(v).Elem().Interface()`, a `*T`, nil or not) has that method. Costs: a change to the trusted
   generator (`jsongen_core.py`, a new same-package method and a pointer-root form of `jsonmodel_roots`), `reflect` in
   the model's imports (json's init then needs reflect's), and the codec route's proof (`Proof/encoding/json/Codec/
   Unmarshal.lean`) passing the reflection check, which needs `[HasExt reflectExt]` and a type-shape premise in
   `unmarshalVia`'s codec case: both reach `Vr/`'s json lemmas (`Spec/jsonlib.lean`'s `unmarshalVia_codec`,
   `LogsJson.lean`). Not started: the design changes trusted generator text beyond what (c) described, and findings 1
   and 2 block the proof that would use it.
   **The combined change** (coordinator-E #85 7404301648, the worker's proposal 7404308584: one `models/json` change,
   its dispatch half on a branch `json-model/2026-12-04` off `lean`, #85's T3a escapes added by the #85 lead, one
   `axiom` review of the whole, pending until T3a is in): T2 (a `*[]*T` or `*[]T` target decoded element-wise, as
   `isMemberBootstrapped`'s `json.Unmarshal` into `[]*Member` needs) is harder than `**T`: an empty or nil slice holds
   no element value whose method set could be asked, and growing the slice needs `reflect.MakeSlice`/`Append`/
   `Value.Set`, none of which Perennial's `reflect` models. So the dispatch half needs either a Perennial change
   (`reflect.New`, `Zero`, `Value.Set` and a slice grow modelled over `reflectcore`'s `Alloc`/`Store`: a general
   change, designed and landed on its own, CLAUDE.md "Changes to Perennial") with the model written over `reflect`,
   or jsongen methods for each unnamed target type on a named root's pointer (`JSONModelUnmarshalPtr` for `**T`; for
   `*[]*T` a method found only when the model can reach a `*T` value, which a nil slice does not give: a registry,
   i.e. (b′)'s init resource). `json-model/2026-12-04` was not created: the mechanism is the decision.

What is left for B3 once 1-3 are decided: everything in the plan above (the model change and its evidence, the ledger
entry's three changes, the translation of `readMembersFromBackend`'s four functions, their proofs, the callers' claim
tokens and `P.has`, Link entries).
