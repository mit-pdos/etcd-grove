# Proving `membership.RaftCluster.Recover` from its translated body (2026-12-03)

Goal: replace the axiom `membership.RaftCluster.Recover.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`) by a theorem
proving `membership.RaftCluster.Recover.spec` (statement unchanged: S5 uses it) from the body that
bootstrap restart S4-A translated (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.lean`,
`RaftCluster.Recover.impl`, `RaftCluster.UnsafeLoad.impl`), over its callees' specs. The axiom is in
`etc/tcb-baseline.txt` and the collections `server`, `snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`,
`etcd-all-single-process`, `k8s-all-single-process`.

**State (2026-12-03, third stop, handoff):** R-B4 translated, `MustDetectDowngrade` proved; stopped on
R-B2's approved form (it still strengthens the bootstrap posts), R-B3 (`**Member` outside the json model),
and two new blockers B5, B6 ("New blockers" below). Next without a decision: `UpdateCapability`'s proof
(no trust). The axiom stands; no baseline changed.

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

## If decided

The proof file keeps its path; `RaftCluster__Recover.lean` becomes `theorem
membership.RaftCluster.Recover.wp_proof (callee specs …) : membership.RaftCluster.Recover.spec`,
importing only the callees' `Spec` files; the server Link entry comes from
`etc/link-lean-first-server.txt` (`etc/gen-link.py --server`); the `axiom … Recover.wp_proof` lines go
from `etc/tcb-baseline.txt` and the seven collections above, and whatever new axioms B1/B3/B4 bring
are added to them by `--check --update` with the decision recorded.
