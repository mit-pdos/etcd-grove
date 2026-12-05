# Proving `membership.RaftCluster.Recover` from its translated body (2026-12-03)

Goal: replace the axiom `membership.RaftCluster.Recover.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`) by a theorem
proving `membership.RaftCluster.Recover.spec` (statement unchanged: S5 uses it) from the body that
bootstrap restart S4-A translated (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.lean`,
`RaftCluster.Recover.impl`, `RaftCluster.UnsafeLoad.impl`), over its callees' specs. The axiom is in
`etc/tcb-baseline.txt` and the collections `server`, `snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`,
`etcd-all-single-process`, `k8s-all-single-process`.

**State (2026-12-04, recover-proof, second stop):** items 1(a) (`memBucketsOk`'s peer-URL flag canonical) and 2
(the read's converse nil-ness) done and OK'd (coordinator-E #50 7424510827; item 2's fresh review pending);
`RecoverLoad.lean` proves what `Recover` loads; the proof itself stopped at a second defect: `Recover.spec`'s pre
lacks `c.cid`, which the member loop's log reads. Ledger draft and the detailed plan: "recover-proof, second stop"
at the end.

**State (2026-12-04, recover-proof: STOPPED before the proof, the statement false):** checking the recover-b7l plan
against B3/member-rt found `Recover.spec` false for a member of `mem'` with `peerNil = true` and non-empty peer URLs
(`memberEnc` ignores the flag then, `Recover` loads a non-nil slice, the post's `memberAt` needs nil), and the
`peerNil = false`, `[]` case needs the members read's axiom to claim the converse nil-ness (trusted). Ledger draft and
the next session's plan: "recover-proof (2026-12-04)" at the end. Nothing in Lean, the baseline or the collections
changed; the axiom stands.

**State (2026-12-04, recover-b7l: B7's lemmas proved, `Recover`'s other callees linked; only B3 and the proof left):**
B7's three lemmas are proved, untrusted (`Proof/github_com/Masterminds/semver/v3/ParseLemmas.lean`: L1
`semver.parseFields_wf`/`parse_wf`, L2 `semver.parseFields_render`/`parse_render`/`parse_render_of_parse`, L3
`semver.lessThan_original`), and assembled into what `Recover` uses, `apply.clusterVersion_load`
(`Proof/.../etcdserver/apply/ClusterVersionLoad.lean`): from `memBucketsOk`'s cluster clause (`s = semverNorm v`,
`semverValid v ∧ semverAtMostServer v`) the stored string parses (`ClusterVersionFromBackend`'s premise), and every `x`
it parses to is accepted by the server version (`svAccepts xs x`, `MustDetectDowngrade.spec`'s premise) and renders to
a string that parses (`rcVerSlot`'s `semverValid (render x)`). None was false: the definitions and the clause stand.
`version.MustDetectDowngrade`, `api.UpdateCapability` and the latter's callees (`IsValidClusterVersionChange`,
`isValidDowngrade`, `allowedDowngradeVersion`) are linked in the server's `Link` (all proved since the first and second
sessions). Every callee of `Recover` now has a proved spec except `MustReadMembersFromBackend`, whose axiom's post is
too weak (B3). The proof plan is "The proof of `Recover.wp_proof` (recover-b7l)" below; the proof is not started (B3:
the step it needs is the lock invariant's whole re-closing, not one call). No trust change.

**Earlier state (2026-12-04, recover-b5: B5, B8, B10 and the two `cluster` reads done, coordinator-E #50 7399466943):**
`Recover.spec` and `Recover.specFolded` (both cases) take `d.P.has mvcc.clusterBI` (B8) and the cluster buckets' claim
tokens `rbClaimToks d.γB d.P membership.clusterBkts`, given back (B5); `applySnapshot` (`SnapApplyWalk.lean`) keeps the
new backend's cluster buckets' tokens apart from the alarm's and auth's and passes `hmbP.2.2`; `Finalize`'s restart arm
splits them off `newPostKM`'s tokens and rejoins them, with its premise `Hcl`. B10: `schemaInit` ends with the `Cluster`
bucket's two key names (`etc/gen-init.py`, `Base.lean`; `schemaChangesForVersion`'s pattern gained its trailing `-`).
`schema.membershipBackend.ClusterVersionFromBackend` (nil without the key, else `v ↦□ x` with `semver.parse s = some x`,
under "the stored string parses") and `DowngradeInfoFromBackend` (nil, under "no `downgrade` key": the `json.Unmarshal`
branch unreachable, so no JSON-model question) are specified over a reader slot `rdTok` (as the owned case holds it; a
pooled caller borrows one, `rdTok_borrow`) and proved from their bodies (translated since R-B4), linked in the server's
`Link`. No trust change beyond `Recover.wp_proof`'s statement (a stronger precondition). Left for `Recover`: B3 (the
members read's post, blocked on a model and a Perennial change), B7's lemmas (`parse_render`, `parseFields_wf`: from
`memBucketsOk`'s cluster clause `s = semverNorm v` to the read's premise "`s` parses", and the version slot), linking
`MustDetectDowngrade`/`UpdateCapability`, and the proof itself.

**Earlier state (2026-12-04, B1 applied, coordinator-E #50 7402647883):** `memBucketsOk` is the packet's definition (`c`
dropped: `clusterImageOk r ms`); `Recover.spec` takes B6′ (named limit: static membership, in its docstring and
`notes/membership-plan.md`), `Recover.specFolded` B6′ (shared) / B9 (owned); discharged without new trust:
`committed_peerURLs_eq`, `restModel_local_size` (`RestPeers.lean`), `restReplay_memPeers`; `applySnapshot.specSnapM`
gains `hpeer`, `applyAll.specSnapM`'s members premise is the peer-URL form, `Finalize.spec`'s restart premise gains B9.
Trust: −1 opaque. Left for the proof: B3 (the members read's post), B5, B8, B10, the proof itself.

**Earlier state (2026-12-04, B1, stopped at the statement changes, for coordinator-E):** `memBucketsOk`'s definition is
written and type-checked (VM), with Go evidence, but **not applied**: a definition pure in the buckets is sound for
`Recover.wp_proof` only together with B6's premise, and that premise has to be about the members' peer URLs, not only
their ids (`bootOk`'s persistent `Members()` contract); its discharge at `applySnapshot` is proof work with spec
changes, beyond this task's rules. Section "B1 (2026-12-04)" below is the packet.

**Earlier state (2026-12-03, third session, fifth stop, handoff):** coordinator-E's final package (#50 7368519976,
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

  (json-routes, 2026-12-04.) The decoder side now exists: `json.Unmarshal(v, &m)` into a `**Member` is proved
  (`EtcdGrove.encoding.json.UnmarshalMemberPtrPtr.spec`, the model's pointer route over `Member`'s generated
  `JSONModelScan`/`JSONModelUnmarshal`). But `Member.JSONModelUnmarshal.spec` covers only `memDecode`'s subset (plain
  printable-ASCII strings without `"`, `\`), and the backend's bytes are Go's encoder output (`memberJson`:
  `jsonQuote` escapes `<`, `>`, `&`, ... as `\u00XX`, non-ASCII raw), which `memBucketsOk`'s `utf8Ok` does not keep
  inside it. So B3 waits on the total spec (an error or some member, any input), which coordinator-E assigned to
  json-routes (#85 7412079532), over the `jsoncodec` helper specs #85's helper writes.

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

## The proof of `Recover.wp_proof` (recover-b7l, 2026-12-04)

Every callee but B3's has a proved spec:

| step (Go, `cluster.go:255-302`) | spec used | resources / facts |
|---|---|---|
| `c.Lock()`, `defer c.Unlock()` | Perennial `sync.Mutex.Lock`/`Unlock` on `isRaftClusterV c γcv` (from `rcVerAppAt`'s copy in `clusterBeOn`, the same γcv as the `isRaftCluster` of the pre: `Version.wp_proof`'s argument that the mutex location fixes it) | opens `rcLockInv c γcv`: `memAt c ½ ms mem0`, size, `rcLocalIn c ms`, `removed ↦ rp ∗ rp ↦$ ∅`, `rcVerSlot c γcv`, `rcDgSlot c` |
| `UnsafeLoad`: `c.be.ClusterVersionFromBackend()` | interface call on `clusterBkIface mbl` → `schema.membershipBackend.ClusterVersionFromBackend.spec` | `rdTok` borrowed from `bkRPool` with the thread token (`backend.rdTok_borrow`, given back by `rdLoan`); `rbOwnIn d.γB clusterBkts r` and `rbClaimToks … clusterBkts` narrowed to `(· = "cluster")` (`rbOwnIn`/`rbClaimToks` split, as `applySnapshot`'s alarm/auth reads); premise "the stored string parses" from `clusterImageOk`'s clause 4 by `apply.clusterVersion_load` (.1); result `v = nil` or `v ↦□ x` with `parse s = some x` |
| `c.members, c.removed = c.be.MustReadMembersFromBackend()` | axiom `schema.membershipBackend.MustReadMembersFromBackend.spec` (premise `membersDecode`, from `memBucketsOk` clauses 1-3, the B1 sanity lemma) | **B3**: post `membersRead mp (membersOfBk bk).1 ∗ rp' ↦$ (membersOfBk bk).2`; the proof needs `memAt c ½ ms' mem'` twice (each record whole: `Name`, `ClientURLs`, values `mem'`) and `(membersOfBk bk).2 = ∅` (`membersOf` is opaque) |
| `c.downgradeInfo = c.be.DowngradeInfoFromBackend()` | `schema.membershipBackend.DowngradeInfoFromBackend.spec` | same reader slot and narrowed bucket; premise "no `downgrade` key" from clause 5; returns nil, so `rcDgSlot` re-closes at nil |
| field stores | `memAt`'s two halves (lock's and `clusterMem c mem`) combine to the whole `c.members`; `c.version` from `rcVerSlot` | the slot's ghost variable updated to `b' := (v ≠ nil)` with both halves (`ghostVar` update; the apply half is `rcVerAppAt`'s) |
| `buildMembershipMetric` | `membership.RaftCluster.buildMembershipMetric.spec` | `localID ↦□`, `members ↦`, `mp ↦$`, `removed ↦`, `rp ↦$` at any fractions |
| `sv := semver.MustParse(version.Version)` | `semver.MustParse.spec`; `api/v3/version`'s package fact `Version ↦□ "3.8.0-alpha.0"` (`serverVersionStr`) | `sv ↦□ xs` with `parse serverVersionStr = some xs` |
| downgrade log (`downgradeInfo != nil && Enabled`) | not reached: `downgradeInfo` is nil | — |
| `MustDetectDowngrade(c.lg, sv, c.version)` | `version.MustDetectDowngrade.spec` (linked) | `svAccepts xs x` from `apply.clusterVersion_load` (.2, first conjunct) |
| `onSet(c.lg, c.version)` | function value `UpdateCapability` → `api.UpdateCapability.spec` (linked) | `zapLoggerOk lgc` (pre), `v ↦□ x` or nil |
| member loop | `map.forRange` over `ms'` with `memAt`'s map; `types.ID.String`, `zap.String`/`Strings`/`Bool'`, `zap.Logger.Info`, `setIsLearnerMetric.spec` at `memberAt m ½` | reads only; needs each `memberAt m ½ (mem' !! k)` (B3) |
| version log and metric (`c.version != nil`) | `semver.Version.String.spec`, `version.Cluster.spec`, `prometheus.GaugeVec.With`, `Gauge.Set` | as `SetVersion`'s proof |
| re-close the lock | `rcLockInv c γcv` at `ms'`, `mem'` | size and `rcLocalIn` from B6′ (`mem'` has `mem`'s ids, so `ms'` has `ms`'s), `memDom`; `rcVerSlot` at `b'` with `semverValid (render x)` from `apply.clusterVersion_load` (.2, second conjunct); `rcDgSlot` at nil; `removed` empty (B3) |

Post: `clusterBeOn c d.be` (the field unchanged, `rcVerAppAt` at `b'`), `bkRPool`, `threadTok`, `rbOwnIn`/`rbClaimToks`
rejoined, `clusterMem c mem'` (the apply half of the new `memAt`).

**What blocks it (B3).** Only `MustReadMembersFromBackend`'s post: with it strengthened to R-B3 (a)'s form (each record
`memberAt l 1 mm` at `mem'`'s members, so the two halves, and the removed map `∅` under `memBucketsOk`'s clause 3), every
step above has its spec. B3 is not one call that a `sorry` could stand for: its weak post feeds the field stores, the
member loop and the lock's re-closing, so a proof with "a `sorry` for the B3 call" would be a `sorry` for the
strengthened post, i.e. the axiom change itself, which waits for its decision (R-B3: (a) strengthen the axiom, or a
model change for `**Member`). So the proof was not started: once B3 is decided, it is this table, in one file, with
`RaftCluster__Recover.lean` turning from axiom to theorem and the server Link entry `membership_RaftCluster__Recover:`
listing `schema_membershipBackend__ClusterVersionFromBackend schema_membershipBackend__MustReadMembersFromBackend
schema_membershipBackend__DowngradeInfoFromBackend membership_RaftCluster__buildMembershipMetric v3_MustParse
version_MustDetectDowngrade api_UpdateCapability membership_setIsLearnerMetric types_ID__String zap_String zap_Strings
zap_Bool' zap_Logger__Info Version__String version_Cluster prometheus_GaugeVec__With prometheus_Gauge__Set` (names to
check against the Link when written).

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

## B1 (2026-12-04): `memBucketsOk` defined (packet; applied the same day, with B6′ and B9: see the head)

Branch `recover-b1/2026-12-04` (off `b7-semver/2026-12-04`, with `i85-dgver/2026-12-04` and `lean` merged).
Direction: coordinator-E, #50 7399466943 ("define it; if not reachable soon, laws; no new opaque").
**Nothing in the Lean tree changed.** The definition below was compiled on the VM (a scratch module importing
`InvRest`, with two sanity lemmas, proved: an image meeting it satisfies `membersDecode`; the boot buckets with no
members meet it. `vmlake build` exit 0), then removed. Go evidence: `examples/axiomcx/membucketsdef` (kept, a test
package only; `go test` passes at the fork pin `d60ae05955c4`, go1.27.3). Review report:
`notes/axiom-review/membuckets-def.md`.

### Where `memBucketsOk` is reached

- Declared: `InvRest.lean:666` (`opaque`, no law). Only use: `membership.clusterImageOk c r ms` (`InvRest.lean:671`).
- **Producers** of `clusterImageOk`: the axiom `membership.clusterImageOk_restModel.wp_proof` (post) and the pending
  law `bootClusterImageR.spec` (post; a `Link` hypothesis, not trust). Nothing else can make one: an opaque with no
  law. The proofs only move it between equal bucket lookups (`SnapRecvFacts.lean:199/289`, `SnapRecvOn.lean:258/345`,
  `SnapApplyWalk.lean:1010`: `unfold clusterImageOk; rw [lookup_insert_ne]`), which a definition does not break.
- **Consumers**: the axiom `membership.RaftCluster.Recover.wp_proof` (premise), the PROPOSED pending hypothesis
  `Recover.specFolded` (premise; its owned case claims `ms' !! lid ≠ none` from it), and through them
  `EtcdServer.applySnapshot.spec` (`himg`, passed to `Recover`) and `bootstrappedCluster.Finalize.spec` (premise of
  its restart arm, passed to `specFolded`).
- `MustReadMembersFromBackend.wp_proof` does **not** reach it (its premise is `membersDecode`, already defined);
  the definition implies `membersDecode` (sanity lemma above), which is all `Recover`'s proof needs from it there.
- Trust lists: `opaque membership.memBucketsOk` in `etc/tcb-baseline.txt` and the collections `server`,
  `snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`, `etcd-all-single-process`, `k8s-all-single-process`.

### After (proposed Lean text; replaces the opaque in `InvRest.lean`)

```lean
/-- `schema.ClusterDowngradeKeyName` (`schema/bucket.go:91`). -/
def apply.clusterDowngradeKey [GooseExts] : GoString := go!"downgrade"

/-- The member's strings are valid UTF-8: `json.Marshal` coerces invalid UTF-8 to U+FFFD, so only then does
`json.Unmarshal` of `memberEnc mm` give back `mm` (`notes/axiom-review/members-decode.md`). -/
def apply.MemberM.utf8Ok (mm : apply.MemberM) : Prop :=
  utf8Valid mm.name ∧ (∀ u ∈ mm.peerURLs, utf8Valid u) ∧ ∀ u ∈ mm.clientURLs, utf8Valid u

def membership.memBucketsOk [GooseExts] (ms : GMap w64 apply.MemberM)
    (mem rem cl : Option backend.BktData) : Prop :=
  -- `members`: each member of `ms` under its own id's key, its JSON, its strings valid UTF-8 ...
  (∀ id mm, ms !! id = some mm →
    mm.id = id ∧ (mem.getD ∅).lookup (apply.memberKey id) = some (apply.memberEnc mm) ∧ mm.utf8Ok) ∧
  -- ... and nothing else
  (∀ k v, (mem.getD ∅).lookup k = some v → ∃ id, k = apply.memberKey id ∧ (ms !! id).isSome) ∧
  -- `members_removed`: empty
  (∀ k, (rem.getD ∅).lookup k = none) ∧
  -- `cluster`: no version, or the one `SetVersion` saves for an accepted request version ...
  (∀ s, (cl.getD ∅).lookup apply.clusterVersionKey = some s →
    ∃ v, s = apply.semverNorm v ∧ apply.semverValid v ∧ apply.semverAtMostServer v) ∧
  -- ... and no downgrade record
  (cl.getD ∅).lookup apply.clusterDowngradeKey = none

def membership.clusterImageOk (r : GMap GoString backend.BktData) (ms : GMap w64 apply.MemberM) : Prop :=
  membership.memBucketsOk ms (r.lookup go!"members") (r.lookup go!"members_removed") (r.lookup go!"cluster")
```

`c` goes (B6): every use `clusterImageOk c r ms` becomes `clusterImageOk r ms` (or `c` is kept as an ignored
argument, to keep the diff mechanical: the coordinator's choice; it changes nothing of the meaning). Absent buckets
read as empty (`getD ∅`): Go's `UnsafeForEach` and `UnsafeRange` visit nothing in a missing bucket
(`backend/batch_tx.go:254`, `read_tx.go:107`). The cluster clause is the one the B7 review asked for
(`semver-parse.md` §5).

### The opaque's docstring, claim by claim

| docstring claim (`InvRest.lean:645-665`) | definition |
|---|---|
| every `members` entry a member's key and encoding under its own id (`memberKey mm.id ↦ memberEnc mm`, as `membersDecode`) | clauses 1-2 (`mm.id = id`, key `memberKey id`, value `memberEnc mm`; no other entry) |
| so `mem'` keeps each member under its id, `json.Unmarshal` setting `ID` from the JSON; a non-nil member per key | clauses 1-2: `mm.id = id` is exactly what makes the JSON's id agree with the key's (`TestKeyIdMismatch`: otherwise the JSON's id wins) |
| the members it decodes to are `ms`, each the record its JSON unmarshals to | clauses 1-2 plus `utf8Ok` (`TestInvalidUTF8`: without it the record read back differs) |
| every `members_removed` key a member's key; none removed | clause 3, empty (the stronger of the two; `rcLockInv` needs an empty `removed`) |
| `cluster` the version `semverNorm` writes | clause 4: `semverNorm v` |
| the cluster version one `MustDetectDowngrade` accepts for this server | clause 4: `semverAtMostServer v`; with B7's L2/L3 the stored `render x` parses back to `x` up to `original'`, which `svAccepts` does not read |
| no downgrade record | clause 5 |
| **the members include `c`'s local member** | **dropped** (heap state of `c`, not of the buckets: B6) |
| **the members are the static cluster's (`bootOk`'s `Members()` contract, the directory's peer URLs)** | **dropped** (not expressible in the buckets alone: see "Why it is not applied") |

Vaguer than any definition, and chosen: the docstring of `Recover.spec` (since `i85-dgver`) says the image holds
"if present, a valid downgrade record"; `memBucketsOk`'s says none. The definition says none: the weaker premise for
the consumer `Recover` (it claims less), and what `restModel` writes (no `DowngradeInfoSet` is admitted,
`clusterVerLogOk`). The cluster bucket's other keys are left free (Go reads only the two).

### Each axiom reaching it, over the definition

1. **`clusterImageOk_restModel.wp_proof`** (post, so it claims the definition of the rest model's buckets at `L'`).
   True: clauses 1-2 are the docstring's first bullet (every `members` write is `ccRest`'s `AddNode` or
   `restUpdateAttrs`, `memberKey id ↦ memberEnc mm` with the model's `mem` updated at `id` to `mm`, `mm.id = id`
   by `memIdOk`; strings valid UTF-8 by the bullet's UTF-8 sentence, `TestBks2MemberEncUTF8`/`TestBks2AttrsValidUTF8`);
   clause 3 from `ccWideOk` (no `RemoveNode`); clauses 4-5 from `clusterVerLogOk` (`restSetVersion` stores
   `semverNorm v` for `v` with `semverValid ∧ semverAtMostServer`, nothing writes `downgrade`; `restBootBk`'s
   `cluster` is empty). It now claims **less** than the opaque's docstring did (no local-member or static-cluster
   clause), and every remaining clause is a fact about the Lean `restModel`, provable in principle (the axiom could
   then become a lemma; not attempted here). Its `isRaftCluster c`/`clusterMem` resources become unneeded.
2. **`RaftCluster.Recover.wp_proof`** (premise). Clauses 1-5 are what Go needs not to panic and to load `mem'`:
   `MustReadMembersFromBackend` (key parses: `memberKey` is `idStr`, `IDFromString` inverts it; value unmarshals to
   `mm`), `ClusterVersionFromBackend` (absent, or `MustParse (render x)` succeeds, B7 L2), `DowngradeInfoFromBackend`
   (nil), `MustDetectDowngrade` (B7 L3). `TestDefImagesRecover`: ten images meeting every clause (ids up to
   `2^64-1`, empty name, nil and empty URL lists, a learner, a non-ASCII name with `<&>`; versions none, `3.0.0`,
   `v3.7`, `3.8.0-alpha.0`, `3.6.0+meta`; `members_removed` empty and absent) load without a panic to exactly the
   saved records, no downgrade record. **But the definition alone makes the axiom false**: with only this premise
   it claims more than before, for images the opaque excluded:
   - an image without the local member (`TestImageFactsNotInDefinition` (a)): Go loads it; the axiom's post re-closes
     `rcLockInv` with `rcLocalIn`, false of the loaded map;
   - an image with the cluster's ids but other peer URLs ((b)): Go's `Members()` then returns the image's URLs, while
     `bootOk`'s persistent `Hmembers` (`InvBoot.lean:420`, the posts of the bootstrap axioms) says `Members()`
     returns the directory's URLs for good, and `applySnapshot`'s `AddPeer` loop relies on it after `Recover`.
   Both are excluded once `Recover.spec` takes B6's premise in the form below.
3. **`Recover.specFolded`** (PROPOSED, a `Link` hypothesis, not trust): its owned case's `ms' !! lid ≠ none ∧ size ms'
   ≤ 2^62` loses its basis (B9): it needs a premise of its own, `(mem' !! lid).isSome` (and the size, from a bound on
   `mem'`), which `Finalize`'s restart arm discharges from `bootClusterImageR`'s premises (`id ∈ ps`, the boot ids).
4. **`bootClusterImageR.spec`** (pending law, not trust): claims less (no local-member clause; its `id ∈ ps` premise
   becomes unused) and becomes a pure fact of the image, provable from `imageRestAt`'s `bkRestAtL` and item 1's
   argument.
5. **The bootstrap axioms' posts** (`bootOk`/`bootOkR`) do not mention it; unchanged.

### Why it is not applied: B6 has to be wider than ruled, and it is proof work

- B6 as ruled (#50 7368519976): `Recover.spec` takes `⌜∀ k, (mem' !! k).isSome = (mem !! k).isSome⌝`. That restores
  `rcLocalIn` (the old lock's `rcLocalIn` and `memDom`) but not `Hmembers`: item 2's second case keeps the ids.
  **Proposed B6′**: `⌜∀ k, (mem' !! k).map apply.MemberM.peerURLs = (mem !! k).map apply.MemberM.peerURLs⌝` (implies
  the ids form; `bootClusterImageR` already takes the same shape of premise against `memBoot`). With it, `Members()`
  after `Recover` returns the same ids and peer URLs as before, so `Hmembers` stays true of Go. (The learner flags and
  names may change; no persistent claim reads them.)
- Discharging it at `applySnapshot` (`SnapApplyWalk.lean:1021`, `mem` the apply thread's `restModel (pre ++ A)`'s,
  `memI = restModel (pre ++ A')`'s) needs a fact about the model: the rest model's members' ids and peer URLs are the
  same at `L` and at a committed `L' ⊒ L` under `clusterImageOk_restModel`'s premises (the docstring's "the conf
  changes are rejected" bullet). It is not in the tree (`restReplay_memKeys`, `ccRest_memKeys_mono` give monotone
  keys only). Then `applySnapshot.spec` gains that premise (or `himg`'s callers prove it), and its three callers
  (`snapRecv_image*` in `SnapRecvFacts`, `SnapRecvOn`, `ApplyAllSnapLemmas`) supply it, or the fact is added to
  `clusterImageOk_restModel`'s post (it claims more, but a model fact). Either way: new premises on proved specs and
  non-mechanical proofs, outside this task's rules ("no new premise"), so stopped here.

### Trust delta once applied (with B6′)

- **Opaque removed: `membership.memBucketsOk`** (baseline and the seven collections). Trusted definitions added: the
  definition above (≈15 lines), `apply.clusterDowngradeKey`, `apply.MemberM.utf8Ok`; `memberEnc` stays opaque
  (with its axiom `memberEnc_id_learner`, unchanged).
- **Axioms changed, both claiming less or the same of Go**: `clusterImageOk_restModel.wp_proof` (post weaker: two
  clauses dropped); `Recover.wp_proof` (premise: definition instead of the docstring meaning, plus B6′; for every
  image the old docstring admitted, B6′ holds at the callers, so nothing true becomes unusable).
- No axiom added, no premise of a top-level statement.

### Order (unchanged otherwise)

B1 + B6′ + B9 together: the definition; `Recover.spec` and `specFolded` (shared and owned) take B6′ / the owned
premise; the model lemma (ids and peer URLs constant past the boot log); `applySnapshot` and its callers; `Finalize`'s
restart arm (`bootClusterImageR`'s premises); then baselines (`--check --update`: −1 opaque). Then B3 (the members
read: `MustReadMembersFromBackend`'s strengthened post, R-B3 (a)), B5/B8/B10 and the `Recover` proof.

## B3 after the total spec (json-member2, 2026-12-04: plan, not started)

The total Member spec is in place (`notes/json-model.md`, "Status (json-member2)"). B3's steps:

1. `MustReadMembersFromBackend`'s post gives whole member records, as `memDecPostT` states over
   `memDecodeT` (option (b): `memberAt` records PeerURLs' nil-ness), and `(membersOfBk bk).2 = ∅` where
   the bucket is empty.
2. `apply.memberEnc := membership.memberJson` (`Json.lean`; at a non-nil peer-URL slice
   `BootValues.memberJSON_eq`). This needs:
   - a Go difference test against `json.Marshal`;
   - a re-review of `MustSaveMemberToBackend`'s axiom at the defined encoder.
3. `membership.membersOf :=` the fold of `memRunT` over the `members` bucket and of the keys over
   `members_removed`. This retires the axioms `membersOfBk_empty` and `membersOf_decode`
   (`InvRest.lean`). The latter's three conjuncts become lemmas:
   - a round trip `memRunT (memberM0 ⟨id⟩) (memberJson mm) = …`;
   - the UTF-8 premise `hu` stays where `jsonQuote` coerces.
4. A ledger entry for `ccValidOn`, whose meaning moves from an opaque to the fold.

Steps 2 and 3 change trusted text (the opaque `memberEnc`, `membersOf`, two axioms). Their
before/after packet goes to coordinator-E before they are applied.

## B3 (recover-b3, 2026-12-04): packet for coordinator-E (trusted text), and what is done

Branch `recover-b3/2026-12-04` (json-member2 and `lean` merged). Coordinator-E's decisions: #50 7404355989.

**Done (untrusted):** `membership.memberEncB pn mm` (`Proof/.../api/membership/JsonMemberEnc.lean`): `json.Marshal`
of a member over its record and its peer-URL slice's nil-ness; `memberJson_eq_encB`: the model's `memberJson v ps cs`
(proved of the generated encoder) is `memberEncB (PeerURLs' = nil) ⟨ID', ps, IsLearner', Name', cs⟩`. Difference test
against real `encoding/json`: `examples/axiomcx/memberencnil`, `TestMemberEncBDiff` (20000 random members: escapes,
non-ASCII, invalid UTF-8, U+2028/9, nil and empty slices, learners; passes at go1.27.3). No spec or axiom names
`memberEncB` yet.

**Why `MustReadMembersFromBackend` is not proved this session.** (i) `readMembersFromBackend`,
`MustReadMembersFromBackend`, `UnsafeReadMembers` and `mustParseMemberIDFromBytes` are names-only in `schema.toml`
(`snapshotmeta.ReadMembers` is translated but unproved). Proving it needs a translation change plus four proofs over
the backend's read specs (the pattern of `alarmBackend.GetAllAlarms`). (ii) Retiring `membersOf_decode` (and giving
Recover whole records) needs a round trip:
`memDecodeT (memberM0 ⟨id,[],false,[],[]⟩) (memberEncB pn mm) = some st` with `st.m = mm`, under `mm.utf8Ok ∧ mm.id = id`.
Nothing exists for it beyond the plain subset (`JsonRoundTrip.lean` is plain-only, and there is no
`unqFrom (jsonQuote s) = s` lemma). It needs three things:
- `unqFrom` of `jsonQuote s` is `s` for valid UTF-8 `s` (escapes `\u00XX`, ` `, `\"`, `\\`, `<>&`; raw multi-byte
  sequences through `stepF`);
- the scanner accepts `memberEncB` (`memValid`);
- a run of `decMember` over its five keys.

Estimate: several hundred to a thousand lines. `memNoStuck` follows from the same run (each key is written once).
`memberEnc_id_learner` also follows from the round trip; for `id` alone, a short prefix argument through `decN_inj`
is enough.

### The packet (before → after; all trusted text)

1. **`apply.MemberM` gains `peerNil : Bool`** (option (b), "a flag in the record"): whether `PeerURLs` is the nil
   slice (it matters only when `peerURLs = []`). It goes in the record, not in `memberAt` alone, because
   `RestM.mem : GMap w64 MemberM` is what `restUpdateAttrs` re-saves (`memberEnc (m.withAttrs a)`), and `restAfter`
   stays a function only if the flag is there. Churn: 83 files mention `MemberM` (one anonymous constructor,
   `memberM0`), and 23 use `memberAt`.
2. **`membership.memberAt m q mm`** gains the conjunct `⌜mm.peerNil = true ↔ pu = slice.nil⌝`. Each producer
   establishes it:
   - `NewMember`: `false` (`types.URLs.StringSlice` makes a non-nil slice);
   - the conf-change context's decode: `memDecPostT`'s `st.peerNil`. This needs its converse added to `memDecPostT`
     (`st.peerNil = false → PeerURLs ≠ nil`), which holds of `jdec_S_string`, since an array allocates;
   - `Clone`;
   - Recover's read.
3. **`apply.memberEnc`**: before `opaque memberEnc : MemberM → GoString`; after
   `def memberEnc (mm : MemberM) : GoString := membership.memberEncB mm.peerNil mm`. The text of
   `MustSaveMemberToBackend.spec` is unchanged. Its meaning changes through 2 and 3, and it becomes true of Go: this
   closes the defect of the 2026-11-24 ledger entry (evidence `TestPeerURLsNilVsEmpty`, `TestMemberEncBDiff`).
4. **`MustReadMembersFromBackend.spec`'s post** gives whole records, over the proved decoder's model:
   - Before: `membership.membersRead mp (membersOfBk bk).1 ∗ rp ↦$ (membersOfBk bk).2`.
   - After: `∃ ml : GMap w64 Loc, mp ↦$ ml ∗ ⌜∀ id, (ml !! id).isSome = (mem.lookup (memberKey id)).isSome⌝ ∗
     [∗map] id ↦ l ∈ ml, ∃ v st, ⌜mem.lookup (memberKey id) = some v ∧ memDecodeT ⟨id,[],false,[],[],true⟩ v = some st⌝ ∗
     memDecPostT l st`, with `mem := (bk.lookup "members").getD ∅`, and `rp ↦$ (membersOfBk bk).2` as before.
   - The premise is unchanged (`membersDecode bk`). `(membersOfBk bk).2 = ∅` on an empty `members_removed` is a
     theorem of the fold (5).
   - `memDecodeT … = some st` claims that `json.Unmarshal` of a saved member succeeds: in Go, `json.Marshal`'s output
     of a `*Member` decodes without error. `memNoStuck` is part of that claim.
5. **`membership.membersOf`**: before an `opaque … : Option BktData → Option BktData → GMap w64 (List GoString × Bool) ×
   GMap w64 Bool`; after a definition, the decoder's fold:
   - for each `id` with `memberKey id ↦ v` in `members`, `(memDecodeT ⟨id,…⟩ v).map (fun st => (st.m.peerURLs, st.m.isLearner))`
     (keys that are not a `memberKey` are dropped: `membersDecode` excludes them);
   - `id ↦ true` for each `memberKey id` in `members_removed`.

   Then `membersOfBk_empty` is a theorem (retired). `membersOf_decode` stays an axiom, now over defined functions,
   until the round trip is proved (then it is retired); its third conjunct (the removed map) is a theorem at once.
6. **`ccValidOn`** (`InvRest.lean:108`): its text is unchanged; its meaning moves from the opaque to the fold (ledger
   entry).

Recover needs 4 (whole records) plus the round trip for names and client URLs. If coordinator-E prefers to unblock
Recover first, then until the round trip is proved, `membersOf_decode` is widened to whole records: a trusted change
to an existing axiom, not a new one.

### B3 items 1-6 (implemented, 2026-12-04; coordinator-E's "OK to 1-6", #50 7419009237)

The plan below is done, except the round trip (R1-R3, `member-rt/2026-12-04`, another session) and the
`memDecPostT` converse noted here. Branch `recover-b3/2026-12-04` (local `b3-impl`), with `origin/lean` merged.

- **Item 1.** `apply.MemberM.peerNil : Bool` is its last field. `memberM0` and `ccZero` set it to `true` (the preset
  `Member{ID: id}`), and the boot, Build and `newMember` literals set it to `false`. `ccSet`'s `peerURLs` case sets it to
  `v.isNull` (new `membership.JVal.isNull`). `ccFold_memberMs`, `ccDecode_memberJsonM`, `ccMemberOf_memberJsonM`,
  `memberJSON_ccDecode` and `ccMemberOf_memberJSON` take `(hpn : m.peerNil = false)`.
- **Item 2.** `memberAt` gains `⌜mm.peerNil = true ↔ pu = slice.nil⌝`, and every destructure and rebuild carries it.
  The producers:
  - `newMember` gets it from `URLs.StringSlice`'s post, which now has `out ≠ slice.nil`, through `make`;
  - the conf-change decode gets it from `jdec_S_string` part 1's post (`v.isNull ↔ s = nil`), then `ccOwn`'s third
    conjunct, then `JSONModelUnmarshal`'s and `json.Unmarshal`'s posts;
  - `applyConfChange` gets it from `memberAt_of_owned`, which takes `hpn`.

  `make`'s non-nil slice comes from `Proof/SliceMakeNN.lean`: `wp_slice_make3_nn` and `wp_slice_make2_nn` are local
  copies of Perennial's specs with the post the open `notes/perennial-changes.md` entry proposes, proved from the body.
- **Item 3.** `def apply.memberEnc [GooseExts] mm := membership.memberEncB mm.peerNil mm`. The opaque is retired, and
  `memberEnc_id_learner` stays an axiom until R3.
- **Item 4.** `MustReadMembersFromBackend`'s post is `membership.membersReadT mp bk ∗ rp ↦$ (membersOfBk bk).2`
  (`InvRest.lean`, section `readT`). It says:
  - one record per `members` key;
  - every value decodes without error under `memDecodeT ⟨id,[],false,[],[],true⟩`;
  - each record is `memDecPostT l st`, with `st.m.id = id`.

  The theorem `membersReadT_read` gives the old `membersRead mp (membersOfBk bk).1`. Its users are
  `buildConfStateFromV3store` and `applyConfChange`; `ValidateConfigurationChange` reads through the latter. The
  converse (`¬ st.peerNil → PeerURLs ≠ nil`, `jdec_S_string` part 2) is not proved. Nothing needs it until
  `RaftCluster.Recover` (still an axiom) re-saves a read member under `memberAt`; the review notes that gap
  (`member-readt-b3.md`).
- **Item 5.** `def membership.membersOf bm br := (membersMap (bm.getD ∅), removedMap (br.getD ∅))`:
  - `membersMap` is the fold of `memDecodeT` at `memberKey id`;
  - `removedMap` is `true` at the removed keys.

  The opaque is retired. `membersOfBk_empty` is a theorem (the axiom is removed).
  `membersOf_decode` keeps its first two conjuncts as an axiom, and its third is the theorem `membersOf_decodeRm`.
- **Item 6.** `ccValidOn`'s text is unchanged; the ledger's B3 entry records its new meaning and is marked decided.
- **Landing condition.** Fresh `axiom` reviews of the read (`notes/axiom-review/member-readt-b3.md`) and of the save
  (`member-save-b3.md`): both **survive**. The evidence:
  - `TestMemberSaveReadT` (`examples/axiomcx/memberencnil/memberreadt_test.go`) runs 20000 random members through the
    real `MustSaveMemberToBackend` into a real backend. It checks the raw bytes against `memberEncB`, reads them back
    through the real `MustReadMembersFromBackend`, and compares them with a Go mirror of `memDecodeT`;
  - `TestMemDecodeTMirror` checks the mirror against `json.Unmarshal` on 30 hand-written values.

  No mismatch was found.

### Next session: implementing items 1-6 and the round trip (plan; recover-b3, stopped at the context limit)

**State at the stop.**
- The packet is sent. `main` posted it on #50 and recommends against widening `membersOf_decode` in the meantime.
- `MustSaveMemberToBackend` at the defined encoder: a brief review says it **survives**
  (`notes/axiom-review/member-save-defined-enc.md`).
- Items 1-6 are not started in Lean.
- json-member2's merge with `json-slice` waits for `json-slice` to reach `origin/lean`. When it does:
  1. merge `lean` into `origin/json-member2/2026-12-04` on a temporary branch;
  2. resolve `Proof/encoding/json/UnmarshalMemberPtrPtr.lean`, keeping both sides (json-slice's `wp_Unmarshal.2.1`
     and json-member2's `memDecodeT` restatement);
  3. build it on the VM;
  4. push it as a fast-forward of `json-member2/2026-12-04` and send `main` the SHA;
  5. merge it into `recover-b3`.

**Items 1-6, in order** (WIP on `recover-b3`; it lands only after coordinator-E's OK):

1. **`MemberM`** (`apply/MemberModel.lean`): add `peerNil : Bool` as its last field.
   - Fix the anonymous constructors: `membership.memberM0` (`JsonDecMember.lean:100`; `peerNil := true`, since the
     preset `Member{ID: id}` has nil URL slices), `Member__JSONModelUnmarshal.lean:74`, and whatever the build reports.
   - `MemberM.withAttrs` keeps `peerNil`.
2. **`memberAt`** (`api/membership/Defs.lean:111`): add `⌜mm.peerNil = true ↔ pu = slice.nil⌝`. Follow the build
   (`etc/importers.py --uses memberAt`: 23 files). The producers:
   - `NewMember`/`newMember`: `StringSlice` uses `make`, so the slice is non-nil (needs `pu ≠ nil` from `make`'s spec);
   - `Member__Clone`: check the Go first (`make`+`copy` when non-nil, nil kept?);
   - the conf-change context's decode: `memDecPostT` gains `st.peerNil = false → PeerURLs ≠ nil`. Check that the
     generated `jdec_S_string` gives a non-nil slice for `[]` (Go's decoder gives `[]string{}`);
   - Recover.

   Consumers only drop the new conjunct.
3. **`memberEnc`** (`apply/RestModel.lean`): `def memberEnc (mm : MemberM) : GoString :=
   membership.memberEncB mm.peerNil mm`, importing `JsonMemberEnc`.
   - Drop `opaque apply.memberEnc` from `etc/tcb-baseline.txt` and the collections.
   - `memberEnc_id_learner` stays an axiom until R3 below. Alternatively, prove `id` now by a prefix argument
     through `decN_inj`.
4. **The reader's post**: packet item 4.
   - Define `membership.membersReadT mp mem` in a defs module that imports `JsonDecMemberT`.
   - Callers to update: `buildConfStateFromV3store` (give it a lemma from `membersReadT` plus the fold to the old
     `membersRead`), `RaftCluster__ValidateConfigurationChange`, `RaftCluster__Recover`, `InvRestart`,
     `InvCrashImage` (grep `MustReadMembersFromBackend` for any others).
5. **`membersOf`** (`InvRest.lean:93`): define it as the fold.
   - Build a `GMap w64` from the `BktData` with `GMap`'s fold/`toList` API. Map each key `k` to its `id` by
     `Classical.choose` of `∃ id, k = memberKey id` (`memberKey_inj` makes it unique).
   - Prove `membersOfBk_empty` and `membersOf_decode`'s removed-map conjunct.
   - Remove the `membersOfBk_empty` axiom from the baseline and the collections (`--check --update`, removals only).
6. **Ledger**: one line for `ccValidOn`'s new meaning, in the B3 entry.

**The round trip (ii)**, as pure lemmas in a new defs module `api/membership/JsonMemberRoundTrip.lean`:

- **(R1) The unquoter inverts `jsonQuote`.** `unqFrom (pre ++ jsonQuote s ++ rest) (pre.length + 1) = s`, and
  `unqEnd` at its closing quote, for `utf8Valid s`. This lemma is general, so it goes in a `Net/` defs module beside
  `Net/Proof/models_lab/jsoncodec/Unquote.lean`. Induct over `s`'s UTF-8 sequences, following `jsonQuote`
  (`Quote.lean`):
  - a plain byte: `stepF_plain`;
  - `\"` and `\\`: `escSimple`;
  - `\u00XX` (control bytes and `<>&`): `escU`/`hex4V`, with `encR` of a code point below 0x80 giving the byte;
  - ` `/` `: `encR` gives back the 3 bytes;
  - raw multi-byte sequences: `stepF` passes bytes ≥ 0x80 through (check this).
- **(R2) The scanner accepts `memberEncB pn mm`** (`memValid`). The existing `full_v`/`scanL_jobj` cover plain strings
  only: generalize `JVal.ok`'s `plainStr` to "the bytes of a `jsonQuote`", with a scanner lemma for `jsonQuote s`.
- **(R3) `decMember` decodes `memberEncB pn mm`.** Run it over the bytes, one `memMember` step per key: `id`, then
  `peerURLs` (`decStrs` over `jsonStrSlice`), then `isLearner`, `name` and `clientURLs` when present. Each key is
  written once, so no step gets stuck (`memNoStuck`). This gives `memDecodeT … = some st` with:
  - `st.m` equal to `mm` (its `id` is the key's), and no error;
  - `st.peerNil = (pn ∧ peerURLs = [])`.
- **After R1-R3:**
  - `memberEnc_id_learner` becomes a theorem (equal encodings decode to equal records);
  - `membersOf_decode`'s first two conjuncts become theorems over the fold, which retires the axiom;
  - Recover gets whole records from item 4 and R3.

## member-rt (2026-12-04): the member encode–decode round trip (pure), done; the two axioms retired

Branch `member-rt/2026-12-04` (recover-b3 `2deca962ff` and json-member2 merged in; MemberM has `peerNil`).

- **R1, done** (`f246dbe938`): `api/membership/JsonQuoteRT.lean`. `unq_jsonQuote`: `unqFrom`/`unqEnd`
  of `pre ++ jsonQuote s ++ rest` at `pre.length + 1` give `quoteDec s 0` and the closing quote;
  `quoteDec_utf8_0 : utf8Valid s → quoteDec s 0 = s`; `strL_jsonQuote`: the scanner's string loop reads
  `quoteFrom s 0 ++ "\"" :: rest` through, for every `s`.
- **R2, done** (`6097151c8f`): `api/membership/JsonMemberScan.lean`. `scanL_encB`, `memValid_encB`: the
  object scanner accepts `memberEncB pn mm` for every member.
- **R3, done** (`e81b83668a`): `api/membership/JsonMemberRT.lean`. The draft's 31 errors were mechanical
  (as listed before); the run's cursor bookkeeping was redone with `drop_eq` (a suffix by its prefix, the
  prefix a sub-list of `memberEncB_split`) instead of chained `drop_app`, and each member step states its
  `memMember` result as a `have` (no implicit `st'`/`k2` left to unification). The run is proved from **any**
  initial member `m0`: `memRunT_encB_any : memRunT m0 (memberEncB pn mm) = some (tailSt mm (encSt2 m0 pn mm))`
  (`jdec_Member` overwrites the id, sets the peer URLs from `null`/the array, and sets a flag, name or client
  URLs only when written), so `memNoStuck_encB_any m0`; instances `memNoStuck_encB` (at `Member{ID: id0}`,
  `MustReadMembersFromBackend`'s) and `memNoStuck_encB_zero` (at `memberM0 (zero_val Member)`, #85's
  `membersElemsOk`, coordinator-E's D2 option P1). From `Member{ID: id0}`: `memRunT_encB`, `memDecodeT_encB`
  (`encSt pn mm`), `encSt_m`, `memberEncB_id_learner`.
  **`peerNil`:** the decoded record's `m.peerNil` is always `true` because the decoder never writes that
  field: it is the initial member's (`⟨id0,[],false,[],[],true⟩`), and the decoder tracks the slice's
  nil-ness in `MemSt.peerNil`, which `encSt` sets to `pn && decide (mm.peerURLs = [])`: `null` decodes to
  a nil slice, `[]` or an array to a non-nil one, as Go does. So `encSt_m`'s `{ mm with peerNil := true }`
  is right, and no encoder/decoder mismatch: `membersOf` reads only the peer URLs and the learner flag.
- **The axioms' statements proved** (`e81b83668a`): `etcdserver/MemberRoundTrip.lean` (defs tier):
  `apply.memberEnc_id_learner_holds` (from `memberEncB_id_learner a.peerNil b.peerNil`) and
  `membership.membersOf_decode_holds` (the bucket's lookup at `memberKey id` is `memberEnc` of `ms.find?`'s
  member, by `hm` and `memberKey_inj`; its decoding by `memDecodeT_encB`; peer URLs by `quoteDec_utf8_0`;
  `hnd`, `br`, `rs`, `hr` unused, kept from the axiom's statement).
- **The axioms retired** (the next commit): `apply.memberEnc_id_learner` (`RestModel.lean`) and
  `membership.membersOf_decode` (`InvRest.lean`) deleted, their uses (`RestConf`, `RestReplay`,
  `BootRestartR`) on the `_holds` theorems; `etc/tcb-baseline.txt` and the six collections naming them
  (`server`, `etcd-dist`, `putget-dist`, `k8s-dist`, `etcd-all-single-process`, `k8s-all-single-process`,
  plus `apply`, `client`, `server-raft`, `snapshot`, `v3rpc`) updated, removals only: the two axioms, and
  B3's stale entries (`axiom membership.membersOfBk_empty`, `opaque apply.memberEnc`, `opaque
  membership.membersOf`, all defined or proved since B3 but still listed).

## msm-noax (2026-12-04): `MustSaveMemberToBackend` proved, its axiom retired

The writer of the members bucket is now proved from its body (`Proof/.../schema/membershipBackend__MustSaveMemberToBackend.lean`),
so the bytes the round trip above reads back (`apply.memberEnc mm`) are those Go's `json.Marshal(m)` writes, through the
encoding/json model (`encoding.json.MarshalMemberPtr`) rather than an axiom's claim. The spec gained `d.P.has mvcc.membersBI`
and `memberAt` the non-nil addresses of the member's embedded structs (ledger 2026-12-04, msm-noax).

## recover-proof (2026-12-04): STOPPED before the proof: `Recover.spec` is false at a non-canonical `peerNil`

Branch `recover-proof/2026-12-04` (off `member-rt/2026-12-04`, `715ebf31ca`). Checking the plan of "The proof of
`Recover.wp_proof` (recover-b7l)" against the B3 definitions, before writing the proof, found the statement false
in one corner. Per the brief (a false spec: stop, ledger draft, report), **no Lean, axiom, baseline or collection
changed**; the axiom `membership.RaftCluster.Recover.wp_proof` stands.

**The defect.** `memberAt m q mm` (B3 item 2) has `⌜mm.peerNil = true ↔ pu = slice.nil⌝`, so `mm.peerNil = true`
forces `pu = nil`, hence `mm.peerURLs = []` (`pu ↦*{q} mm.peerURLs`, and the nil slice has length 0). But
`memBucketsOk`'s members clause (values `memberEnc mm = memberEncB mm.peerNil mm`) does not exclude a member with
`peerNil = true` and non-empty peer URLs, and `memberEncB` reads the flag only on an empty list
(`jsonStrSlice (pn && decide (mm.peerURLs = [])) …`): such a member's bytes are those of `{ mm with peerNil := false }`.

**Counterexample to the statement** (every premise satisfiable): `mem` a static cluster whose members have non-empty
peer URLs (`peerNil = false`, as `clusterMem c mem` forces), `mem' := mem` with one member's `peerNil` set to `true`,
`r` the buckets of `mem` (`memberEncB false mm = memberEncB true mm` for that member, so `clusterImageOk r mem'`), B6′
holds (peer URLs unchanged), B8 and the resources as at `applySnapshot`. `Recover` runs and loads, for that member, a
record whose `PeerURLs` is a fresh non-nil slice (decoded from a non-empty array). The post `clusterMem c mem'` asks
`memberAt m ½ (mem' !! k)` with `peerNil = true`, i.e. `pu = nil`, while `pu ↦*{½}` a non-empty list: false. So the
axiom, as stated, lets a caller choosing such an `mem'` derive `False` (its post is unsatisfiable while its
precondition is satisfiable). No caller does today: `applySnapshot`'s `memI` comes from
`clusterImageOk_restModel`'s `restModel` members, which are canonical (boot members `peerNil = false`; `ccSet`'s
`peerURLs` case sets `peerNil := v.isNull` with `strsOf .null = some []`; `memberM0`/`ccZero` `true` with `[]`).

**The rest of the plan checks.** Every other step of the recover-b7l table has what it needs from the B3/member-rt
definitions: `memDecodeT_encB`/`encSt_m`/`quoteDec_utf8_0` give each loaded record's id, learner flag, name, peer and
client URLs equal to `mem'`'s; `rcLocalIn` and the size bound from B6′ (`mem'` has `mem`'s keys); the removed map
`∅` from clause 3; the version and downgrade slots from `clusterVersion_load` and clause 5. The one other gap is the
known one: `peerNil = false` with `peerURLs = []` (encoded `[]`) needs the decoded slice non-nil, part 2 of
`jdec_S_string`'s spec, provable from the model, **and trusted text**: `MustReadMembersFromBackend` is an axiom
(`membershipBackend__MustReadMembersFromBackend.lean`, in `etc/tcb-baseline.txt`), whose post is `membersReadT`, over
`memDecPostT`; the converse (`st.peerNil = false → PeerURLs ≠ nil`) has to enter `memDecPostT` (or `membersReadT`),
which strengthens that axiom. Its Go basis is the real decoder (`[]` gives `[]string{}`, `TestMemberSaveReadT`'s
mirror), so the strengthening is true; it is a second item for coordinator-E (draft below, item 2).

**Ledger entry draft** (for `notes/specs-only/ledger.md`, once decided):

> ## 2026-12-04 — `memBucketsOk`: the members' peer-URL nil flag canonical (recover-proof)
>
> - **Spec** (trusted). `membership.memBucketsOk` (`InvRest.lean`), the members clause; through it
>   `membership.clusterImageOk`, the axioms `RaftCluster.Recover.wp_proof` (made true),
>   `clusterImageOk_restModel.wp_proof` and the bootstrap image's (`bootClusterImageR`), which claim the new conjunct.
> - **Defect.** `RaftCluster.Recover.spec` is false: for a member of `mem'` with `peerNil = true` and non-empty
>   `peerURLs`, `memberEnc` writes the array (the flag is read only on an empty list), `Recover` loads a non-nil
>   slice, and the post's `memberAt` (`peerNil = true ↔ pu = nil`) fails.
> - **Evidence.** `memberEncB`'s definition (`JsonMemberEnc.lean:31`: `pn && decide (mm.peerURLs = [])`) and
>   `memberAt`'s (`api/membership/Defs.lean:113`); the counterexample in `notes/recover-proof.md`, "recover-proof
>   (2026-12-04)". The Go side needs no test: `json.Marshal` of a non-empty slice never depends on nil-ness.
> - **Proposed change.** The members clause's per-member conjunct gains `(mm.peerNil = true → mm.peerURLs = [])`
>   (`mm.id = id ∧ lookup … = some (memberEnc mm) ∧ mm.utf8Ok ∧ (mm.peerNil = true → mm.peerURLs = [])`).
>   The axioms claiming `clusterImageOk` of `restModel`'s members stay true (`restModel`'s members are canonical, above);
>   consumers only destructure one more conjunct (`ApplyAllSnapLemmas`, `SnapRecvFacts`, `SnapRecvOn`,
>   `SnapApplyWalk`, `ClusterVersionLoad`, `InvRestart`). Alternatives: (b) the same as a premise of `Recover.spec`
>   (and of `Recover.specFolded`) on `mem'`, then of `applySnapshot` and `Finalize` up to `restModel`, with a proved
>   lemma that `restModel`'s members are canonical (no trusted claim grows, more proof work); (c) B6′ widened to the
>   flag (`(mem' !! k).map (fun m => (m.peerURLs, m.peerNil)) = …`), discharged at `applySnapshot` like `hpeer`.
>   Not proposed: weakening `memberAt`'s iff to `(mm.peerNil && mm.peerURLs = []) ↔ pu = nil` (breaks
>   `memberAt_agree`, which joins the two halves of a member).
> - **Item 2 (also trusted): the members read's converse.** `membership.memDecPostT` (`JsonDecMemberT.lean`) gains
>   `(st.peerNil = false → v'.RaftAttributes'.PeerURLs' ≠ slice.nil)`, so the axiom
>   `MustReadMembersFromBackend.wp_proof`'s post (`membersReadT`) claims it. Evidence: Go's decoder gives a non-nil
>   `[]string{}` for `[]` and a non-empty slice for an array (`TestMemberSaveReadT`, `examples/axiomcx/memberencnil/memberreadt_test.go`,
>   `sameRecord`: `(m.PeerURLs == nil) == st.peerNil`, both directions, on 20000 random members read back through the
>   real `MustReadMembersFromBackend`). Needed for a
>   member of `mem'` with `peerNil = false` and no peer URLs (`memberAt`'s `pu ≠ nil`). The decode specs under it
>   (`jdec_S_string` part 2, `jdec_Member`, `UnmarshalMemberPtrPtr`) are untrusted and prove it from the model.
> - **Decision.** Pending (coordinator-E).

**Next session, once decided** (option (a)): apply the conjunct and fix the destructures; prove part 2 of
`jdec_S_string` (`¬ v.isNull → s ≠ nil` for an array) and carry it to `memDecPostT` (`st.peerNil = false → PeerURLs ≠
nil`, item 2) through `jdec_Member`, `memDecodeT` and `UnmarshalMemberPtrPtr`, the read's axiom gaining it; then the recover-b7l table, in
`RaftCluster__Recover.lean` (`UnsafeLoad` inline: it has no spec of its own, and a separate one gains nothing), and
the Link entry and baseline removals of "If decided".

## recover-proof, second stop (2026-12-04): `Recover.spec`'s precondition lacks `c.cid` (ledger draft)

Items 1(a) and 2 are done and OK'd (coordinator-E #50 7424510827): item 1 on `membucket-peernil/2026-12-04`
(merged here), item 2 in its own commits here (the fresh `axiom` review of its strengthened post pending, by another
reviewer). Started the proof: `RecoverLoad.lean` (defs) proves what `Recover` loads from an image:
`membersReadT_memAt` (the read's records are `mem'`'s members at the whole fraction, `memberAt` with its peer-URL
iff, from items 1 and 2 and the round trip), `clusterImageOk_membersDecode` (the read's premise),
`clusterImageOk_removed` (the removed map `∅`), `gmap_size_of_isSome`. Builds on the VM.

**Stopped at a second statement defect.** The member loop's log line (`cluster.go:287-293`, the range over
`c.members`) reads `c.cid` (`zap.String("cluster-id", c.cid.String())`, a `(*types.ID).String` on the field), for
every member, and the members are never empty (the local member, `rcLocalIn`). `Recover.spec`'s precondition owns no
points-to of `c.cid`: not in `isRaftCluster`/`rcLockInv`, `clusterBeOn` or the logger clause. So the body is not
provable from it (`types.ID.String_ptr.spec` needs `p ↦{dq} id`). The folded spec `Recover.specFolded`'s owned case
already takes `membership.clusterCid c cid` (`RaftCluster__RecoverFolded.lean:96`), and `applySnapshot`'s callers
hold `membership.rcCidAddr cl ↦□ cid` (`InvApRes.lean:434`, `ApplyRDefs.lean:379`).

**Ledger entry draft** (for `notes/specs-only/ledger.md`, once decided):

> ## 2026-12-04 — `RaftCluster.Recover.spec` takes the cluster id read-only (recover-proof)
>
> - **Spec** (trusted while the axiom stands; the statement the proof will be checked against).
>   `membership.RaftCluster.Recover.spec` (`Spec/.../membership/RaftCluster__Recover.lean`); its caller
>   `EtcdServer.applySnapshot` (`SnapApplyWalk.lean`, the `hCRec` call), and its shared case in `Recover.specFolded`.
>   SpecPlan: `SpecPlan/Spec/.../RaftCluster__Recover.lean` to check.
> - **Defect.** Too weak a precondition: `Recover`'s member loop logs `c.cid.String()` for each member, and the pre
>   owns no points-to of `c.cid`, so the body cannot be proved from it. (Sound as an axiom: a weaker pre only
>   makes the axiom claim more, and Go's `cid` is written once at bootstrap.)
> - **Evidence.** `cluster.go:287-293` (translated: `RaftCluster.Recover.impl`, `StructFieldRef RaftCluster.ty
>   go!"cid"` under `MethodResolve (PointerType ID) go!"String"`); `types.ID.String_ptr.spec`'s pre `p ↦{dq} id`.
> - **Proposed change.** The pre gains `(∃ cid : w64, membership.clusterCid c cid)` (persistent), as
>   `Recover.specFolded`'s owned case. Before: `… ∗ (∃ lgc : Loc, membership.rcLgAddr c ↦□ lgc ∗ zapLoggerOk lgc) ∗ …`.
>   After: the same with `∗ (∃ cid : w64, membership.clusterCid c cid)` beside it. Discharged at `applySnapshot`
>   from the server's `rcCidAddr cl ↦□ cid` (its spec's precondition gains it if it does not reach it already), and
>   in `specFolded_shared` from the owned case's.
> - **Decision.** Pending (coordinator-E).

**Next session, once decided:**
1. Apply the pre change; discharge it at `applySnapshot` (thread `rcCidAddr cl ↦□ cid` from `InvApRes`'s server
   state into `EtcdServer.applySnapshot.spec` if needed) and in `Recover.specFolded_shared`.
2. Write `Recover.wp_proof` (`UnsafeLoad` inline), following "The proof of `Recover.wp_proof` (recover-b7l)", with
   these specifics found this session:
   - lock the mutex of `clusterBeOn`'s `rcVerAppAt c γ b` (`isRaftClusterV c γ`): no γ agreement needed;
     `ghostVar_update_halves (decide (v ≠ null)) γ _ _` with the lock's half at the end;
   - the `cluster` reads: split `rbOwnIn d.γB clusterBkts r` by `backend.rbOwnIn_split γB memberBkts (· =
     "cluster")` (and `rbClaimToks_split`, keeping the members' tokens aside); `P.RB "cluster" = true` by
     `decide` (`KBReal.P`'s `RB`); `bOpen` from `bkRPool`'s list by `bigSepL_replicate_pred` (as
     `bkRPool_intro`), a reader slot by `rdTok_borrow`/`rdTok_giveBack` with the thread token (the members read
     takes `bkRPool` and the token back whole);
   - the members read: premise `clusterImageOk_membersDecode`, post through `membersReadT_memAt` and
     `clusterImageOk_removed`; the new map whole with the old members' half and `clusterMem`'s half (`memAt_join`),
     then the stores, then `memAt_halve`;
   - `sv := MustParse(version.Version)`: `semver.MustParse.valid hMP _ (by decide)` (as `localBinaryVersion`),
     `version.Version ↦□ "3.8.0-alpha.0"` from `api/v3/version`'s `isPkgInit_access`;
   - `MustDetectDowngrade`/`rcVerSlot`: `apply.clusterVersion_load` from clause 4;
   - the version metric: `membershipInit`'s `ClusterVersionMetrics ↦□ gv`, `vecLabels gv ["cluster_version"]`; the
     label map by `wp_map_make1`/`wp_mapInsert` and a one-entry `labelMapOk` (as `addFeatureGateMetrics`'
     `labelMapOk_two`), the value valid UTF-8 by `version.Cluster.spec` with `semver.semverStr_render` and
     `utf8Valid_of_ascii`;
   - the member loop: `map.forRange` over the new map with the members at half (the lock's), the log line as
     `AddMember`'s `log_line` macro, `setIsLearnerMetric` at `memberAt m ½`.
3. Link (`etc/link-lean-first-server.txt`, `membership_RaftCluster__Recover:` with the callees above), retire the
   axiom from `etc/tcb-baseline.txt` and the seven collections (`--check --update`, removals only), gates.

## recover-proof, done (2026-12-04): `Recover.wp_proof` proved, linked, the axiom retired

coordinator-E OK'd the cid change (#50 7424945860; ledger entry `84d27ece69`), on its conditions: the
ledger entry came first, `applySnapshot` takes the id from `InvApRes`'s `rcCidAddr` and needs no new predicate,
and the change lands with the proof. Applied in `bf9561111a`. The pre now has the persistent `∃ cid, clusterCid c cid`. It is
discharged in `ApplyAllSnap` (both `hS` calls, from `Hcidf`), threaded through `applySnapshot.specSnapM` and the walk,
and in `specFolded_shared` from the owned case's.

**A third pre defect, applied; decision: OK, coordinator-E #50 7426569313, 2026-12-04.** `Recover`'s pre did not take `isPkgInit schema`. `UnsafeLoad`
calls `schema.membershipBackend`'s three readers, whose specs need it. Ledger entry `42b0a2e244` ("PENDING
(coordinator-E)"). It is applied in `bf9561111a` beside the cid, and the callers discharge it trivially (`iframe #`
from the schema init they already hold).

**The proofs** (one commit, `ed3f3838ea`):
- `Spec/.../membership/RaftCluster__UnsafeLoad.lean` (new): the four loaded fields from the image: the version
  (nil, or a fresh read-only parse of the stored string), the members whole (`memAt c 1`), removed `∅`,
  downgrade nil.
- `UnsafeLoad.wp_proof`: split the cluster buckets into the members' and `cluster`'s. Each `cluster` read borrows
  a reader slot (`rdTok_borrow`, a later credit for its later). `clusterImageOk`'s clause 3 gives removed `∅`.
- `Recover.wp_proof`, over `UnsafeLoad`:
  - the lock, both halves of the members joined;
  - `clusterVersion_loaded` (`RecoverLoad.lean`, new), and the version slot's ghost variable updated at once to
    `decide (v ≠ null)`;
  - `buildMembershipMetric`, `MustParse` (panic refuted), `MustDetectDowngrade`, `UpdateCapability` (`onSet`'s
    function generalized to a variable so its local's allocation steps);
  - the member loop (`wp_map_for_range`, the learner metric under `if`, the log line);
  - the version block (log line, metric, as `start`'s);
  - the deferred `Unlock` re-closing `rcLockInv` at the image's members.
- Link: `UnsafeLoad`, then `Recover` with its 14 callees (`etc/link-lean-first-server.txt`).
- The axiom's line is removed from `etc/tcb-baseline.txt` and the seven collections. Its three `axiom-tok`
  allowlist lines (two `entry`, one `trunc`) are removed too.

Item 2's fresh review survives (`9eda321a37`, merged here).

**Gates after merging `origin/lean` (2026-12-04): one gate fails, the snapshot collection.** Everything else passes.
`etc/tcb-collections/snapshot.txt`'s roots reached `Recover`'s axiom, and now reach two of its callees' axioms
instead: `prometheus.GaugeVec.With.wp_proof` and `schema.membershipBackend.MustReadMembersFromBackend.wp_proof`.
Both are already in `etc/tcb-baseline.txt` and in `server.txt`, so the global trust base has one axiom fewer and
none new. The collection would still gain two lines, which the brief's "removals only" rules out.
**Decided (coordinator, 2026-12-04):** OK, since a callee axiom already in the baseline is not new trust. Both lines
were added to `snapshot.txt` (`--check --update`), and every collection now matches.

## crk-noax (2026-12-05): `clusterImageOk_restModel` proved, its axiom retired

Branch `crk-noax/2026-12-04` (off `origin/lean` 2026-12-05).

- **The statement was false.** Nothing in its premises tied `γ.raft.boot` to the committed log or to the boot policy. Two
  boot `AddNode`s whose contexts share a peer URL (or two with one id) meet every pure premise, but the second is refused
  (`ccValidOn`), so the model keeps a member the `members` bucket lacks. The facts the docstring's argument uses are
  `srvRaftLogInv`'s. Ledger 2026-12-05; **decided** by coordinator-E, #50 7426861090: the spec gains the persistent
  `srvRaftLogInv γ -∗` before `srvRLogLb γ L' -∗`, and the post is unchanged.
- **The proof** is `etcdserver/ClusterImageRest.lean` (defs tier), `membership.clusterImageOk_restModel_holds : spec`.
  - The committed log is `boot.map ofM ++ R` (`srvRLogLb_prefix` against the invariant's boot lower bound, and the
    length premise). `R`'s entries are above `0` (`srvIdxOkW`), so every write is `v3`.
  - The invariant `imgInv` says the `members` bucket is exactly the in-memory members' encodings under their ids, their
    names and client URLs are valid UTF-8, the `cluster` version is an accepted one's `semverNorm`, and there is no
    downgrade record.
  - It holds after the boot (`imgInv_boot`, from `boot_fold`'s `bootSaved` bucket, `bootFold_mem`, `memBoot_lookup` and
    the new `memBoot_lookup_some`). It is kept by every later entry (`imgInv_step`): attribute writes save the member
    they overwrite, version requests store an accepted version, and conf changes are refused as in `restEntry_sync`.
  - UTF-8: the boot members' strings are plain JSON strings (`ccFold_plain`, then `utf8Valid_of_ascii`). The
    attributes are protobuf strings, which `irrDecodeC_valid`'s `irrStrOk` validates (`attr_utf8`). `peerNil` comes
    from `restModel_peerCanon`, peer URLs and ids from `memSync`.
- **Callers:** `snapRecv_image` (`SnapRecvFacts`), `snapRecv_imageR` and `snapRecv_imageOnR` (`ApplyAllSnapLemmas`), and
  `SnapRecvOn`'s call now use `_holds` and pass `HrI`.
- **Retired:** the proof module `api/membership/clusterImageOk_restModel.lean` (the axiom) is deleted, and the spec file
  stays as the statement. `SnapRecvFacts` now imports the defs module, so its defs→proof tier-baseline line is gone.
  The axiom is removed from `etc/tcb-baseline.txt` and the six collections naming it (`server`, `etcd-dist`,
  `putget-dist`, `k8s-dist`, `etcd-all-single-process`, `k8s-all-single-process`). `etc/axiom-tok-allow.txt` had no
  line for it. It was never in a `Link`: no function's `wp_proof`, so `gen-link --server` is unchanged.
