# `bootstrap.wp_proofRestart` with alarms in the log: independent review (#89, 2026-12-24)

Accepted: coordinator-E, #89 8033544974. The review below is the reviewer's text (paths are of the reviewed worktree, `b02f5cd926a`); its Go
test is in `bootstrap-restart-alarm/`. L1-L4's docstrings are fixed (commit "#89: docstrings say what alarms mean in the image ...").

## Open evidence gaps (not covered by the review or its test)
1. A cluster of several members, and a snapshot really sent by a leader.
2. Auth on, a compaction and a superseded lease revocation under an alarm (read, not run).
3. A crash inside a backend commit or inside `bootstrap`; the test copies the data directory between operations.
4. A disk that is really full while `bootstrap` runs.
5. No Lean counterexample was attempted.

## Finding kept: the contract does not limit alarms to `NOSPACE`
`bootstrapRestartContract` takes any log `L`. That the log holds only `NOSPACE` alarms is the proposers' invariant (`apply.alarmKindOk`), not a
premise. With `CORRUPT` raised the key-value fold is not claimed to be right; the contract stays true, because its postcondition takes from `L`
only the members and the cluster version, which no alarm changes. Its docstring says so.

## A related text that was false of Go, fixed with piece D
`authTie` (in the reach of `EtcdServer.leaseTimeToLive.implOk`, `_peerProto`) said that a request the model's auth state does not grant is always
answered by the auth layer's refusal. With a `NOSPACE` alarm raised and auth on, a denied put is answered `ErrNoSpace`: the capped applier runs
before the auth layer (`apply/uber_applier.go:74-84`, `apply/capped.go:33-46`). No theorem met that case while no alarm could be in the log.
Since piece D it allows either refusal.

## For clients: a refused `Grant` may have issued its lease
A grant that is applied while the backend is over its quota is answered `ErrNoSpace` and its lease exists all the same
(`etcdserver/apply/quota.go:54-61`: `LeaseGrant` runs the inner applier, then replaces a nil error). So no client may take an error of `Grant`
as "no lease". Checked 2026-12-24 at lean `bfc317fe585` and the kube branch: `lessor.Grant.spec` and `NewSession.spec` say nothing of a lease on an
error, and every caller drops the result (the locks and recipes workloads and authlease's grants stop, `leasing.monitorSession` tries again,
`leasetiming` records the outcome as unknown); STM and kube grant nothing.

---

## Independent review: `bootstrap.wp_proofRestart` with a NOSPACE alarm in the log

Target: worktree `/shared/etcd-grove-wt/d4-quota-c` at `b02f5cd926a`, compared with `638927f9ffb` (an ancestor). Go: `/shared/tmp/etcd-grove-d4/dec22/authstop/v2-4fdc/server` (`4fdcfabf5` plus the working-tree read-gate change). Lean paths below are under `Proof/go_etcd_io/etcd/server/v3/etcdserver/`, Go paths under `server/`.
Sections 1-7 were written before the author's note was read; section 8 compares.

## 1. Verdict

**Sound, as far as this change goes: no counterexample found.** I tried each attack in the task, by reading and with a Go test. The change does not make the axiom false. It does make the axiom claim more (section 4), and the new claim is one Go meets, for a simple reason: `bootstrap` never reads the alarm bucket, and nothing in the postcondition depends on it except the statement that the backend holds the image `D`.

This is a judgement from reading and testing. I ran no Lean: that the changed files compile, and that the linked theorem of section 5 still builds, are not checked here.

## 2. Findings by severity

**High: none. Medium: none.**

**Low**

- **L1. The contract admits more logs than its new docstrings suggest.** The restriction to `NOSPACE` (`alarmKindOk`, `apply/Chain.lean:445`; `alarmActOk`, `:433`) is an invariant of the deployment's proposers. It is not a premise of `bootstrapRestartContract`, where `L` is any list whose model gives the buckets of `D` (`InvRestart.lean:1212`). So the axiom also speaks of images with a `CORRUPT` alarm in the bucket. For such a log the KV model is wrong: `kvFold` (`InvRequest.lean:422`) masks what the capped applier refuses, not what the corrupt one refuses. This does not make the axiom false: the precondition only relates `D` to `L`, and what the postcondition takes from `L` (the members and the cluster version) does not depend on alarms. Worth one sentence in the contract's docstring.
- **L2. The change of meaning is not recorded at the axiom.** Neither the axiom's docstring nor the contract's says that `imageRestAt` now covers images with a nonempty alarm bucket and the capped fold. Earlier changes of this kind are recorded there (claim key, auth record size). `etc/tcb-baseline.txt` still has one hash for the axiom; I did not run the check, so I do not know whether that hash covers the definitions the axiom reaches.
- **L3. Stale docstrings on definitions the axiom reaches or that sit beside them.**
  - `InvImage.lean:7-10`: the workload has "no alarm request", the alarm bucket is empty.
  - `InvImage.lean`, docstring of `bkRestAt_boot` (theorem at `:391`): the rest model writes only the member and cluster buckets.
  - `InvRest.lean:504`: "An entry changes only the `members`, `members_removed` and `cluster` buckets".
  - `AlarmMask.lean:259` and `:289`: `rqOk .alarm` is `False`; and "no verified proposer deactivates" beside `alarmRqOk` (`:292`).
- **L4. A mixed request is modelled differently from Go, outside the invariant.** Go skips a request with no side effect when nobody waits for it (`etcdserver/apply/apply.go:51`: `Range`, `AuthUserGet`, `AuthRoleGet`, `AuthStatus`). A request carrying both an alarm and `AuthStatus` would be skipped by Go on such a member, while `restAlarmOf` (`apply/RestModel.lean:290`) applies the alarm. etcd's proposers never build one, and `alarmKindOk` excludes it (`noSideEffect rq = false`). The contract does not, for the reason in L1, and again this only decides which `D` match which `L`.

## 3. Question 1: is there an execution that refutes it?

None found. What `bootstrap` does with the backend: open it, create the meta bucket (`etcdserver/bootstrap.go:322`), maybe swap in a `.snap.db` (`:525`), read the consistent index, create the three member buckets, which an image already has (`storage/schema/membership.go:168`), and load members and version. It has no use of the alarm bucket or the alarm store; the store is made later, in `NewServer`. So a counterexample would need the postcondition to depend on alarms, and it does not: `bootOkRK` (`InvRestart.lean:789`) uses `L` only through `restModelAt`'s `.mem` and the cluster bucket (through `clusterVerTie`), and an alarm entry changes neither (`restAlarmOf_mem`, `restAlarmOf_lookup_ne`, `apply/RestModel.lean`).

The other way to go wrong is a model that no real image meets, which would leave the axiom true and useless. Each case, model against Go:

| Case | Go | Lean | Result |
|---|---|---|---|
| Image before, at or after the alarm entry | alarm write and consistent index in one backend transaction (`storage/schema/alarm.go:52`, `LockInsideApply`) | `alarmsAfter` over the log through the image's index | agree, tested |
| `ACTIVATE`, repeated | second one writes nothing (`alarms.go:62`) | `alarmReqApply` (`apply/RestModel.lean:62`), `alarmRaise` | agree, tested |
| `ACTIVATE NONE` | no effect (`apply/backend.go:109`) | same | agree, tested |
| `DEACTIVATE`: not raised, repeated, `NONE`, `CORRUPT` | no effect (`alarms.go:75`) | deletes an absent key | agree, tested |
| Member id 0 and 2^64-1 | key omits a zero field | `alarmMemEnc` | agree, tested |
| Value under an alarm key | `UnsafePut(Alarm, v, nil)` (`schema/alarm.go:59`), read back empty | `[]` (`AlarmSet.lean:61`) | agree, tested |
| `CORRUPT` raised | bucket holds the pair; later writes refused | bucket right, KV fold not masked | L1; not reachable under the invariant |
| Put or grant under the alarm | always refused (`capped.go:33`, `:44`) | `cappedRefuses` (`apply/Chain.lean:195`) | agree, tested |
| Transaction with a put, nested or in the branch not taken | refused: `costTxnReq` recurses and `costTxn` takes the larger branch (`storage/quota.go:151`, `:161`) | `txnHasPut`, any depth, either branch | agree, tested |
| Transaction with deletes only, `DeleteRange`, revoke | applied | not masked | agree, tested |
| Transaction whose cost overflows `int` | could pass the test | `rqTxnFitsB` leaves it unmasked | not reachable with real sizes |
| Quota applier: `ErrNoSpace`, write applied (`apply/quota.go:36`, `:45`, `:54`) | put, transaction and grant all applied | `chainLog` and `chainTable` pass through `.quota` (`KVModelDefs.lean:548`, `:559`) | agree, tested for all three |
| Order inside an apply batch | entries applied one at a time; chain rebuilt in `uberApplier.Alarm` (`uber_applier.go:227`) | the mask uses the set before each entry | agree, tested |
| Replay below the consistent index | not dispatched (`uber_applier.go:130`) | contract's `c0 = 0`; the image holds the log through `i` | agree, tested |
| Alarm bucket missing | created and committed by `NewAlarmStore` before the apply loop (`alarms.go:112`); the premise `0 < bootLen ≤ i` needs applied entries | `some ∅` | no reachable image without it |
| Received snapshot (second case) | file renamed over the old backend | `D` is the received image; the old backend's alarms are unconstrained | agree, tested |
| Defragmentation | copies the buckets, empty ones included | no effect | one live defrag tested |
| Auth on | the capped applier refuses before the auth check | same effect: nothing | contract does not cover it: `imageRestAt` asks for the start's auth state (`InvImage.lean:219`) |

### The Go test

`src/zz_review_test.go` and `src/zz_export_review_test.go`, added to package `etcdserver` with `go test -overlay`; the source tree is mounted read-only and `/dev` is private. Run with `./run.sh`; output in `run.log`. The model in the test is my own transcription of `kvFold`, `kvMask` and `restModel`, not extracted from Lean.

- `TestReviewRestartAlarm`: one member, 36 steps covering the rows marked tested, except the received snapshot. The data directory is copied after each step (a crash there), with the backend committed after only some steps, so that images lag the log. For the 36 copies and the graceful stop it compares the image with the model at its index (alarm keys and values, KV state, revision, leases), calls the real `bootstrap`, checks that every bucket but `meta` is unchanged, then restarts the server and compares again after the replay. **37 of 37 pass.**
- In 27 of the 37 the image was above the WAL's saved commit index, which the contract excludes (`i ≤ σ.commit`). For those I paired the image with the run's final WAL: a state a crash at the end of the run could leave.
- `TestReviewRecoverSnapDB`: the second case. Old backend at index 6 with no alarm, `.snap.db` at index 8 with one, the log then deactivating it. **Passes.** The snapshot record and file were placed by the test, not sent by a leader.
- Negative control (`REVIEW_NOMASK=1`, `run-nomask.log`): with the capped mask turned off in the test's model, the test fails on KV state, revision and leases. So the comparison does detect a wrong mask.

## 4. Questions 2 and 3: satisfiable, and what is new

**Satisfiable (question 2): yes for the parts the alarm touches.** The test exhibits real images with a raised alarm whose alarm, KV and lease contents are the model's. Before the change no real image with a raised alarm met the precondition, because the model's alarm bucket was always empty. I did not derive the whole precondition for such an image: its other conjuncts and ghost resources are unchanged, and I did not re-examine whether they can all be met.

**What changed (question 3).** "Received" is what the caller must supply, "provided" what it gets back.

| Item | Side | Before | Now |
|---|---|---|---|
| Alarm bucket of `D` (`imageRestAt` through `restModel`) | received | empty for every log | the image of the log's alarm set |
| Lease bucket of `D` (`kvLeases`) | received | every grant in the log counted | grants refused under the alarm not counted |
| KV history of `D` (`kvModel` in `mvccImage`) | received | every write counted | refused writes not counted |
| `srvImageM`, the snapshot directory's certificate | received and given back | the old model | the new model; `bootstrap` adds no snapshot file |
| Backend at `D` (`Hnew`) | provided | `D` with an empty alarm bucket | `D`, whose alarm bucket may be nonempty |
| Members and cluster version (`Hmem`, `Hmembers`) | provided | | unchanged by alarms |
| WAL, raft storage, configuration, consistent index | provided | | text and meaning unchanged |

So the axiom now also promises that `bootstrap` works on a data directory with alarms and leaves them there. Nothing in it goes beyond Go: the postcondition says neither that alarms are loaded nor that the capped applier is installed. That is proved separately, in `NewServer`.

## 5. Question 4: WAL, snapshot, raft state

Nothing becomes false. An alarm request is an ordinary normal entry; `walReadFacts`, the commit bounds and the term rows do not look at entry data. The configuration comes from the members bucket. `clusterVerLogOk` (`InvRest.lean:393`) constrains only cluster-version and downgrade requests.

Supporting evidence: the server's `Link.lean:5545` has `wp_bootstrapRestartContract`, the same statement, proved from the functions' bodies under five pending hypotheses (`:5492`: `bootFsTouchMember`, `bootstrapBackendMetaSnap`, `bootstrapSnapshot`, `wal.Create`, `tornLaw`). By their names none concerns alarms; I did not read their statements. In the two proof files I diffed that feed it, the change is only the new alarm case (`BootRestartCore.lean`, `ClusterImageRest.lean`). If the branch builds, that theorem is stronger evidence than this review.

## 6. Recommendation

Accept the changed meaning. Before landing, add a dated paragraph to the axiom's and the contract's docstrings (L1, L2) and fix the stale docstrings (L3). Confirm with a build that `wp_bootstrapRestartContract` still compiles.

## 7. Not checked

- Anything in Lean: no build, no axiom report, no trust-base check. No Lean counterexample was attempted, since no Go one was found.
- Clusters of several members, and a snapshot really sent by a leader.
- Auth on, compaction and superseded lease revocations under an alarm: read, not run.
- A crash inside a backend commit or inside `bootstrap`. The copies were taken between operations.
- A disk that is really full while `bootstrap` runs. The alarm is about the configured quota, but the two can coincide; the axiom's treatment of write errors is unchanged.
- The parts of the contract this change does not touch (round tripper, reader slots, WAL history with drop records, thread bounds): read only as far as needed here.
- Whether the etcd pin and the reviewed tree differ in files other than those read.

## 8. Comparison with the author's note (read after sections 1-7 were written)

I agree with its main claims: the two definitions whose meaning changes, the only writers of the alarm bucket, the shared transaction of write and index, the replay rule, and that `bootstrap` does not write the bucket. Differences:

- **The note cites a lemma that no longer exists.** It rests "on a log with no ACTIVATE both readings are equal" on `kvMask_getLog`. The branch deletes that lemma and `alarmGetLog`; the name survives only in the header comment of `KVMask.lean`. The claim itself is right: such a log never raises an alarm, and `capMaskFrom_noAlarm` (`AlarmMask.lean`) gives it. Fix the citation and the header.
- **"At `i = 0` the bucket may be absent" does not apply to this contract.** Its first case requires `0 < bootLen ≤ i`. In the second case the old backend may lack the bucket, but the contract says nothing of the old backend's buckets beyond its meta keys. The remark concerns the crash contract.
- **The note argues mostly that real images have the model's shape.** That shows the precondition is met by real images; it is not what makes the axiom true. The axiom is true because the postcondition takes nothing alarm-dependent from `L` (section 3).
- **The note omits** the `CORRUPT` case (L1), the writes the quota applier applies while answering `ErrNoSpace`, and transactions whose only put is nested or in the branch not taken. I found the model right for the last two.
- The note's open items (polarity on the finished branch, the old and new texts through `etc/theorem-tcb.py`) are still open; I did not run them.
