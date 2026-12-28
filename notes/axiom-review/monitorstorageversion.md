# Axiom review: `EtcdServer.monitorStorageVersion.implOk`

Date: 2026-12-22 (#102 item 11, coordinator-E #102 7964170906, 7964370428). The axiom says the storage version's
monitor (`server.go`, over its `opaque` body) returns without a panic from `isServerReqM`, `srvSVRes`, the write budget
and its tokens. Go: the etcd fork at `a6650bcb13a`.

**Closed 2026-12-22** (branch `p2-vermon2-schema/2026-12-22`): the axiom is gone, `EtcdServer.monitorStorageVersion.wp_proof` is over the
body; the stored version's part of the gap is closed by the backend's `storageVersionOk`. Below, the review of the axiom as it was.

## Verdict: false as stated, until `apply.clusterMMOk` (#102 item 10, branch `p2-dgver`) is in

**The gap.** `UpdateStorageVersionIfNeeded` migrates the backend to the cluster version unless that is 3.0.
`schema.UnsafeMigrate` calls `storage.MinimalEtcdVersion` when the target is below the stored version, and that panics on
an enum value of the WAL it does not know
([`etcd-wal-minversion-unknown-enum-panic`](../../issues/etcd-wal-minversion-unknown-enum-panic.md)). So a cluster version
below the server's, other than 3.0, over such a WAL panics the monitor. The specs allow both: the cluster's lock and
`monitorReq` say only "not above the server's" (`apply.semverAtMostServer`), and `reqPropOk_alarmGet` admits an alarm
listing of any alarm type.

**In Go** (`examples/axiomcx/storagedowngrade`; no downgrade request, exported API only): start a member, list alarms of
type 99, `etcdserver.NewServerVersionAdapter(e.Server).UpdateClusterVersion("3.7.0")`. 300 runs with their whole output
kept: 298 print `panic: could not visit EnumNumber [99]` under `monitorStorageVersion`; 79 print the fatal log
`failed to save Raft hard state and entries: ... file already closed` (`raft.go:277`), 77 of them with the panic and 2
without. 297 runs exit with the panic's status 2, 3 with the fatal log's 1. The control, alarm type 0:
60 runs, all downgrade the storage to 3.7.0 and survive.

The fatal log is read as the same crash, not a second one: `storage.MinimalEtcdVersion` closes the WAL (`Reopen`) under
`st.mux` and assigns `st.w` only at its end; the panic unwinds it, its deferred unlock lets the raft loop save to the closed
WAL, and that can exit the process before the panic is printed. The control never prints it. (An earlier run of five that failed with no panic shown had its log lines filtered out; it fits, but its output was
not kept.) It does show that `MinimalEtcdVersion` replaces the server's WAL object, which no spec says.

**In Lean** (`monitorstorageversion/VerRefuteLinked.lean`, checked at p2-vermon `9b49a280002` in the directory
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`; not built by `lake`). `prog_safe`: the program
`go s.monitorStorageVersion(); va.UpdateClusterVersion("3.7.0"); s.Alarm(ctx, r)`, `r` an
`AlarmRequest{Action: GET, Alarm: 99}`, is safe, from the preconditions of the three specs (`ver37` discharges the
version's). `#print axioms`: `monitorStorageVersion.implOk` and Lean's three.

*Checked:* each call's precondition, with 3.7.0 and 99, and their composition, auth off. *Read, not checked:* that a started
member has all of `prog_safe`'s resources at once (`Start` hands the monitors theirs, the RPC handler has `Alarm`'s), and the
link from this three-call program to the Go one (its loop, the wait for storage 3.8.0). `raftRequest.spec`, `Alarm.spec` and
`UpdateClusterVersion.spec` are hypotheses there; the server's `Link.lean` proves them, on the trust base.

**On `lean` before #102 item 11** `UpdateClusterVersion` has no spec, so the exported route is not there. The same request
satisfies `monitorReq`, so `srvMonitorPermitM` with `processInternalRaftRequestOnce.spec` proposes it from a program in
package `etcdserver` (read, not checked).

**No verified workload** sets a cluster version other than 3.0 and 3.8 or lists an unknown alarm type.

## With `apply.clusterMMOk` (3.0, or the server's major.minor)

`monitorstorageversion/VerRefuteDg.lean`, checked at p2-dgver `25d37f6e1c9`: `semverAtMostServer "3.7.0"` is false
(`not_ver37`), so no `monitorReq` sets it and no image `clusterImageOk` admits holds it. The routes to the cluster version:

- `UpdateClusterVersion`, `updateClusterVersionV3`, `SetVersion`: premise `semverAtMostServer`. Closed.
- `processInternalRaftRequestOnce` and `raftRequest`: the permit asks `monitorReq`. Closed.
- `Recover`, a restart, a received snapshot: the image is `clusterImageOk`, whose version is `semverAtMostServer`. Closed.
- `NewCluster`: the version is nil. Read: the lock's slot (`rcVerSlot`) holds nil or a `clusterStrOk` version, so whoever
  builds the lock must show it.

(The first two and the image are checked for 3.7.0; the rest by reading the statements.)

## The stored storage version (closed by stage 2; OPEN until it lands)

`clusterMMOk` does not bound the *stored* storage version. `newPlan` runs before `MinimalEtcdVersion` and returns an error
for a stored minor above 3.8 or another major, but it compares versions trimmed to `major.minor`, while
`target.LessThan(&current)` compares them whole. The target is `major.minor.0` of the cluster version, so a stored version
of the same `major.minor` with a patch gives an empty plan and does reach the call:

- a stored `3.8.1` at cluster version 3.8;
- a stored `3.0.5` at cluster version `3.0.1` (`clusterMMOk` admits any `3.0.x`; `UpdateStorageVersionIfNeeded` returns early
  for exactly `3.0.0` only).

`UpdateStorageVersionIfNeeded` also returns early when the stored `major.minor` is the cluster's, so such a value must appear
between that read and `UnsafeMigrate`'s: `applySnapshot` can swap in such a backend. The monitor's route is read, not run.
`UnsafeMigrate`'s part is run (`examples/axiomcx/storagedowngrade`, `TestStoredPatchReachesWAL`): target `3.0.0`, a raw `3.0.5`
and an unknown alarm type in the WAL panic; with `3.0.0` stored they do not.

**The bound** (`storageVersionOk`, `version/StorageBound.lean`): a stored version that parses has patch 0, whatever its
`major.minor`. True of etcd: `schema.UnsafeSetStorageVersion` (`server/storage/schema/version.go:59-62`) is the only
function that puts a version at the key, and it writes `major.minor.0` of whatever it is given; the migration step that adds
the field (`schema.go:132`, `actions.go:37`) puts the empty string, which does not parse. A failed migration's rollback (`restoreFieldValueAction`, `actions.go:52-65`)
would put back the value that was there before, which met the bound; it never runs: `setKeyAction` and `deleteKeyAction` always
return a nil error, and the proof of `migrationStep.unsafeExecute` runs the action list with no failure possible. Its callers are the migration's steps (`migration.go`) and `etcdutl migrate --force`,
which no deployment here runs (and which writes patch 0 too).

**Where it is proved:**

- the migration's write: `UnsafeSetStorageVersion.wp_proof`, into `UnsafePut`'s premise for the key;
- a fresh backend: no value (`preCreateB`, `bootWin`);
- a commit: the backend's persistent bit `hvV` gives it of the committed data (`obsInX_svKeyOk`), into the certificate of the
  image on disk (`dbImageOn`) and of an image sent (`StopImage`, `senderImage`);
- a restart, from the kept `db` file or a `.snap.db` file: the certificate's row (`NewServerR`, `bootstrapRestartBranch`);
- an installed snapshot: the received image's certificate, from the sender's backend (`applySnapshot`'s contracts).

**`EtcdServer.leaseTimeToLive.implOk` and `implOk_peerProto`** have the bound at both signs, inside the server resources they
are given: `leaseTimeToLive` reads the lessor or asks the primary over HTTP, and never opens, writes or commits a backend, so it
never needs to meet the bound.

**What is outside.** A database file that etcd did not write (edited by hand, or prepared) with a patch in the key. No new
premise says so: the top-level statements already start every member with an empty data directory (`ServerStart`,
`etcdWalAreasInit`), and every later file is one the proof's own steps wrote. The `bootstrap` axioms take the row as a
premise about the image they open, as they take its other rows.
