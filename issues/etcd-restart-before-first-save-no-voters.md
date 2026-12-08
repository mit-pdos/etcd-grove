---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: no
---

# etcdserver: a new single-member cluster that crashes before its first WAL save never becomes ready again

A fresh single-member etcd that is killed after it created its WAL and before its first raft
`Save` completed (and before the backend committed the bootstrap entry) restarts with a raft
configuration that has no voters: it never elects itself, never becomes ready, and every later
restart does the same. The member has to be wiped by hand.

**Expected:** a member restarted after a crash at any point should come back, as it does when the
crash is anywhere else in bootstrap; a WAL holding nothing a `Save` wrote holds raft's initial state.

**Impact:** a single-member cluster (the default `etcd` invocation, and the embedded server many
tools use) killed in a window of milliseconds at its very first start: between `wal.Create` and
the first `Save`'s fsync. The window is narrow but deterministic once hit: the data directory stays
unusable. Multi-member clusters recover (the other members send the bootstrap entries; by code
reading, not tested). Tested at f061acd09; main at 93bdce2f7 (2026-12-07) has the same code by
reading; releases not checked.

**Reproduction:** `TestRestartAfterCrashBeforeFirstSave` in
[`issues/etcd-restart-before-first-save-no-voters/crash_before_first_save_test.go`](etcd-restart-before-first-save-no-voters/crash_before_first_save_test.go),
copied into `server/embed` at etcd-io/etcd@f061acd0902d489041448cdd19d71a345d27b9f5 (2026-10-08),
with [`raft-before-save-hook.patch`](etcd-restart-before-first-save-no-voters/raft-before-save-hook.patch)
applied, go1.27.3. The patch adds a test hook at `raft.go`'s existing `raftBeforeSave` gofail
point, in place of a gofail build. The hook only pauses the first `Save`: it writes nothing and
changes no state. The test copies the data directory while the `Save` is paused, and that copy is
the crash image: what a real crash at that point leaves on disk. It then restarts a member on the
copy:

```
$ go test ./embed -run TestRestartAfterCrashBeforeFirstSave
--- FAIL: TestRestartAfterCrashBeforeFirstSave (21.03s)
    crash_before_first_save_test.go:132: restarted member not ready after 20s: leader 0, committed 0
```

The restart logs `Constructed a new raft snapshot from v3 state ... "confState":""` and
`newRaft ... [peers: [], term: 0, commit: 0, applied: 0, lastindex: 0, lastterm: 0]`.

**Cause:** `bootstrap` treats any existing WAL as an initialized member
([`bootstrap.go#L77-L90`](https://github.com/etcd-io/etcd/blob/f061acd0902d489041448cdd19d71a345d27b9f5/server/etcdserver/bootstrap.go#L77-L90),
and `embed`'s `isMemberInitialized`, `server/embed/util.go`), so it restarts raft from a WAL that
holds no entries and no hard state, and builds the raft configuration from the backend's members
([`bootstrap.go#L107-L118`](https://github.com/etcd-io/etcd/blob/f061acd0902d489041448cdd19d71a345d27b9f5/server/etcdserver/bootstrap.go#L107-L118)).
The members are written only when the bootstrap conf change is applied and the backend commits,
so before that commit the configuration is empty: raft has no voter and never campaigns. (Once the
backend committed it, the restart works: the configuration holds the member, and the entries at or
below the consistent index are skipped by the apply loop.)

## Proof

no: liveness only (no panic, no acknowledged write lost: before its first `Save` the member
acknowledged nothing). The fork carries a fix the proof does not need: `wal.Unsaved`/`wal.Discard`
at bootstrap (`server/etcdserver/bootstrap.go:77-102` at `a86c6b486`: the unsaved WAL and the
backend are removed and the member bootstraps as new), and `embed`'s `isMemberInitialized` reading
the WAL the same way (94728676f, branch `goose-lean-embedunsaved/2026-12-08`), without which the
first start after the discard failed with `couldn't find local name "m1" in the initial cluster
configuration`.

## Fix

No upstream fix branch. The fork's change is the candidate: at bootstrap, a WAL holding nothing a
`Save` wrote is discarded with the backend (removed first, durably) and the member bootstraps as
new; `embed` decides whether the member is initialized from the same read, so that it loads the
initial cluster configuration. With the fork's fix the test above passes on the first restart.

## Notes

Residual case of the fork's fix: if `embed`'s read of the WAL fails and `bootstrap`'s then
succeeds, that one start fails with `couldn't find local name ...` and the next succeeds. When
`bootstrap` cannot read the WAL it keeps it, so a member whose backend has not committed stays
stuck as upstream does until the read succeeds.
