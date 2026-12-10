---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---

# etcdserver: a first start's `NewServer` returns before any WAL `Save`, and its backend at the first synced `Save` is the constructors' index-0 data

The question (#92, the F12 satisfiability audit of theorem A's open hypotheses; coordinator-E's "mirror" ask): at a
member's first start, what is on disk (1) when `NewServer` returns and (2) when the first `Save` has been synced (the
member's birth), and does a crash at either point recover correctly?

**Why not an issue:** Go is right at both points. A crash at (1) leaves an unsaved WAL, and the next start bootstraps
fresh (`removeBackendDurably`, `wal.Discard`). A crash at (2) leaves a saved WAL beside a backend at consistent index
0, and the next start restarts and replays the WAL. Checked at the fork `upamanyus/etcd@94728676f` (go1.27.1, raft
v3.7.0) with passing tests (10 of 10 runs). What it bears on is our model: theorem A's hypothesis `hNSF`, whose
success post puts the keep slot at `.restart true true` (`γi` shot) when `NewServer` returns. A crash there would
then be classified as a restart, but Go boots fresh.

**What is on disk** (`TestF12AuditNewServerReturnRebootsFresh`, `TestF12AuditBirthBackendOnDisk` in
`etcd-first-start-birth-backend-index0-image/`, in `server/etcdserver/` beside the fork's
`bootstrap_unsaved_applied_test.go`, whose helpers they use; images are copies of the data directory):
- At (1) and (2), in every run, the backend file holds exactly these buckets: `alarm`, `auth` (key `authRevision`
  only), `authRoles`, `authUsers`, `cluster`, `key`, `lease`, `members`, `members_removed`, `meta`. All are empty
  except `auth`, and `meta` has no keys (no `consistent_index`, no `term`: index 0).
- That is the model's `restBootBk` (`InvRest.lean:348`), with an empty mvcc `key` bucket and a meta bucket at index 0,
  the shape of `bkImg` at `A = []`. Every bucket was already committed by `NewServer`'s `ForceCommit`s: lessor
  `lessor.go:834`, mvcc `kvstore.go`, auth `store.go`, and the alarm bucket's as well. So a committed proper prefix of
  the bucket creations exists only inside `NewServer`, before its last commit, when raft is not yet running.
- At (1), the WAL is `Unsaved`: raft runs only from `Start`.
- At (2), the WAL holds the `Save`, and the backend has not committed index 1 yet (the 100 ms batch timer).

```
$ go test ./etcdserver -run TestF12Audit -count=10 -v
    f12audit_test.go:87: NewServer returned: buckets [alarm auth authRoles authUsers cluster key lease members members_removed meta], keys map[alarm:[] auth:[authRevision] authRoles:[] authUsers:[] cluster:[] lease:[] members:[] members_removed:[] meta:[]]
    f12audit_test.go:146: first Save synced: buckets [alarm auth authRoles authUsers cluster key lease members members_removed meta], keys map[alarm:[] auth:[authRevision] authRoles:[] authUsers:[] cluster:[] lease:[] members:[] members_removed:[] meta:[]]
--- PASS: TestF12AuditNewServerReturnRebootsFresh (0.31s)
--- PASS: TestF12AuditBirthBackendOnDisk (0.39s)
ok  	go.etcd.io/etcd/server/v3/etcdserver	7.272s
```

Both reboots match the member that did not crash: the same membership, raft voters and backend `ConfState`.

## Proof

No. It is Go evidence for the F12 audit (#92): `hNSF`'s post as written is the F12 route, and once F12 moves the birth
to the first synced `Save` it cannot be met.
