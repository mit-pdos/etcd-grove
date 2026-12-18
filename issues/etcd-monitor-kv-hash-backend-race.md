---
upstream: known
checked: 2026-12-18
links:
  - etcd-io/etcd#21873 pr closed: proposed locking this read, closed without merging
blocks-proof: yes
---

# etcdserver races on the backend during periodic corruption checking and snapshot installation

A member installing a Raft snapshot can race with its periodic corruption check.
The Go race detector reports a read and write of the server's backend interface
even with backend verification disabled.

**Expected behavior.** The monitor should synchronize access to the backend with
snapshot installation, as required by the [Go memory model](https://go.dev/ref/mem).

**Impact.** This affects followers catching up from snapshots with
[`--corrupt-check-time` set to a positive interval](https://github.com/etcd-io/etcd/blob/2e8a5c99e4982c8d4c521be15364ea4c5c68a489/server/embed/config.go#L752).
The default zero interval disables the monitor. The test demonstrates a data
race on v3.7.4. It does not establish data loss or a false alarm.

**Reproduction:** Apply [the test change](etcd-monitor-kv-hash-backend-race/monitor.patch)
with `git apply --unidiff-zero` at the root of etcd-io/etcd@2e8a5c99e4982c8d4c521be15364ea4c5c68a489
(v3.7.4, 2026-11-18). Run the existing snapshot test with the race detector
(Go 1.27.0 linux/amd64). The only changes give the member a nonzero ID so
it is a follower, enable a short interval and attach the monitor
[as Start does](https://github.com/etcd-io/etcd/blob/2e8a5c99e4982c8d4c521be15364ea4c5c68a489/server/etcdserver/server.go#L529-L539).
The test drives snapshot installation via Raft Ready and disables backend verification.

```
$ cd server
$ go test -race -count=1 -run '^TestConcurrentApplyAndSnapshotV3$' ./etcdserver
WARNING: DATA RACE
Write at 0x00c0003f25a0 by goroutine 120:
  go.etcd.io/etcd/server/v3/etcdserver.(*EtcdServer).applySnapshot()
      .../etcdserver/server.go:1078 +0x15d7
...
Previous read at 0x00c0003f25a0 by goroutine 119:
  go.etcd.io/etcd/server/v3/etcdserver.(*EtcdServer).monitorKVHash()
      .../etcdserver/server.go:2272 +0x3cc
...
    testing.go:1865: race detected during execution of test
FAIL
```

**Cause.** [Snapshot installation](https://github.com/etcd-io/etcd/blob/2e8a5c99e4982c8d4c521be15364ea4c5c68a489/server/etcdserver/server.go#L1034-L1079)
replaces `s.be` under `bemu.Lock`.
[The monitor](https://github.com/etcd-io/etcd/blob/2e8a5c99e4982c8d4c521be15364ea4c5c68a489/server/etcdserver/server.go#L2251-L2276)
evaluates `s.be` as an argument before it checks leadership and before the
callee can skip verification. Holding `bemu.RLock` around the entire call
also keeps the old backend open until verification has finished.

## Proof

Yes for the enabled corruption monitor in #92. The translated load needs
read permission while snapshot installation needs exclusive access. The
zero-interval proof does not execute the load. The same test on the project
pin `3677461a6303` reports the write at `server.go:1142` and read at
`server.go:2332`. A local control with the read lock around the call
passed five consecutive runs on both versions.

## Fix

The [fork change](https://github.com/upamanyus/etcd/commit/a495219401b07b42ab3b6c76d08e424bfe5a8636)
on `upamanyus/etcd` branch `fix/monitor-kv-hash-bemu-codex1` adds the regression
test and holds `bemu.RLock` across verification. It is based on `3677461a6303`.
The monitor-enabled snapshot test passed five runs under `-race` on this commit.
