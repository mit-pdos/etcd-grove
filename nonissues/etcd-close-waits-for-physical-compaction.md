---
upstream: none
checked: 2026-12-22
links: []
blocks-proof: no
---

# embed: closing the server waits for a running physical compaction to finish

While a client's `Compact` request with `Physical` set is running, `embed.Etcd.Close` (and so etcd on
SIGTERM) does not return until the compaction is done, however long, past its own request timeout.

**Why not an issue:** not a guarantee etcd makes: `Close` returns once the compaction ends, and it documents
no bound. (A compaction that was dropped, whose request never ends, is
`issues/etcd-restore-pending-compaction-unclosed.md`.)

**How** (etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1): `Close` gives the gRPC server `ReqTimeout` to stop gracefully, then calls
`Stop`, which cancels the requests' contexts, and waits for `GracefulStop` to return; that waits for every
handler. [`EtcdServer.Compact`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/v3_server.go#L404) waits for the compaction without
looking at its context. `TestCloseDuringPhysicalCompact`
([`close_running_compaction_test.go`](etcd-close-waits-for-physical-compaction/close_running_compaction_test.go),
in `server/embed`) fails with "Close has not returned after 30s"; in a longer run `Close` returned after 59 s,
when the compaction had finished.

## Proof

no: liveness.

## Notes

Waiting on `ctx.Done()` in `EtcdServer.Compact` as well would bound it, and is one of the fixes of the issue
above.
