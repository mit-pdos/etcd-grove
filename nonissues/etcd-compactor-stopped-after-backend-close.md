---
upstream: none
checked: 2026-12-06
links:
blocks-proof: no
---

# etcdserver: Cleanup closes the backend before it stops the auto-compactor, whose goroutine outlives the stop

`EtcdServer.Cleanup` closes the backend before it calls the auto-compactor's `Stop`, and `Stop` only
cancels the compactor's context without waiting for its goroutine. So a compaction in flight
when the server stops returns after the backend is closed, and the goroutine then reads the
store's revision once more before it sees the cancellation. Nothing in that path reads the
closed bbolt database or panics.

**Why not an issue:** the window is real (a test hits it in 298 of 300 rounds), but harmless: what
the goroutine does after `Cleanup` touches no closed resource. The auto-compactor's `Compact`
is not physical, so `EtcdServer.Compact` never takes the `ForceCommit` branch, and its remaining
reads are of in-memory state and mutexes; every wait ends with an error.

## The path, at etcd-io/etcd@ba12fade988899cbf8e708feb38d23b0954f4587

- The stop sequence (`server/etcdserver/server.go:815-829`): `close(s.stopping)`, `s.wg.Wait()`,
  `s.r.stop()`, `s.Cleanup()`, `close(s.done)`. `Cleanup` (`server.go:949-969`) calls `lessor.Stop`,
  `kv.Close`, `authStore.Close`, `be.Close` (`:961-965`), and only then `compactor.Stop` (`:966-968`).
  The compactor's context is its own (`context.Background()`), not the server's `s.ctx`, so nothing
  before `compactor.Stop` cancels it.
- `Stop` is `cancel()` alone (`v3compactor/periodic.go` and `revision.go`, `Stop`). The goroutine
  checks its context only in the `select` at the top of each iteration.
- The compactor gets `srv.kv` as `RevGetter` and `srv` as `Compactable` (`server.go:384`).
- **`Compact` after or across Cleanup** (`periodic.go:142`, `revision.go:92`, request
  `{Revision: rev}`, `Physical` false) → `EtcdServer.Compact` (`v3_server.go:383`) →
  `processInternalRaftRequestOnce` (`v3_server.go:1060`): atomics (`getAppliedIndex`,
  `getCommittedIndex`, `reqIDGen.Next`); `AuthInfoFromCtx` on a context with no gRPC metadata and no
  peer, which reads only `authStore.enabled` under its mutex (`auth/store.go:937`, `:1056-1064`,
  `:1013-1016`) and returns nil; `s.w.Register` (memory); `s.r.Propose`, which returns
  `raft: stopped` once raft's node has stopped (raft `node.go`, `stepWithWaitOption`, `<-n.done`);
  then a wait (`v3_server.go:1124-1134`) on the result channel, `cctx.Done()` (derived from the
  compactor's context: `etcdserver: request cancelled` once `compactor.Stop` runs, through
  `parseProposeCtxErr`, `server.go:2359-2362`) or `s.done` (`etcdserver: server stopped`). The run
  loop has stopped applying entries, so the result never comes; the call returns one of the two
  errors. Back in `Compact`, the `ForceCommit` of the backend is only for `r.Physical`
  (`v3_server.go:403-416`), and the success tail's `s.kv.Rev()` (`:430`) is the read below.
- **`Rev()` after Cleanup** (`periodic.go:110`, the top of the next iteration, before the `select`;
  `revision.go:81`, after it): `readView.Rev` (`storage/mvcc/kv_view.go:32-36`) → `store.Read`
  (`kvstore_txn.go:46-64`) takes `store.mu`/`revMu`, calls `s.b.ReadTx()`
  (`storage/backend/backend.go:296`, returns the `readTx` field) and `tx.RLock()`/`RUnlock()`
  (`read_tx.go:130-131`, a `sync.RWMutex`), and reads `currentRev`/`compactMainRev`. No bbolt call:
  `backend.Close` (`backend.go:481`) stops the commit goroutine and closes the db, but leaves
  `readTx` and its mutex usable; `store.Close` (`kvstore.go:525-529`) only closes `stopc` and stops
  the FIFO scheduler.
- The goroutine then sees the cancelled context in its `select` and returns.

The fork the proofs verify (`upamanyus/etcd` `a86c6b486`) has the same `Cleanup` order, compactors
and `Compact` path (`server.go:948-968`, `:381`); it only starts the compactor from `start()` instead
of `NewServer` (`nonissues/etcd-compactor-started-before-start.md`).

## Test

`TestAutoCompactorInFlightAcrossStop` in
[`nonissues/etcd-compactor-stopped-after-backend-close/repro_test.go`](etcd-compactor-stopped-after-backend-close/repro_test.go),
copied as `zz_repro_test.go` into `tests/integration`: a single-member server with periodic
auto-compaction every 20ms under a write load, stopped (`HardStop`) as the compactor logs that it
starts a compaction; 10 servers per run. A round counts when the `Compact` call failed with
`request cancelled` or `server stopped`, i.e. was waiting while `Cleanup` closed the backend (and so
ran `Rev()` on the closed backend right after).

```
$ go test -race ./integration -run TestAutoCompactorInFlightAcrossStop -count=30 -v
```

go1.27.4, `-race`: at etcd-io/etcd@ba12fade98, 30 of 30 runs pass, the compaction in flight across
`Cleanup` in 298 of 300 rounds (10/10 in 28 runs, 9/10 in 2); at the fork's `a86c6b486`, 30 of 30
pass, 300 of 300 rounds. No panic, no race report. (Shorter periods hit, at upstream, the
before-`Start` panic of `nonissues/etcd-compactor-started-before-start.md` instead: a 2ms period
panicked once in 30 runs at `v3_server.go:1108`, `s.w.Register` on the nil wait registry.)

## Proof

no: harmless for every top-level property. A Lean proof of a stop with a running compactor
(Stage C of the cmp removal) must still let the compactor goroutine outlive `Cleanup`: its
contract has to cover `Compact` returning an error after the server's stop and `Rev()` on a store
whose backend is closed (the `readTx` mutex and the store's in-memory revisions only), not assume
that `compactor.Stop` joins the goroutine.

## Notes

Swapping the two steps of `Cleanup` (stop the compactor first) would not close the window either,
since `Stop` does not join the goroutine; the code only stays safe because nothing on the
compactor's path after the stop reaches bbolt.
