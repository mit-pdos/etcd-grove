---
upstream: none
checked: 2026-12-22
links:
blocks-proof: no
---

# client/v3/naming: canceling an endpoints watch channel can leak its goroutine

A caller of `endpoints.Manager.NewWatchChannel` that cancels the context and stops reading leaks the
goroutine behind the channel, for the life of the process, if two or more batches of updates had not been
read yet.

**Expected:** canceling the context should end the watch, as it does for `clientv3.Watcher.Watch`.

**Impact:** programs that open and cancel watch channels on services whose endpoints change. Each cancel
at a bad time leaks one goroutine and the updates it holds.

**Reproduction:** `TestEndpointManagerWatchChannelCancel` in
[`issues/etcd-naming-watch-channel-leak/watch_leak_test.go`](etcd-naming-watch-channel-leak/watch_leak_test.go),
copied into `tests/integration/clientv3/naming` at etcd-io/etcd@a859bf2eb4d58866d6f49ed07351cea9bfd41cc0 (2026-12-21):

```
$ go test ./integration/clientv3/naming -run TestEndpointManagerWatchChannelCancel
--- FAIL: TestEndpointManagerWatchChannelCancel (6.16s)
        	Error:      	Condition never satisfied
        	Messages:   	endpointManager.watch still runs 5s after its context was canceled
```

**Cause:** `endpointManager.watch` selects on `ctx.Done()` only while it waits for etcd's events; it then
sends the updates with a plain `upch <- deltaUps`
([endpoints_impl.go](https://github.com/etcd-io/etcd/blob/a859bf2eb4d58866d6f49ed07351cea9bfd41cc0/client/v3/naming/endpoints/endpoints_impl.go)). The channel holds one batch, so the second
unread batch blocks the send forever.

## Proof

no: a blocked goroutine breaks no property the `naming` workload of `etcd_robust` checks.

## Fix

No branch yet. Send in a `select` that also waits for `ctx.Done()`.
