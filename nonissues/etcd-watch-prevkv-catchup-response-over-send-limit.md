---
upstream: known
checked: 2026-12-06
links: []
blocks-proof: no
---

# watch: one catch-up response with previous key-values can exceed the server's send limit

A watcher that falls behind is caught up by one `WatchResponse` holding the events of up to 1000 revisions
(`watchBatchMaxRevs`, `server/storage/mvcc/watcher_group.go:28`, enforced by `eventBatch.add`, `:39-64`; sent by
`syncWatchers`, `server/storage/mvcc/watchable_store.go:401`). With `prev_kv` set, the send loop adds to each
non-create event the key's previous value (`server/etcdserver/api/v3rpc/watch.go:445-455`). The new values of a batch
are bounded (1000 revisions of requests of at most `--max-request-bytes` each, about 1.57 GB at the 1.5 MiB default);
the previous values are bounded only by what the store held: with `--quota-backend-bytes` of about 4 GiB or more and
many keys of about 1.5 MiB, a transaction overwriting up to `--max-txn-ops` of them per revision gives a response of
about twice the quota, over 2^31 (and over 2^32) bytes. The server refuses to send any message over `math.MaxInt32`
(`maxSendBytes`, `server/etcdserver/api/v3rpc/grpc.go:36`, `grpc.MaxSendMsgSize`, `:75`), so the watch stream fails
with an error after the response has been built and marshaled (no panic beyond the allocation).

**Why not an issue:** found by analysis (the Watch reply bound's plan, #81, `WATCH-PLAN.md` §5 F2), not run. It is
known behavior with an upstream answer: the client's `WithFragment` option (`fragment` in the create request), which
splits a large response into messages of at most `--max-request-bytes` (`sendFragments`, `watch.go:611-665`). It needs
non-default limits, very large values and a watcher that falls far behind with `prev_kv`; no link recorded.

## Proof

no: outside the verified programs. The top-level workloads that watch with `prev_kv` (Kubernetes') write one key per
request, and the Watch reply bound covers only requests without `fragment` or filters (`watchReqOk`,
`WatchMsgModel.lean`); the bound's kv/txnlin/partition case (several keys per request, values up to
`MaxRequestBytes`) is the separate F1 decision (`notes/STATUS.md`, the FIT section).
