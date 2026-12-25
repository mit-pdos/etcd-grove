---
upstream: none
checked: 2026-12-24
links:
  - etcd-io/etcd#19139 pr merged: made `StartEtcd` close `serversC` when it fails, the other half of this race
  - etcd-io/etcd#19221 pr merged: fixed another race that #19139 brought
blocks-proof: no
---

# embed: StartEtcd can crash the process with "send on closed channel" when a metrics URL cannot be listened on

When a `--listen-metrics-urls` address cannot be opened, `embed.StartEtcd` should return the error. If the member became ready
just before that, a goroutine panics instead, "send on closed channel", and the process dies.

**Expected:** `StartEtcd` should return the listen error, as it does for the peer and client URLs.

**Impact:** programs that embed etcd and handle `StartEtcd`'s error; the etcd binary exits on this error anyway, here with a panic in place of the
message. It is a race that a normal start rarely loses: with the default ticks a single member is ready some tenths of a second after its
start, and an address in use fails at once. It takes a listen that is slow to fail, a stalled process, or short ticks.

**Reproduction:** `TestStartEtcdMetricsListenFails` in
[`issues/etcd-embed-metrics-listen-send-on-closed/metrics_listen_fails_test.go`](etcd-embed-metrics-listen-send-on-closed/metrics_listen_fails_test.go), copied into
`server/embed` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22), go1.27.5. etcd is not modified and no delay is
injected; the configuration makes the race likely: 10 ms ticks, a 50 ms election timeout, and up to 480 metrics URLs that can be opened
before the one that cannot, a different number at each attempt. It panicked in each of 10 runs, at attempt 4 to 15 of 100:

```
$ go test ./embed -run TestStartEtcdMetricsListenFails
panic: send on closed channel

goroutine 3339 [running]:
go.etcd.io/etcd/server/v3/embed.(*serveCtx).serve(...)
	server/embed/serve.go:219 +0x18c7
go.etcd.io/etcd/server/v3/embed.(*Etcd).serveClients.func1()
	server/embed/etcd.go:802 +0xed
go.etcd.io/etcd/server/v3/embed.(*Etcd).startHandler.func1()
	server/embed/etcd.go:901 +0x54
```

**Cause:** `StartEtcd` starts the client goroutines ([`serveClients`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L286)) before it opens the metrics
listeners ([`serveMetrics`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L288-L290)). When that fails, its deferred function closes every `serversC`
([`if !serving`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L121-L126), whose comment assumes that no gRPC server has been started). A client goroutine that has
passed `ReadyNotify` [sends its servers on that channel](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/serve.go#L219).

## Proof

no: the deployments verified today start the server with our own code, not `StartEtcd`. It will block a theorem about etcd's own `main` whose
command line has `--listen-metrics-urls`: in the network model a listen can fail and a goroutine can be delayed at any point, so the panic
is reachable there (`notes/real-startup-plan.md`, section 1).

## Fix

No branch. Calling `serveMetrics` before `serveClients`: no client goroutine exists when it can fail. With that change the test passed in
each of 3 runs.

## Notes

With the default ticks and one metrics URL, in use, 20 runs of 20 returned the error without a panic. With one line added to etcd, a wait for
`ReadyNotify` before `serveMetrics`, 5 of 5 runs panicked with the same configuration; with a one-second sleep in `serve` alone, after readiness, 5 of 5
did not. With 1000 or 3000 metrics URLs that can be opened, 12 of 12 single starts did not panic, presumably because the send came before the close.
