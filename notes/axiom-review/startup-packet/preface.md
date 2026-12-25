# The preface law and the "no proxy" condition: BLOCKED, a decision is needed

Branch `p2-su-preface/2026-12-24` (worktree `/shared/etcd-grove-wt/p2-su-preface`), on `p2-su-lisnone`. It adds one Go test file.
**No Lean was written or built.** The axiom, the precondition, the rows and the closure do not exist.

## Why it is blocked

The decided condition is: made with `grpc.WithNoProxy()`, or no proxy in the environment. Three closed theorems, and four
results about an example's `Main`, have a client that has neither. Supplying it needs a Go change or a new premise. Both are ruled out.

| theorem | client | why it has neither |
|---|---|---|
| `quepaxa_robust` | `grpc.Dial(ip+":"+port, grpc.WithInsecure())`, `examples/dsverify/quepaxa/replica/src/server.go:116` | The statement covers any deployment address. No premise speaks of a proxy variable |
| `grpcdriver_robust` | `examples/lib/grpcdriver/grpcdriver.go:401` | The same. The address is `127.0.0.1:7301` |
| `k8s_robust_single_process` | `examples/k8s/etcd3/k8setcd3.go:1988` (and `:1899`, in `Main`) | Premises on `ETCD_VERIFY` and `GRPC_BINARY_LOG_FILTER` only. Loopback addresses |
| the `Main` results of auth, auth3, authN, authlease (not closed theorems) | `newUserClient` in each | No option. Loopback addresses |

All but QuePaxa can be saved by a third alternative that is true of Go: **the target is a loopback literal**. Go never uses a proxy
for one (`httpproxy/proxy.go:178-188`), and net/http's own `proxyOk` already says so (`Proof/net/http/Boundary.lean:367`).

**QuePaxa is not saved by it.** Its addresses may be any valid ones.

These theorems are not wrong today. The law is what would be false: behind a proxy, QuePaxa's real client sends `CONNECT` first.

## Decision needed

| option | Go | top-level statements | trusted text |
|---|---|---|---|
| **1. recommended**: the loopback alternative, and `grpc.WithNoProxy()` in QuePaxa's `server.go:116` | one line in the fork, noted in `FIXES.md` | text unchanged | the law, and the condition in `grpcConnCore` |
| 2. `grpc.WithNoProxy()` at the eight places above and in `backup.go:27` | nine lines | text unchanged | as 1, and the condition is only `useProxy' = false` |
| 3. a flag on the address: the law holds only of addresses set up for direct clients. QuePaxa's are not | none | unchanged | larger: `Invoke`, `NewStream`, `Server.Serve`, `bridge.New`, `grpcCliPI_preface` all move |
| 4. a premise on the environment in the statements | none | **weaker** | as 1 |

I expect 1 and 2 to go through; neither is built. Option 3 keeps every program and statement, but its law is not the one that was approved.

## Where the condition goes: in the connection, not in `Invoke`

Law (unbuilt; the disjunction is what `cmux.prefaceOk W` says):

```lean
axiom grpcCliPI_first (Svc : GrpcSvc GF) (cn : Nat) (W : List w8) :
    grpcCliPI Svc cn W ⊢ ⌜W <+: clientPrefaceBytes ∨ clientPrefaceBytes <+: W⌝
```

| | A. a premise of `Invoke` and `NewStream` | **B. a conjunct of `grpcConnCore`** |
|---|---|---|
| text | both axioms gain `grpcDirect conn` | `grpcConnCore` gains the line below. The text of the axioms does not change, their meaning does |
| who supplies it | every caller, through every stub's spec | `NewClient`, `Dial` and `DialContext`, as a premise on the options, target or environment |
| a connection that dials before any call | **not covered** | covered |

B, for option 1:

```lean
-- in grpcConnCore, for its `d` (dopts) and `pt` (parsedTarget)
(⌜d.useProxy' = false⌝ ∨ ⌜netAddrLit (targetEndpoint pt) = true⌝ ∨ http.noProxyEnv)
```

- A is unsound with the law. `grpc.Dial` connects at once. With a proxy it sends `CONNECT`, and no `Invoke` ever runs
  (`TestProxyCrash`: the process dies).
- `NewClient` alone does not connect (`NewClient/idle` below), but all later dials belong to the `ClientConn` it made.
- The alternative is on the target, not on the resolved address: grpc picks the proxy from `target.Endpoint()`
  (`delegatingresolver.go`, `New`).
- With B, `grpcConn`, `grpcConnFresh` and `dialAddr` all rest on `grpcConnCore`. So no axiom or proved spec lets a client write under
  `grpcCliPI` without the condition. A raw program can still write a prefix of the preface through `ccDialOk`, which the law allows.
- `bridge.New` also writes on such a connection. It copies bytes it received from a client of the same table, so the law holds of it too.

I expect these rows to move: `Invoke`, `NewStream`, one new axiom. Not measured.

## The users

| user | connection made by | side |
|---|---|---|
| etcd and k8s programs that use `etcdstart.NewClient(s)` (putget, putgetN, lease, watch, txnlin, cache, partition, k8s compactor, dist's client, readproxy, kvremote, ...) | `common.go:245` | `WithNoProxy` |
| dist's user clients, dist's kubernetes client, k8s dist's store | `dist/client/auth.go:29`, `kube.go:42`, `k8s/dist/store.go:58` | `WithNoProxy` |
| etcdutl's snapshot, through `examples/etcd/dist/backup` | `backup.go:27`, no option | environment: the start state is concrete, with an empty environment |
| auth, auth3, authN, authlease, k8s etcd3 | no option | **neither**; loopback |
| grpcdriver | no option | **neither**; loopback |
| QuePaxa | `grpc.Dial`, no option | **neither**, and not loopback |
| clientv3's `New`, `Dial`, `dial`, `dialWithBalancer` | pass the caller's options on | `clientCfgOk` allows zero `WithNoProxy` options, so it needs the new premise |
| KvRaft, RaftWitness, the other parts; etcd's restart programs (`etcd_restart_robust_single_process`) | no gRPC client | none |

**Later, for etcd's `main`:** the gRPC gateway dials the server's own port without `WithNoProxy` (`server/embed/etcd.go:834`). Under B its
`NewClient` needs the loopback or the environment alternative.

## Evidence

grpc-go v1.84.0, `internal/transport/http2_client.go`, by reading:

| what could write before the preface | finding |
|---|---|
| dial (`:160-187`) | a custom dialer is called first: our connections have none. A proxy address goes to `proxyDial`, which sends `CONNECT` (`proxy.go`). Otherwise a plain TCP dial |
| who sets a proxy address | only the delegating resolver, used unless there is a dialer or `!useProxy` (`resolver_wrapper.go:89`) |
| credentials handshake (`:295`) | insecure returns the connection untouched (`insecure.go:43`) |
| keepalive (`:410`), reader (`:420`) | started before the preface, but frames go to `controlBuf`. Only the loopy writer sends them, and it starts at `:476`, after the preface |
| the preface (`:431`) | the first write, straight to the connection. An error or a short write returns, leaving a prefix |
| SETTINGS, WINDOW_UPDATE (`:454`, `:461`) | after it |
| error paths, GOAWAY | `Close` queues a GOAWAY, but `writerDone` is already closed and no writer runs, so nothing is sent |
| other makers of a transport | one caller only, `clientconn.go:1526`. Every reconnection goes through it |

The earlier reviewer ran 1885 connections in 13 configurations: all sent a prefix or an extension of the preface. I did not rerun them.

My tests: `examples/stdlib/servelis/proxy_test.go`; output in `/shared/tmp/ps2/p2-su-preface/gotest.log`. All pass. The proxy is the
served port itself. "host" is a non-loopback address of the machine.

| client | target | variable | HTTP listener | gRPC listener |
|---|---|---|---|---|
| `NewClient` and a call | host | `HTTPS_PROXY` or `https_proxy` | 1, `CONNECT` | 0 |
| the same | host | `HTTP_PROXY` or `ALL_PROXY` | 0 | 1 |
| the same | loopback | `HTTPS_PROXY` | 0 | 1 |
| the same, `WithNoProxy` | host | `HTTPS_PROXY` | 0 | 1 |
| `NewClient`, no call | host | `HTTPS_PROXY` | 0 | 0 |
| `Dial`, no call (QuePaxa's way) | host | `HTTPS_PROXY` | **1, `CONNECT`** | 0 |
| the same, `WithNoProxy` | host | `HTTPS_PROXY` | 0 | 1 |
| `clientv3.New` and a `Get` | host | `HTTPS_PROXY` | 2, `CONNECT` | 0 |
| the same | loopback | `HTTPS_PROXY` | 0 | 1 |
| the same, `WithNoProxy` | host | `HTTPS_PROXY` | 0 | 1 |

`TestProxyCrash`: one process serves both sides through cmux and calls `grpc.Dial`, with no RPC. Its HTTP handler starts a goroutine that
panics. With the proxy it crashes. With `WithNoProxy`, or with no proxy, it does not.

## Attack, as far as it goes without a build

- **The law with no condition is refuted in Go** by `TestProxyCrash`. The matching Lean proof was not written; it would also need
  `cmux.HTTP1.spec`, which has no proof.
- **The pair is consistent.** `grpcCliP`, the protocol the opaque stands for, meets both laws: `grpcCliP_preface`
  (`InvGrpcCallLib.lean:1766`) and `exp_law_intended` (`ExpClient.lean`, built by the previous agent and the reviewer, not by me).
- **With `ServerServe_noConn_implOk`:** that axiom is not affected. Its premise is false when a connection arrives. The law is what would
  wrongly supply that premise.
- Not done: an attack on the built statement, since there is none.

## What could go wrong

- A new way to make a `ClientConn`, or a new dial option (a dialer, other credentials), must keep the condition.
- The environment alternative assumes the environment does not change after start, as `noProxyEnv` does already.
- The `models/grpc` model reads no proxy variable, so no proof over it will notice a missing condition. Only the conjunct in B does.
