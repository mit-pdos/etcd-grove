# Does leaving out the five table packages change what a deployment does?

The model does not run the initializers of `golang.org/x/text/unicode/norm`, `golang.org/x/net/idna`, their copies in the standard
library (`vendor/golang.org/x/...`) and `crypto/internal/fips140/nistec` (`etc/omitted-inits.txt`). They fill package variables, most of
them large tables. The question is whether any code of the deployments that runs reads one.

**Answer.**

| package | what reads its variables | etcd's deployment, k8s's deployment | etcd's own `main`, on `Args`' command line |
|---|---|---|---|
| `golang.org/x/net/idna` | x/net's HTTP/2 client (`authorityAddr`) | not reached | not reached |
| `golang.org/x/text/unicode/norm` | the package above | not reached | not reached |
| `vendor/golang.org/x/net/idna` | net/http, for a host name that is not ASCII; its HTTP/2 client, for any | **`NO_PROXY` can reach it** (below); otherwise only behind the conditions 1-5 | the same |
| `vendor/golang.org/x/text/unicode/norm` | the package above | the same | the same |
| `crypto/internal/fips140/nistec` | `crypto/tls`, `crypto/x509`, `crypto/ecdsa`, `crypto/ecdh` | only behind the conditions 1-4 and 6 | only behind 1, 3, 4 and 6-10 |

## `NO_PROXY`: reached code reads the vendored tables, and no program or premise excludes it

net/http asks `ProxyFromEnvironment` about every request, and grpc about every connection (`delegatingresolver.go:91`). The first call parses
`NO_PROXY` (or `no_proxy`), whether a proxy is set or not, and converts each entry that is a host name by `idnaASCII`
(`httpproxy/proxy.go:269`), which reads the vendored tables if the entry is not ASCII. `proxyEnvSet` (`server.go:219`) deliberately ignores
`NO_PROXY`, the orchestrators and client machines look at no proxy variable at all but for the health workload, and the theorems have no
premise about it. A real run shows it: with `NO_PROXY=bücher.example`, three members and three workloads run 184 statements of the vendored
`idna`, and with the same name spelled with a combining accent also 172 of the vendored `norm` ("Measured").

The real program does not misbehave: its tables are initialized. The model is what is wrong. Its `ProxyFromEnvironment` is inside axioms, which
then describe code that needs variables the model never initializes. The remedies, cheapest first:

1. a premise like the one on `GRPC_BINARY_LOG_FILTER`: on every machine `NO_PROXY` and `no_proxy` are ASCII, or empty. One line in each of the
   statements that have that premise; no proof uses it. It narrows top-level theorems, so it needs their owner's approval;
2. the check in the programs: `proxyEnvSet` also returns true for a `NO_PROXY` or `no_proxy` that is not empty, and the orchestrators and
   client machines call it too. A few lines of Go, and the proofs of the functions that change;
3. translating the packages: 2.4 MB and 3.5 MB of Lean for the vendored pair, of which the second did not compile in 15 minutes.

A reviewer may also accept the axioms as the model of that code: they describe functions of the real binary, whose Go runtime has run these
initializers before `main`, and no translated code reads the tables. Then nothing changes but the reason of the two lines, and each axiom marked
`NO_PROXY` below is trusted to describe the library with its tables initialized. This is an argument, not a check.

`run-tables.sh` assumes this away (condition 5), so its `OK` does not cover it.

## The check

`etc/global-readers/run-tables.sh member|k8s|etcdmain` (go1.27.3, the pins of `examples/go.mod` and `examples/k8s/dist/go.mod`, 2026-12-24)
asks, for every entry point and for the package initializers, whether it reaches a function that mentions a package variable of one of the
five, other than their own initializers. It uses the tool's mode `-whole`: a function value or a method is entered only if code that runs has
made the function value, or put the type in an interface (`whole.go` states the rules and the assumptions).

| run | entry points | result |
|---|---|---|
| `member` | etcd's members, orchestrators, client machines, the read-launch programs | none, given 1-5 |
| `k8s` | the same members, k8s's orchestrators and client machines | none, given 1-5 |
| `etcdmain` | etcd's own `etcdmain.Main` | none, given 1, 3-5 and 7-10 |

k8s's `MainDeployment` takes an observer, which a `-whole` root may not; `Orchestrator`, which the theorem runs, calls it with a fixed one.

The outputs are beside this file (of the controls' call paths only the first ones are kept). Both controls are reported: `net/http.Get`
reaches the two vendored packages and `nistec`, and `x/net/idna.ToASCII` its own package and `x/text/unicode/norm`.

**Checked in the same runs**, for each root: nothing that runs ever stores a value other than zero to `persistConn.tlsState`, `Transport.Protocols`, `Transport.h2Config`,
`Server.Protocols`, `clientv3.Config.TLS` or `TLSInfo.EmptyCN`; and, but for `etcdmain`, to `TLSInfo.{CertFile,KeyFile,TrustedCAFile}` or the discovery
endpoints. So, given 1-3, no client or server is configured for TLS, no HTTP connection is a TLS one, and HTTP/2 without TLS is never on. **k8s/dist uses no TLS**: the same facts hold there.

## The conditions

Named in the script, each with its line; read, not checked. Each is needed: with any one cut or assumption left out, the `member` run
(1-5) or the `etcdmain` run (1, 3-5, 7-10) reports a root (`DROP=NAME`).

1. *Every request's URL is `http://`* (`connectMethod.targetScheme`; `http2RoundTripper`, which net/http registers for `https`, `http2.go:294`).
2. *No endpoint is `https://` or `unixs:`* (`credentialsForEndpoint`, `client.go:360`).
3. *The token type is not `jwt`* (`auth/store.go:1163`). `serverConfig` says `simple`; `Args` gives no `--auth-token`, whose default is `simple`.
4. *No proxy.* A member and the health workload return if a proxy variable is set. The other orchestrators and the client machines do not look.
5. *Host names are ASCII.* Three functions test it before they call `idna` (`request.go:801`, `httpproxy/proxy.go:309`, `httpguts/httplex.go:325`).
6. The facts checked above.

For `etcdmain`, whose settings come from flags, by what `Args` gives and does not give (`examples/etcd/dist/server/etcdmain.go`, on another branch):

7. no `--cert-file`, `--auto-tls` and the like, no `--discovery-endpoints`, no `--config-file`; `EtcdMain` refuses an environment with `ETCD_*`;
8. the client URLs are `http://` (`embed/etcd.go:678`);
9. the first argument is `--name=...`, not `gateway` or `grpc-proxy` (`etcdmain/main.go:31`), and there is no `--enable-distributed-tracing` (`embed/etcd.go:242`);
10. `NewKeepAliveListener` is given the scheme `tcp`, a constant at its one caller outside `grpc-proxy` (`listener.go:115`).

**What fixes the addresses** (1, 2, 5). Not a premise of the theorems, and not only the examples: every program first runs `deployment.WellFormed`
(k8s: `dist.WellFormed`) and returns if it fails. It accepts an address only if it is a dotted IPv4 address and a port in decimal (`AddrOk`), and
the programs write `http://` before it themselves. The theorems quantify over all deployments, and this holds for each. An `etcdmain.Main` run on
another command line is outside this answer.

**Peers.** One of these conditions rests on what a peer sends. If a reply is a redirect, `Client.do` looks at the new host before it asks
`CheckRedirect` (`client.go:701` and `711`), so a `Location` with a host that is not ASCII makes the client read the vendored tables, though etcd's
clients follow no redirect. The peers are members of the deployment, whose handlers redirect only to a path of their own (`ServeMux`). A foreign
process that answers on a member's address is outside every theorem.

## Measured

Not a proof: one run each, statement coverage (`go test -covermode atomic -coverpkg`, which also takes the vendored packages and `nistec`).
Three members (`server.MainDeployment`) and three orchestrators (`putget`, `health`, `maint`) in one process, on loopback addresses, each workload
checked; a test file laid over `examples/etcd/dist`, not kept here. Statements run that a process running no test does not run:

| package | statements | normal run | `NO_PROXY=bücher.example` | the same, `ü` as `u` and U+0308 |
|---|---|---|---|---|
| `golang.org/x/text/unicode/norm` | 1239 | 0 | 0 | 0 |
| `golang.org/x/net/idna` | 561 | 0 | 0 | 0 |
| `vendor/golang.org/x/text/unicode/norm` | 1236 | 0 | 0 | 172 |
| `vendor/golang.org/x/net/idna` | 561 | 0 | **184** | **185** |
| `crypto/internal/fips140/nistec` | 1605 | 0 | 0 | 0 |

For comparison, 1678 of net/http's 5993 statements ran and none of `crypto/tls`'s 5825. k8s's programs and `etcdmain.Main` were not measured.

## The model's side

No translated file and no hand-written model (`Code/`, `TrustedCode/`, `GooseLang/`, the parts' and Perennial's) names one of the five packages
(text search for their Go paths and Lean names).

Some axioms describe Go functions that do reach them. `BARE=1 run-tables.sh member|k8s -from NAMES`, without cuts or assumptions, was asked about
the 355 names taken from `etc/tcb-baseline.txt`. A path counts here if it uses only calls by name and calls with at most two callees; behind a
wider call (any `io.Reader`, any `Stringer`) nearly everything "reaches" TLS, and those answers mean nothing. By that rule these axioms hold of the real code
only because its tables are initialized, or only where the conditions above hold:

| axiom | through |
|---|---|
| `grpc.ClientConn.Invoke.wp_proof`, `grpc.ClientConn.NewStream.wp_proof`, `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | `ProxyFromEnvironment`: **`NO_PROXY`** |
| `http.ClientGet_implOk`, `leasehttp.ClientDo.implOk`, `EtcdServer.leaseTimeToLive.implOk` and `implOk_peerProto`, `EtcdServer.monitorClusterVersions.implOk`, `rafthttp.addPeerToProber.implOk`, `bootstrap.wp_proof_dist`, `wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved` | `Transport.RoundTrip`: **`NO_PROXY`**, the host's name, a redirect's, `https` |
| `http.CloseIdleConnections_implOk` | a queued dial it starts: HTTP/2 |
| `transport.NewTimeoutTransport.implOk` | `nistec`, for a key file |
| `auth.newTokenProviderJWT.implOk` | `nistec`, for an elliptic-curve key. Its spec says the function returns for *any* options |
| `grpc.Server.Serve.wp_proof`, `Perennial.net.http.Serve.wp_proof`, `http.Serve_implOk` | `nistec`, for a TLS listener or credentials |

The bodies left opaque with no axiom of their own that also do: `Transport.RoundTrip`, `v3discovery.JoinCluster`, `bootstrapExistingClusterNoWAL`.
The paths are in `axioms.txt`. The two-callee bound is a judgement, so this list is a reading aid and not a complete one.

## Not covered

Reflection, `unsafe`, assembly and `linkname`, as the tool's header says; the single-process programs (`examples/etcd/all`, `examples/k8s/all`), whose
addresses are the caller's; `GODEBUG=fips140=on`, under which the self-tests of `crypto/internal/fips140` use `nistec`, and which the theorems' premise on `fips140` excludes.
