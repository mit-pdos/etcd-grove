# Review: a request net/http's server hands a handler has no query (2026-12-22, #102 item 9)

**Target.** `http.reqAt` (`Proof/net/http/Boundary.lean`) and `reqAtP` (`Preds.lean`) say `RawQuery = ""` of the
received request's URL. So `axiom http.Serve_implOk` promises it of every request a handler gets. Exact text: #102
7960678840 (T1). An independent attack did not refute it. coordinator-E approved it on the condition of the list below
(#102 7960752039).

**What it rests on.** `HReq` does not record a query, so the claim is a property of every sender: no spec lets a
program put a request with a query on the wire. A program that sends one some other way has no proof, so it cannot use
the claim.

**The rule for later changes.** A change that adds a sender, or widens one below, so that a request can carry a query
must record the query in `HReq` and state `reqAt` with it. It must not leave `RawQuery = ""`. Update this list in the
same commit whenever a sender is added.

**A second claim rests on this list** (2026-12-25): the axiom `grpcCliPI_first` (`InvGrpcDialOk.lean`) says that whatever is written to a gRPC
address starts with the client preface. A client that follows a redirect to such an address writes `GET /…` there. So a sender that follows
redirects needs, besides the query's record, `http.httpProtoAt` of every target it follows. `etc/redirect-check.py` (in `etc/gates.sh`, 2026-12-26) fails
if a specification or a model of `*http.Client`'s `Do`, `Get`, `Head`, `Post` or `PostForm`, or of a function that makes a client with Go's default
`CheckRedirect` (`etc/redirect-names.txt`), appears without `redirLastOk`.

## The senders

From a search of `Proof/`, `Spec/` and `etc/tcb-baseline.txt` for `NewRequest`, `Get`, `Do`, `RoundTrip` and trusted
bodies that send, and of etcd at the pin (`a6650bcb13a`, `client/`, `pkg/`, `server/`) for `http.Client{`, `NewRequest`,
`RoundTrip` and `Do`.

### net/http's own specs

| Spec | Why no `?` | Why no redirect |
|---|---|---|
| `NewRequest_spec` (`NewRequest_implOk`) | the URL is `urlOf host path`, whose `String` escapes a `?` of `path`, or `"http://" ++ host ++ path` with `path` one of the literals `/leases`, `/members/hashkv`; `host` is `urlHostOk` (letters, digits, `.`, `-`, one `:`) | builds a request, sends nothing |
| `reqURL_spec` (`reqURL_okP`) | gives the request's URL read-only, so its `RawQuery` cannot be set after `NewRequest` | sends nothing |
| `roundTripperOk`'s `RoundTrip` | sends a `reqOwn`, which only `NewRequest_spec` makes | `Transport.RoundTrip` never follows one |
| `ClientGet_spec` (`ClientGet_implOk`) | `"http://" ++ a ++ path`, `urlHostOk a`, `urlPathPlain path` (no `?`, `#`, `%`) | `redirLastOk`: `CheckRedirect` answers `ErrUseLastResponse` |
| `leasehttp.ClientDo.spec` (`ClientDo.implOk`), `HashByRev`'s `cc.Do` too | a `reqOwn` (`doReq`) | `redirLastOk` |

A raw connection is no way round: only net/http's client may write on a connection to an HTTP address (`httpCliP`,
opaque), and gRPC, below.

### Proved over those specs

No assumption of their own: rafthttp's `createPostRequest`, `streamReader.dial`, `pipeline.post` and
`snapshotSender.post`; `leasehttp.RenewHTTP` (`/leases`) and `TimeToLiveHTTP` (`/leases/internal`);
`getClusterFromRemotePeers` and `isMemberBootstrapped` (`/members`); `HashByRev` (`/members/hashkv`).

### Trusted bodies that send

These specs do not show the request, so the table reads the Go. Each URL is a peer URL followed by a literal path. A
peer URL is `types.plainPeerURL` (`http://` and a `host:port` of the grammar above), except where noted.

| Axiom | Requests | Peer URL plain by | Redirects |
|---|---|---|---|
| `rafthttp.addPeerToProber.implOk` with `probing.NewProber.implOk` | `GET /raft/probing` (`probing_status.go:41-46`) | its premise | `prober.go:63` calls `RoundTrip` itself |
| `EtcdServer.monitorClusterVersions.implOk` | `GET /version`, `GET /downgrade/enabled` (`cluster_util.go:257`, `:397`) | `srvPlainPeerUrls s` | `ErrUseLastResponse` (`:247`, `:387`) |
| `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto` | `POST /leases/internal`, by `TimeToLiveHTTP` | `srvPlainPeerUrls s` (both) | `ErrUseLastResponse` (`http.go:233`) |
| `bootstrap.wp_proof_dist`, `.wp_proofUnserved` | `GET /members` (`cluster_util.go:81`) | `bootURLsPlain`: `urlRootPlain` says `RawQuery = ""`, `ForceQuery = false`, an empty path and a host of bytes that need no escape, so the URL's string has no `?` | `ErrUseLastResponse` (`:76`) |
| `bootstrap.wp_proofOne`, `.wp_proofRestart` | none (their docstrings) | | |
| `grpc.ClientConn.Invoke`, `.NewStream` (`grpcCliPI_preface`) | `PRI * HTTP/2.0`, the preface gRPC sends to any address it dials | the target is the literal `*` | gRPC follows none |

`EtcdServer.monitorStorageVersion.implOk` sends no request: it reads the cluster's version and writes the backend.

### Not a sender of any proved program

- `promoteMemberHTTP` (`cluster_util.go:295`): `promoteHTTPOk` is a premise nothing supplies, and `NewRequest_spec`
  does not admit its URL. The URL has no `?` (a peer URL, `/members/promote/`, a decimal id), and its client answers
  `ErrUseLastResponse` (`:298`).
- `server/etcdmain/grpc_proxy.go:630`: the one `http.Client` of etcd's server with no `CheckRedirect`. No verified
  program runs the gRPC proxy (some of its request conversions are proved, #102); one that does must first answer this
  client's redirects or record the query.

## Evidence

`examples/axiomcx/httpreqquery` (go1.27.3), all passing:

- `TestNewRequestAnyPath`: `NewRequest` of `urlOf`'s string, over paths with every byte, `?` included, reaches the
  handler with an empty `RawQuery`. `TestClientGetPlainPath`: the same for `Get` at `urlPathPlain` paths.
- `TestRawTargets` (a log, no assertion): `PRI *` reaches the handler with an empty `RawQuery`; the raw targets with a
  query, which no spec builds, reach it with that query.
- `TestMuxSameURL`, `TestMuxPaths`: `ServeMux` hands the handler the same URL, and its own `307` to a cleaned path adds
  no query.
- `TestSmuggling`: a body holding another request's text does not become a request.
- `TestFollowedRedirectHasQuery`: the claim is **false** of a client that follows redirects. A `Location` with a query
  puts that query on the wire. This is why `redirLastOk` is part of the condition.
