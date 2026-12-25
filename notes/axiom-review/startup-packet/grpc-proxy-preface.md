# A gRPC client's connection uses no proxy, and what is sent to a gRPC address starts with the HTTP/2 preface

Branch `p2-su-preface/2026-12-24` (worktree `/shared/etcd-grove-wt/p2-su-preface`), on `p2-su-lisnone`. Design (c), chosen by E in #102 8066226199. Not approved.

| commit | content |
|---|---|
| `2078bb43ddb` | QuePaxa's driver, Go only. **Needs a person's approval** |
| `257c0f2d3d8` | its translation |
| `d2532278bcd` | the condition on every gRPC client, and every user's proof |
| `95317ac6dd1` | the law, an axiom |
| `ae5802da320` | notes |
| `127dbbfcb3a` | after review: the law's text, and `grpcCliP_first` proved |
| `1f08fc91e0f` | merge of `p2-su-envis` |
| `55cd0c924e3` | after review: k8s's `CheckClient` asks for a client that uses no proxy. Can be dropped, with `375218d9c80` |
| `5dfe8d6b518` | notes |
| `765d05e69d8` | merge of `p2-su-httpproxy` (`b50404c8a7f`). No conflict |
| `44af970132b` | the law's docstring, final. No statement changes |
| `375218d9c80` | after the recheck: `CheckClient`'s client also uses no TLS (R1). Can be dropped alone |

## The review's verdict

An independent agent reviewed the branch, then rechecked it (`/shared/tmp/ps2/p2-su-review-preface/REPORT.md`, "Recheck"). Verdict: **sound with fixes**. It saw `5dfe8d6b518`,
not the three commits after it.

| finding | state |
|---|---|
| F1, "no proxy variable is set" could hold for free | closed, by `p2-su-envis` |
| F2, the prober may send `GET` to a gRPC address | closed, by `p2-su-httpproxy`, now merged here |
| F3, k8s's `CheckClient` said nothing of a proxy | closed |
| F4, stale texts; R2, two sentences of the docstring | F4 closed by the recheck; R2 fixed in `44af970132b` |
| F5, `grpcCliP_first` proved | closed |
| R1, `CheckClient`'s premise did not exclude TLS | done in `375218d9c80` |
| R3, the law has no line in the baseline, the collections and the exception list | **open, for whoever approves** (see "On approval") |

## What is asked

1. The condition. `NewClient`, `DialContext` and `Dial` ask that the dial uses no proxy. The connection keeps the fact, so `Invoke` and `NewStream` speak
   of direct connections only. This makes both axioms weaker (they claim less).
2. The law, one new axiom, `grpcCliPI_first`. It has no premise.
3. The Go change of QuePaxa's driver.
4. The premise of k8s's `CheckClient` axiom gains one fact: its client dials with no proxy and no TLS. The axiom claims less.
5. Six lines in `etc/model-param-allow.txt`, a gate's exception list. **Not added**: the branch fails that gate until they are approved (see Gates).

**Order.** The law is true only with the two repairs, and both are in this branch:
- `p2-su-httpproxy` (`b50404c8a7f`), approved by E. With the old text of `rafthttp.addPeerToProber.implOk` a client may send `GET` to a gRPC address, and the law says nobody does.
- `p2-su-envis`, approved by E, merged here at `4d1359381d3`. It has since landed on `lean`, at a later commit, `41231e0787b`, which also records its eleven values in the baseline. I did not merge that one.

**On approval**, in the landing commit. I changed none of these files:
- the six lines in `etc/model-param-allow.txt`;
- the moved values in `etc/tcb-baseline.txt` and the collections. The law has no row today, because no result uses it. The review asks for a line where `grpcCliPI_preface` is listed
  (`quepaxa.txt`, `grpc.txt`).

## Why

A port that serves gRPC and HTTP/1 through cmux gives `Match(HTTP1())` no connection only if every client starts with the preface. Behind a proxy
grpc-go starts with `CONNECT`, and the proxy may be any port, also one that serves gRPC. Today's specs do not exclude this.

## Texts

### New: the law (`Proof/google_golang_org/grpc/InvGrpcDialOk.lean`)

```lean
/-- **Whatever is sent to a gRPC address starts with the client preface** (trust boundary, PROPOSAL, not approved: #102,
2026-12-25; design (c)). The converse of `grpcCliPI_preface`: bytes `W` that `grpcCliPI Svc` admits on a connection are a
prefix of HTTP/2's 24-byte client preface, or start with it. It is what lets a port that serves gRPC and HTTP/1 through
`cmux` conclude that `Match(HTTP1())` gets no connection (`cmux.sentOk`, `cmux.prefaceOk`).
Why it is true: `grpcCliPI` stands for what is written on connections to addresses that serve gRPC, and in the closed
world each way to write there starts with the preface, or writes nothing:
1. **A grpc client connection** (`Invoke`, `NewStream`, and the dial at once, `dialAddr`, on every attempt, also after a
   reconnection, an idle period or an address update). grpc-go v1.84.0's transport writes the preface before anything else
   (`internal/transport/http2_client.go`, `NewHTTP2Client`), **if it is connected to the address itself**. Behind a proxy it first sends
   `CONNECT` to the proxy, and the proxy named by the environment may be any address, also a gRPC one. So `NewClient`,
   `DialContext` and `Dial` take `grpcDialDirect` and the connection keeps `grpcConnDirect` (`InvDial.lean`): `WithNoProxy()`,
   or a loopback target, or no proxy variable in the environment the process started with. There is no other way to
   make a `ClientConn` with a spec, and no option with a spec sets a dialer or a transport credential that writes first.
2. **clientv3**: it dials through `NewClient` only (`client.go`, `Client.dial`), and passes on the caller's options (`clientDirect`, `InvClientNew.lean`).
   k8s's `CheckClient` (`defaultFeatureSupportChecker.CheckClient.implOk`) dials each endpoint anew through `Client.Dial`: its premise
   `checkClientOk` has `clientDialsDirect` (no proxy and no TLS).
3. **Raw net code** that holds `ccDialOk a`, or `grpcAddrAt a Svc` through `grpcAddrAt_dialOk`: the protocols are existential there, and
   the one thing known of them is `grpcCliPI_preface`, so it can write only a prefix of the preface. `net.Dial` uses no proxy.
4. **A bridge** (`third_party/bridge`) copies what its own client writes; that client is a grpc connection, or raw net code
   (point 3), which writes a prefix of the preface.
5. **net/http's clients**, for which this law rests on their own specs: a client whose proxy is `a` would write `GET http://…` or
   `CONNECT` to `a`, and one sent to `a` itself `GET /…`. Each spec or axiom that sends a request asks for `httpProtoAt` of the address,
   or for its two parts (its protocol is HTTP, and this process uses no proxy for it), itself or inside a server's predicates. That excludes both.
   (The contract `promoteHTTPOk` does not ask for it; nothing supplies that contract.)
   A new spec that sends an HTTP request must take `httpProtoAt`, and one that makes a gRPC connection `grpcDialDirect`.
So it rests on two things: `Fs.EnvIs` in `http.noProxyEnv` (the environment is there and names no proxy; it cannot be had for free), and
`httpProtoAt`, or its parts, in every spec that sends an HTTP request, the prober's included (`rafthttp.addPeerToProber`).
The environment: `noProxyEnv` speaks of the initial one; `os.Setenv`, `Unsetenv` and `Clearenv` have neither model nor spec.
It is true of the intended reading `grpcCliP Svc` (`grpcCliP_first`, `InvGrpcCallLib.lean`), which also meets
`grpcCliPI_preface` (`grpcCliP_preface`), so the two laws are consistent. -/
axiom grpcCliPI_first (Svc : GrpcSvc GF) (cn : Nat) (W : List w8) :
    grpcCliPI Svc cn W ⊢ ⌜W <+: clientPrefaceBytes ∨ clientPrefaceBytes <+: W⌝
```

### `grpcConnCore` (`InvDial.lean`)

It ended with `isPkgInit … pkg_id.google_golang_org.grpc)`. It now ends with `isPkgInit … pkg_id.google_golang_org.grpc ∗ grpcConnDirect d pt)`,
where `d` is the connection's `dopts` and `pt` its `parsedTarget`. New definitions:

```lean
def grpcConnDirect (d : dialOptions) (pt : Target) : IProp GF :=
  iprop(⌜d.useProxy' = false⌝ ∨ ⌜netAddrLit (targetEndpoint pt) = true⌝ ∨ http.noProxyEnv (hG := hG))

def dialLoopback (target : GoString) : Prop :=
  ∃ a : GoString, netAddrLit a = true ∧
    (target = a ∨ ∃ s h : GoString, grpcSchemeOk s ∧ (∀ b ∈ h, grpcHostByteOk b) ∧
      target = s ++ go!"://" ++ h ++ go!"/" ++ a)

def grpcDialDirect (ds : List GrpcDialOpt) (target : GoString) : IProp GF :=
  iprop(⌜GrpcDialOpt.noProxy ∈ ds⌝ ∨ ⌜dialLoopback target⌝ ∨ http.noProxyEnv (hG := hG))
```

`targetEndpoint` is unchanged, only moved up. `noProxyEnv` moved from `Proof/net/http/Boundary.lean` to `ProxyEnv.lean`. Its text is `p2-su-envis`'s (`EnvIs` for `EnvAll`):

```lean
def proxyEnvKeys : List GoString :=
  [go!"HTTP_PROXY", go!"http_proxy", go!"HTTPS_PROXY", go!"https_proxy"]

def noProxyEnv : IProp GF :=
  iprop(⌜Fs.EnvIs (L := hG.goose_localGS) (fun e => ∀ k ∈ proxyEnvKeys, e k = go!"")⌝)
```

### The specs of the three constructors (proved, not axioms)

| spec | old end of the precondition | new end |
|---|---|---|
| `grpc.NewClient.spec` | `[∗list] pc ∈ credsOfDial ds, perRPCCredsOk pc Ok Q` | `([∗list] …) ∗ grpcDialDirect ds target` |
| `grpc.DialContext.spec` | `ccDialOk target` | `ccDialOk target ∗ grpcDialDirect ds target` |
| `grpc.Dial.spec` | `ccDialOk target` | `ccDialOk target ∗ grpcDialDirect ds target` |

They are proved over the grpc model. The model reads no proxy variable, so the proof only carries the fact. `initParsedTargetAndResolverBuilder.spec` now also says
that the parsed target is `url.Parse`'s of the target. That was needed to carry a loopback target over.

### clientv3 (proved)

`clientCfgOk`: `(∃ n, noProxyOptsAt cfg.DialOptions' n)` became `(∃ n, noProxyOptsAt cfg.DialOptions' n ∗ clientDirect n eps)`. `Client.dial` and
`dialWithBalancer` gained `clientDirect n eps`; `Client.Dial` and `maintenanceEndpoint` gained `clientDirect n [ep]`.

```lean
def clientDirect (n : Nat) (eps : List GoString) : IProp GF :=
  iprop(⌜0 < n⌝ ∨ ⌜∃ ep, eps.head? = some ep ∧ netAddrLit ep = true⌝ ∨ http.noProxyEnv (hG := hG))
```

### k8s's `CheckClient`

`CheckClient` runs `Status` on each endpoint. Each call makes a new gRPC connection through `Client.Dial`. The axiom's premise `checkClientOk` said nothing of a proxy or of TLS.
It gains, for its client `c'`, `EtcdGrove.clientDialsDirect c'` as its last conjunct:

```lean
def clientDialsDirect (cl : Loc) : IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.client.v3.Config) (esl : GoSlice) (eps : List GoString) (n : Nat),
    clientF cl go!"cfg" ↦□ cfg ∗ noProxyOptsAt cfg.DialOptions' n ∗
    clientF cl go!"endpoints" ↦□ esl ∗ esl ↦*□ eps ∗
    clientF cl go!"creds" ↦□ GoInterface.nil ∗ ⌜plainEndpoints eps⌝ ∗
    ⌜0 < n ∨ (∃ ep, eps.head? = some ep ∧ netAddrLit ep = true) ∨ http.NoProxyEnv (hG := hG)⌝)
```

The `creds` and `plainEndpoints` conjuncts are R1: with TLS the first bytes are a ClientHello, not the preface. `clientCfgOk` already asks for both.
`http.NoProxyEnv` is `noProxyEnv`'s fact as a `Prop`. `clientv3.New`'s client supplies it (`clientCheckFields` has it as a new conjunct). Nothing else makes a `checkClientOk`.
The axiom is stated for any `hlc`, so `grpcDialOptIs`, `dialOptsAt` and `noProxyOptsAt` are now too. At `HasLC.hasLC`, the only place they were used, they say the same.

### QuePaxa

```diff
diff --git a/examples/dsverify/quepaxa/examples/quepaxanet/quepaxanet.go b/examples/dsverify/quepaxa/examples/quepaxanet/quepaxanet.go
index c839e4f54e0..d17dd8e17be 100644
--- a/examples/dsverify/quepaxa/examples/quepaxanet/quepaxanet.go
+++ b/examples/dsverify/quepaxa/examples/quepaxanet/quepaxanet.go
@@ -21,7 +21,9 @@
 //     operations are unknown);
 //   - server i's machine, 0 <= i < len(d.Servers) (Server): it waits for the configuration, then
 //     runs QuePaxa replica i+1 (its proxy, its recorder served over gRPC, its proposers), as
-//     replica/main.go runs it. Every server is a replica.
+//     replica/main.go runs it. Every server is a replica. Before anything else it returns if its
+//     environment names an HTTP proxy (proxyEnvSet): grpc-go would send the replica's dials to the
+//     proxy. The other two programs make no gRPC connection and do not look.
 //
 // The workload. Client c's j-th operation (Gen) is a put (j even) and then a get (j odd) of the
 // same key, one of NKeys keys of KeyLen bytes; a put's value "v<c>-<j>" names its client, so two
@@ -48,6 +50,7 @@ import (
 	"log"
 	"math/rand"
 	"net"
+	"os"
 	"strings"
 	"sync"
 	"time"
@@ -609,10 +612,26 @@ func Client(d Deployment, c uint64) {
 	runClient(d, c, false)
 }
 
+// proxyEnvSet says whether the environment names an HTTP proxy: HTTP_PROXY, http_proxy, HTTPS_PROXY
+// or https_proxy nonempty (examples/etcd/dist/server's proxyEnvSet, copied: it is not exported, and
+// is in a module this one does not require). grpc-go asks net/http's ProxyFromEnvironment for the
+// proxy of an https URL, so it reads the last two; NO_PROXY only ever turns a proxy off.
+func proxyEnvSet() bool {
+	return os.Getenv("HTTP_PROXY") != "" || os.Getenv("http_proxy") != "" ||
+		os.Getenv("HTTPS_PROXY") != "" || os.Getenv("https_proxy") != ""
+}
+
 // Server is the program of the machine of d's server i (0 <= i < len(d.Servers)): it returns at
-// once if d is not well formed (WellFormed) or i is not a server's index; otherwise it waits for
-// the configuration, then runs QuePaxa replica i+1 (runReplica). It never returns then.
+// once if the environment names a proxy (proxyEnvSet), d is not well formed (WellFormed) or i is not
+// a server's index; otherwise it waits for the configuration, then runs QuePaxa replica i+1
+// (runReplica). It never returns then.
 func Server(d Deployment, i uint64) {
+	// No proxy: QuePaxa dials the other replicas' recorders with grpc.Dial and no WithNoProxy
+	// (replica/src/server.go), and behind a proxy those connections would go to the proxy, starting
+	// with a CONNECT. Nothing in the process sets these variables.
+	if proxyEnvSet() {
+		return
+	}
 	if !WellFormed(d) || uint64(len(d.Servers)) <= i {
 		return
 	}
```

`quepaxa_robust.spec`: the Lean text is unchanged. Its header says that a server whose environment sets a proxy variable returns at once.

## Where the condition stands, and why

| | in `Invoke` and `NewStream` | in the connection (chosen) |
|---|---|---|
| axiom texts changed | 2 | 0 (their meaning changes through `grpcConnCore`) |
| axiom rows moved | 2 | 2 |
| a connection that dials before any call (`Dial`, idle exit, reconnection) | not covered, so the law is false | covered |

## The users

"No Go change" holds for all but QuePaxa. No top-level statement gained a hypothesis.

| user | how it connects | what it supplies |
|---|---|---|
| all programs on `etcdstart.NewClient(s)`: putget, putgetN, putget3, lease, leaseN, leaseexpiry, watch, compactwatch, compacted, partition, txnlin, cache, k8s compactor, dist putget, putgetk, readproxy | `examples/lib/etcdstart/common.go:245` | `WithNoProxy()` |
| dist's user clients and kube client | `examples/etcd/dist/client/auth.go:29`, `kube.go:42` | `WithNoProxy()` |
| k8s dist's store | `examples/k8s/dist/store.go:58` | `WithNoProxy()` |
| auth, auth3, authN, authlease | `newUserClient`, no option | loopback addresses, fixed in the Go code |
| k8s etcd3 (`k8s_robust_single_process`) | `k8setcd3.go:1899`, `:1988`, no option | loopback addresses |
| grpcdriver | `grpcdriver.go:401`, `passthrough:///127.0.0.1:7301` | loopback |
| etcdutl's snapshot, through `examples/etcd/dist/backup` | `backup.go:27`, no option | the start state's empty environment |
| QuePaxa | `replica/src/server.go:116`, `grpc.Dial`, no option | the driver's check of the environment |
| clientv3 `New`, `Dial`, `dial`, `dialWithBalancer`, `kubernetes.New`, `snapshot.SaveWithVersion`, `NewMaintenance` | pass the caller's options on | `clientDirect`, from the caller |
| KvRaft, RaftWitness, RaftNoAx, RaftTla and the other parts; etcd's restart programs | no gRPC client | nothing |

Four intermediate specs of auth, auth3, authN and authlease now ask that the member's address is a loopback literal, and `backup/RunLinked`'s
theorem that the environment is empty. Their callers prove it. Later, embed's gRPC gateway (`server/embed/etcd.go:834`) dials its own port without `WithNoProxy()`. It will need a loopback address or an empty environment.

## Every way to write on a connection to a gRPC address

| way | what it writes first | checked by |
|---|---|---|
| `Invoke`, `NewStream` | the preface | grpc-go's source; the connection is direct by `grpcConnCore` |
| the dial at once, reconnection, idle exit (`dialAddr`, proved over the model) | the preface | the proof needs `grpcConnCore`, so the condition |
| a new address from the resolver, `SetEndpoints` | the preface | source: the proxy is decided once per resolver, from the target (`resolver_wrapper.go:89`, `delegatingresolver`). A loopback first endpoint covers the later ones |
| raw code with `ccDialOk` or `grpcAddrAt` (`net.Dial`) | a prefix of the preface | its protocol is existential; the only law it has is `grpcCliPI_preface` |
| `bridge.New` | what its own gRPC client wrote | reading its spec |
| a custom dialer or other credentials | none exist | `connDialFactsOk` in `grpcConnCore` excludes them |
| `os.Setenv` after the start | not possible | the environment's setters have no model and no spec (grep) |
| a proof where the file extension is not registered, or registered at another interpretation | not possible | `noProxyEnv` is false there since `p2-su-envis`. I had missed the second case; the review found it |
| k8s's `CheckClient` | the preface | its premise, `clientDialsDirect` |
| an HTTP client, directly or through a proxy that is a gRPC address | `GET …` or `CONNECT` | excluded by `httpProtoAt` in the HTTP specs, now the prober's too (the audit of `p2-su-httpproxy`, not mine) |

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

I ran the servelis proxy tests and `p2-su-httpproxy`'s prober tests on the merged tree. They pass. QuePaxa's ran on `ae5802da320` and passed. `TestServerProxyRefused`: with any of the four variables set, a QuePaxa server returns and does not listen.

## Rows

`etc/tcb-report.py --check`, against the baseline. "Before" is the branch this one is based on (`4fe3bbf0671`). Before: 78 rows (74 changed meanings, 2 new, 2 gone). After: 78, the same names.
16 of them moved again. Against my last run (`5dfe8d6b518`) only two moved: `rafthttp.addPeerToProber.implOk` and `CheckClient.implOk`.
`p2-su-envis` came in by the merge `1f08fc91e0f`.

| row | baseline | before | after | moved by |
|---|---|---|---|---|
| `grpc.ClientConn.Invoke.wp_proof` | 17541209895740511848 | 2186926864791407425 | 1533496847616730400 | `d2532278bcd`, the condition; its value also has `EnvIs` (`1f08fc91e0f`) |
| `grpc.ClientConn.NewStream.wp_proof` | 6539289316462539267 | 10082655733120938858 | 10147639516582558891 | the same |
| `grpc.WithKeepaliveParams.wp_proof` | 1286529530176857351 | 15986431012191971910 | 13850051599464997161 | `55cd0c924e3`: `grpcDialOptIs` is now for any `hlc`; the same meaning |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 17001767069825181003 | 9351398834262907490 | 13552619601883414013 | `55cd0c924e3` (no proxy) and `375218d9c80` (no TLS): its new premise |
| `rafthttp.addPeerToProber.implOk` | 7752045336628765954 | 17258960719636524469 | 13906207449234758018 | `765d05e69d8`, the merge of `p2-su-httpproxy`; its value also has `EnvIs` |
| `EtcdServer.leaseTimeToLive.implOk` | 193657149625632810 | 4262022435015732805 | 331919639264379734 | `p2-su-envis` |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 12843284939884407678 | 16714889001306404017 | 1192025925747997334 | `p2-su-envis` |
| `EtcdServer.monitorClusterVersions.implOk` | 6337268026997700240 | 13749473765267396275 | 6695629600463359570 | `p2-su-envis` |
| `EtcdServer.monitorStorageVersion.implOk` | 474350377116055540 | 17347156434567291127 | 13741624268197566968 | `p2-su-envis` |
| `bootstrap.wp_proofOne` | 6815657082660583030 | 17134858073571366177 | 7333384804260484554 | `p2-su-envis` |
| `bootstrap.wp_proofRestart` | 10609099238804917318 | 5259617946159466993 | 7890233400922281494 | `p2-su-envis` |
| `bootstrap.wp_proofUnserved` | 13224778851197382811 | 1853505080449573156 | 15850345990441526815 | `p2-su-envis` |
| `bootstrap.wp_proof_dist` | 5055480188505615090 | 15497973840294388829 | 14554292755515372610 | `p2-su-envis` |
| `http.ClientGet_implOk` | 5814865844614668936 | 4360998116850518319 | 11634283977828332910 | `p2-su-envis` |
| `leasehttp.ClientDo.implOk` | 13607510879857225727 | 12127931369540759692 | 10912037924280486437 | `p2-su-envis` |
| `transport.NewTimeoutTransport.implOk` | 11137816158578094010 | 3028626707876975371 | 5308514906018197954 | `p2-su-envis` |

- New rows: none. **`grpcCliPI_first` has no row**, because no result uses it yet. It will appear when the HTTP side of `serve` is proved.
- **The prober's value is not the one in `p2-su-httpproxy`'s request** (`15307083030191304039`). That run had the old `noProxyEnv`. The new premise contains it, so with `p2-su-envis`
  the value is `13906207449234758018`. Twelve axioms of the other two branches now reach `EnvIs`, not eleven. The baseline must get this value once both have landed.
- The other rows did not move. No `sorry`. The full lists are `base/m.base.rows` and `base/m.new3.rows`; the comparison is `base/cmp.base3.txt`.
- If both commits on `CheckClient` are dropped, its row and that of `WithKeepaliveParams` go back to "before". If only `375218d9c80` is, `CheckClient`'s value is `8154277567469861148`.
- No baseline was updated.

## Closure of the top-level statements

| statement | constants before | after | changed |
|---|---|---|---|
| `etcd_robust` | 53977 | 53977 | none |
| `etcd_robust_nocrash` | 53977 | 53977 | none |
| `k8s_robust` | 61342 | 61342 | none |
| `quepaxa_robust` | 22487 | 22489 | new: `proxyEnvSet`, its body. Changed: `Server`'s body, the package's `initialize'`, the package's assumptions |

## The composition

`exp_httpSide` (`HTTP1()`, `Match`, `go srv.Serve(httpl)` on a gRPC port) with the law from the axiom builds: `exp_httpSide_ax` in `Exp.lean`. It rests on
`grpcCliPI_first` and `ServerServe_noConn_implOk`, and still takes `cmux.HTTP1.spec`, which has no proof.

## Attack

- **The pair with `grpcCliPI_preface` is consistent.** `pair_intended`: `grpcCliP`, the protocol the opaque stands for, meets both laws. `pair_simple`: so does
  "`W` is a prefix of the preface or starts with it", in every world. Both use no axiom of ours. So no contradiction follows from the two laws alone.
- **No cross-world attack.** The law speaks of no heap cell, so it cannot be moved to another heap to give a contradiction.
- **What it excludes.** `no_connect`: from the law, bytes that start with anything but `P` are impossible. `CONNECT` and `GET` are such bytes. So a proved way to
  send them to a gRPC address would refute it. I looked for one in every row of the table above. The prober was the only one, and its axiom now excludes it.
- **With `ServerServe_noConn_implOk`.** The law only helps to prove its premise, that the listener gives no connection. That is true in Go when every client is
  direct (the reviewer's connections, my tests). With a proxied client it is false (`TestProxyCrash`), and the condition now excludes that client.
- **Without the condition the law is false in Go**: `TestProxyCrash`, `TestProxyIsOtherPort`.
- No counterexample program was found. I wrote no Lean refutation of the law with the prober's old axiom. That conflict was by reading.

## Checked, and only read

- Checked by Lean: every proof, the composition, the consistency of the pair. Checked by Go: the tests named above.
- By reading only: grpc-go's write order; that `delegatingresolver` decides once; the user table's "no gRPC client" row; the HTTP side.
- I did not rerun the reviewer's 1885 connections. That TLS starts with a ClientHello is by reading too.

## What could go wrong

- A new way to make a `ClientConn`, a new dial option with a descriptor, or a new HTTP client axiom without `httpProtoAt` can make the law false.
- The grpc model reads no proxy variable. If someone drops `grpcConnDirect`, no proof over the model will notice.
- The law assumes a closed world: nobody outside the deployment connects to the port. The net extension assumes this already.
- A server started with a proxy variable is outside QuePaxa's theorem from now on.

## Gates

`etc/gates.sh` on `375218d9c80`: **it fails**. The build passes (85857 jobs).

| failing check | cause |
|---|---|
| trust base, collections | the rows above; the base branch has the same names |
| pin | six findings on `*net.TCPConn` in `Serve`'s axioms. The branch `p2-su-httpproxy`, off the same base, has the same six |
| **model-param** | **new, from the law** |

`model-param` wants a registry premise for every message model an axiom binds. The law takes any service table `Svc`, so it binds them, but it reads no entry.
`grpcCliPI_preface` has the same shape and passes by six approved exceptions. The law needs the same six:

```
pair Perennial.EtcdGrove.grpcCliPI_first Perennial.EtcdGrove.grpc.ClientConn.Invoke.wp_proof Perennial.EtcdGrove.grpcReqModelOf Svc?.unary.e.Wq : grpcCliPI_first reads no entry (a fact of bytes, the preface); as grpcCliPI_preface's
pair Perennial.EtcdGrove.grpcCliPI_first Perennial.EtcdGrove.grpc.ClientConn.Invoke.wp_proof Perennial.EtcdGrove.grpcRepModelOf Svc?.unary.e.Wp : grpcCliPI_first reads no entry (a fact of bytes, the preface); as grpcCliPI_preface's
pair Perennial.EtcdGrove.grpcCliPI_first Perennial.EtcdGrove.grpc.ClientConn.NewStream.wp_proof Perennial.EtcdGrove.streamReqModelOf Svc?.stream.e.Wq : grpcCliPI_first reads no entry (a fact of bytes, the preface); as grpcCliPI_preface's
pair Perennial.EtcdGrove.grpcCliPI_first Perennial.EtcdGrove.grpc.ClientConn.NewStream.wp_proof Perennial.EtcdGrove.streamRepModelOf Svc?.stream.e.Wp : grpcCliPI_first reads no entry (a fact of bytes, the preface); as grpcCliPI_preface's
pair Perennial.EtcdGrove.grpcCliPI_first Perennial.EtcdGrove.grpc.ClientConn.NewStream.wp_proof Perennial.EtcdGrove.streamReqModelOf Svc?.streamEnd.e.Wq : grpcCliPI_first reads no entry (a fact of bytes, the preface); as grpcCliPI_preface's
pair Perennial.EtcdGrove.grpcCliPI_first Perennial.EtcdGrove.grpc.ClientConn.NewStream.wp_proof Perennial.EtcdGrove.streamRepModelOf Svc?.streamEnd.e.Wp : grpcCliPI_first reads no entry (a fact of bytes, the preface); as grpcCliPI_preface's
```

I tested them on a scratch copy of the list, on this head. With all six the check passes. Without any one of them it fails. The file in the branch is unchanged. All other checks pass.

