# Option 3: the direct-only mark. The approved form has a hole; here is a repair

Nothing here is built. No Lean is written. Line numbers are of `p2-su-preface/2026-12-24`.

## 0. The answer first

**A mark on the address, with a condition on the clients of that address, is not enough.**

- Let B be direct-only, and let A be some other gRPC address.
- A client dials A. It has no `WithNoProxy`. Its process has `HTTPS_PROXY=http://B`.
- It writes `CONNECT` on B. It never needed B's mark, because its target is A.
- So the law is false of B in the real run, and no client of B is at fault.

I ran this in Go (`TestProxyIsOtherPort`, `examples/stdlib/servelis/proxyother_test.go`, commit `2e08a3f794a`, log `gotest-other.log`).
B's HTTP handler gets `CONNECT`, behind cmux and without cmux. A gets no connection.

**No text about B or its clients can exclude this.** The unmarked client must promise something. So "QuePaxa needs nothing" cannot hold
together with a condition that is stated and not prose.

**The repair: mark the deployment, not the address.** One ghost choice per execution: "every gRPC client here is direct", or "some may
use a proxy". The law needs the first. Each client shows it is direct, or that the second was chosen. QuePaxa chooses the second.

### The same gap exists today

- Our model of grpc (`models/grpc`) never reads a proxy variable. It always dials the target itself.
- `http.namesOnlyReq` (`Proof/net/http/Boundary.lean:241`) makes every HTTP address admit `POST`, `GET` and `PRI`. It does not admit `CONNECT`.
- So take a program with an HTTP server at B whose handler panics on `CONNECT`, and a gRPC client of A. By reading, its safety is provable today.
  In Go, with `HTTPS_PROXY=http://B`, the handler gets `CONNECT`. The Go half is run. The Lean half is not built.
- No premise excludes it: `NewClient`, `Dial`, `Invoke` and `NewStream` say nothing about a proxy.
- I found no closed theorem that this breaks. The programs with an HTTP server have direct clients (section 4). QuePaxa has no HTTP server.
  Its own TCP ports can get a `CONNECT`: by reading, the proxy port then retries a dial forever, and I saw no panic. I did not run that.

## 1. Designs compared

| design | trusted text | proxy at another served port | QuePaxa |
|---|---|---|---|
| (a) mark in the address's protocol (the approved reading) | `Invoke`, `NewStream` get a condition per address; `Server.Serve` and `bridge.New` get a second kind of address; the law | **not covered** | word for word |
| (b) a persistent fact `direct a` beside the protocol | the law, and a condition per address in `Invoke`, `NewStream` | **not covered** | word for word |
| (c) condition in `grpcConnCore` for every client, no mark | `grpcConnCore`, the law | covered | needs a Go change or a premise: ruled out |
| **(d) one choice per deployment. Recommended** | `grpcConnCore`, the law | covered | Go and statement unchanged; its start and its one `Dial` change |
| (e) design (a), with the hole written down as a known limit | as (a) | prose only | word for word |

(d) also has less trusted text than (a): `grpcAddrAt`, `Server.Serve` and `bridge.New` keep their text.

**How it reaches the server.** The server's proof holds `netDirectOnly`, a persistent global fact set at the start. With it the law
applies to every gRPC address. It does not need to know who its clients are: any client anywhere had to be direct.

## 2. Exact texts for (d)

### 2.1 The choice: `GooseLang/Ext/Net/Ghost.lean` (proved, not trusted)

`NetGS`, line 133. One new field at the end:
```lean
  /-- Whether the deployment's gRPC clients all dial directly (`netDirectOnly`), chosen once. -/
  γproxy : GName
```
After `netLisTok` (line 247), new:
```lean
/-- The choice is not made yet (exclusive). -/
def netProxyFree (hG : NetGS GF) : IProp GF :=
  letI := hG.allG; dghostVar hG.γproxy (.own 1) (none : Option Bool)
/-- Every gRPC client of this execution, on every machine, dials directly (persistent). -/
def netDirectOnly (hG : NetGS GF) : IProp GF :=
  letI := hG.allG; dghostVar hG.γproxy .discard (some true)
/-- Some gRPC client may dial through a proxy (persistent). -/
def netMayProxy (hG : NetGS GF) : IProp GF :=
  letI := hG.allG; dghostVar hG.γproxy .discard (some false)

theorem netProxy_direct (hG : NetGS GF) : netProxyFree hG ⊢ |==> netDirectOnly hG
theorem netProxy_may (hG : NetGS GF) : netProxyFree hG ⊢ |==> netMayProxy hG
theorem netProxy_excl (hG : NetGS GF) : netDirectOnly hG ∗ netMayProxy hG ⊢ False
```
`netStart`, line 373. Old:
```lean
  iprop(([∗map] a ↦ S ∈ pendInit, netPend hG a S) ∗
    [∗map] a ↦ _u ∈ addrSpace (), netLisTok hG a)
```
New:
```lean
  iprop(([∗map] a ↦ S ∈ pendInit, netPend hG a S) ∗
    ([∗map] a ↦ _u ∈ addrSpace (), netLisTok hG a) ∗ netProxyFree hG)
```
`net_global_init` (line 384) allocates it.

Why it must be here: `NetGS` is one per execution. `NetProtoGS` and `NetSlotGS` are not, since anyone may allocate them again. A choice kept
there could be made both ways in one run.

### 2.2 The connection: `Proof/google_golang_org/grpc/InvDial.lean`

New, before `grpcConnCore`:
```lean
/-- The connection with options `d` and target `pt` never writes to a proxy, or the deployment allows one. -/
def grpcConnDirect (d : dialOptions) (pt : Target) : IProp GF :=
  iprop(⌜d.useProxy' = false⌝ ∨ ⌜netAddrLit (targetEndpoint pt) = true⌝ ∨ http.noProxyEnv (hG := hG) ∨
    ∃ (_ : HasExt Net.netExt), Net.netMayProxy (Net.NG (Gg := hG.goose_globalGS)))
```
`grpcConnCore`, line 920. Its last line. Old:
```lean
    connCtxOk ctx cancel ∗ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc)
```
New:
```lean
    connCtxOk ctx cancel ∗ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcConnDirect d pt)
```
`targetEndpoint` moves above it. `proxyEnvKeys` and `noProxyEnv` move from `Proof/net/http/Boundary.lean:350-360` to a small module both can
import, names and text unchanged.

### 2.3 The law: `Proof/google_golang_org/grpc/InvGrpcDialOk.lean`, one new axiom
```lean
axiom grpcCliPI_first [HasExt netExt] (Svc : GrpcSvc GF) (cn : Nat) (W : List w8) :
    netDirectOnly (NG (Gg := Gg)) ∗ grpcCliPI Svc cn W ⊢
      ⌜W <+: clientPrefaceBytes ∨ clientPrefaceBytes <+: W⌝
```

### 2.4 Making a connection (all proved specs, not axioms)

New in `InvDial.lean`. The endpoint is what follows the third slash, or the whole target when `Dial` adds the scheme:
```lean
def dialLoopback (target : GoString) : Prop :=
  ∃ a, netAddrLit a = true ∧ (target = a ∨ ∃ s h, grpcSchemeOk s ∧ (∀ b ∈ h, grpcHostByteOk b) ∧
    target = s ++ go!"://" ++ h ++ go!"/" ++ a)
def grpcDialDirect (ds : List GrpcDialOpt) (target : GoString) : IProp GF :=
  iprop(⌜.noProxy ∈ ds⌝ ∨ ⌜dialLoopback target⌝ ∨ http.noProxyEnv (hG := hG) ∨
    ∃ (_ : HasExt Net.netExt), Net.netMayProxy (Net.NG (Gg := hG.goose_globalGS)))
```
| spec | change to the precondition |
|---|---|
| `grpc.NewClient.spec` | `… ∗ [∗list] pc ∈ credsOfDial ds, perRPCCredsOk pc Ok Q` gains `∗ grpcDialDirect ds target` |
| `grpc.DialContext.spec`, `grpc.Dial.spec` | `… ∗ ccDialOk target` gains `∗ grpcDialDirect ds target` |
| `clientCfgOk` (`InvClientNew.lean:304`) | gains `clientDirect cfg eps`, below |
| `Client.dial`, `Client.dialWithBalancer`, `Client.Dial` | `noProxyOptsAt cfg.DialOptions' n` gains `∗ clientDirect cfg eps` (`[ep]` for `Dial`) |

```lean
def clientDirect (cfg : Config) (eps : List GoString) : IProp GF :=
  iprop((∃ n, ⌜0 < n⌝ ∗ noProxyOptsAt cfg.DialOptions' n) ∨ ⌜∃ ep, eps.head? = some ep ∧ netAddrLit ep = true⌝ ∨
    http.noProxyEnv (hG := hG) ∨ ∃ (_ : HasExt Net.netExt), Net.netMayProxy (Net.NG (Gg := hG.goose_globalGS)))
```

### 2.5 What stays word for word

- The text of the axioms `Invoke`, `NewStream`, `Server.Serve`, `bridge.New`, `grpcCliPI_preface`. `Invoke` and `NewStream` change in meaning,
  through `grpcConnCore`.
- `grpcCliPI`, `grpcAddrAt`, `grpcLisAt`, every registration predicate, `ccDialOk`, `grpcServeTok`.
- All Go code, all specs of functions that take a finished connection or client.

## 3. The condition on a client

It is taken when the connection is made, because `Dial` connects at once. All later dials belong to that `ClientConn`.

| alternative | why it is true | how it is stated |
|---|---|---|
| `WithNoProxy()` | the delegating resolver is not used (`resolver_wrapper.go:89`) | `.noProxy ∈ ds`, giving `d.useProxy' = false` |
| loopback literal | Go never proxies one (`httpproxy/proxy.go:178-188`). grpc asks about the target's endpoint only | `netAddrLit` of the endpoint |
| no proxy variable | `ProxyFromEnvironment` returns none | `http.noProxyEnv` |

**Initial environment.** `noProxyEnv` speaks of the environment the process started with (`Fs.EnvAll`). `os.Setenv` has no translation and no
spec (`GooseLang/Ext/Fs/Impl.lean:468`), so no verified program calls it. That covers Go's caching at first use.
`noProxyEnv` lists `HTTP_PROXY` too. grpc does not read that one, so the condition is a little stronger than needed.

**The gRPC gateway** (`server/embed/etcd.go:834`)
- It is off under today's `Args`: `--enable-grpc-gateway=false` (`/shared/tmp/ps2/realmain/realmain.go:40`). `grpcGatewayDial` then returns nil.
- If turned on, it dials `sctx.addr`, which is the host of a `--listen-client-urls` entry (`resolveURL`, `:748`).
- The deployment lets that be any valid address. So it is not a loopback literal in general.
- **Only the environment alternative applies.** A member can supply it: `MainLogger` calls `proxyEnvSet()`, and its `false` gives `noProxyEnv`.
- Two more things are missing for that call. `NewClient`'s spec covers no `dns` target, and `WithDefaultCallOptions` has no descriptor.

## 4. Users

"Chooses" says what the start does with `netProxyFree`. A program that drops it needs no change at the start.

| user | side | chooses | change in the proof |
|---|---|---|---|
| all users of `etcdstart.NewClient(s)`; dist's auth and kubernetes clients; k8s dist's store | `WithNoProxy` | nothing | `clientCfgOk` where it is built (`NewClients`, `newUserClient`, `newUserClientF`, `RunKube`, `newKubeClient`) |
| auth, auth3, authN, authlease, k8s etcd3 (`Main`, `startCluster`) | loopback | nothing | `clientCfgOk`: each address is a `netAddrLit` |
| grpcdriver | loopback | nothing | one premise at its `NewClient` |
| dist/backup (etcdutl's snapshot) | environment, from its concrete start state | nothing | carry `noProxyEnv` to `clientCfgOk` (`RunLinked.lean:135`) and through `SaveWithVersion` |
| QuePaxa | **`netMayProxy`** | **may proxy** | below |
| KvRaft, RaftWitness, the other parts, etcd's restart programs | no gRPC client | nothing | none expected |
| etcd's `main` behind cmux (later) | `WithNoProxy` clients | direct only | the only user of the law |

**QuePaxa, exactly.** The Go code and `quepaxa_robust.spec` do not change. These proofs do:
- `robust_of_distProtoLisIT` (`Net/Statement/DistBridgeExts.lean:419`) must hand over `netProxyFree`. A variant can do this, so the old one stays.
- `quepaxa_robust`, `qp_start` and `netProtos` (`Proto.lean:263`) carry `netMayProxy`. The one `Dial` (`Replica/Server.lean:199`) uses it.

Other fixes: the lemmas that open `netStart` (`Proto.lean`, three places) and the seven `Net/.../Results.lean` files.

**The three top-level statements** (`etcd_robust`, `etcd_robust_nocrash`, `k8s_robust`) keep their text and gain no hypothesis. All their clients
pass `WithNoProxy`, so nothing new is asked of the start. `Robust` speaks of the semantics, not of ghost state. Whether their closure
contains `NetGS` through an instance is **not checked**; `Closure.lean` must be run.

## 5. The questions about unmarked connections

These are answers by reading, for design (d). "Direct" means the condition of 2.2, without `netMayProxy`.

| question | answer |
|---|---|
| several addresses, balancer, `pick_first`, address changed later | grpc decides once per resolver, from the target's endpoint. If direct, every address is dialed directly. The mark covers all addresses, so mixing does not matter |
| `passthrough` or `dns` scheme | the same decision. `dns` targets have no spec |
| clientv3's several endpoints, `SetEndpoints`, `Sync` | the target is fixed at the first endpoint. Later endpoints go through the same resolver, so a loopback first endpoint keeps them direct |
| `bridge.New` | it copies a client's bytes. That client is direct, so the server sees a prefix or an extension of the preface |
| reconnection | the same `ClientConn`, the same options, the same single caller `clientconn.go:1526` |
| restart of a member | the choice is global ghost state. A crash replaces only the machine's local state |
| a raw program | through `ccDialOk` the protocol is hidden, so it can only write a prefix of the preface. The law holds. `net.Dial` uses no proxy |
| a connection made before the mark | it holds the condition already. If it relied on `netMayProxy`, the choice was made and `netDirectOnly` is impossible |
| `dialAddr`'s model | it rests on `grpcConnCore`, so it has the condition. It writes the preface first |
| the gateway | section 3 |
| **a proxy that is another served port** | **covered by (d), not by (a)** |
| a net/http client whose proxy is the served port | `httpProtoAt` contains `proxyOk`, which excludes it (`Preds.lean:88`). I did not check every HTTP client spec |

## 6. Rows expected, and what could go wrong

- New row: `grpcCliPI_first`. Moved: `Invoke`, `NewStream`. Not measured.
- **Doubt:** `NetGS` gains a field. Rows of axioms that mention the net extension's ghost state may move too, and there are many.
- **Consistency with `grpcCliPI_preface`:** `grpcCliP` meets both laws (`grpcCliP_preface`; `exp_law_intended`, built earlier, not by me).
- **Meaning of `grpcCliPI` in a may-proxy run:** real bytes may be a `CONNECT` there, so the reading "what `grpcCliP` allows" is wrong in such a run.
  This is today's gap, and (d) does not close it. It only keeps the law away from it.
- **`ServerServe_noConn_implOk`:** not affected. Its premise is about accepted connections, and the law is what supplies it.
- A new way to make a `ClientConn`, or a new dial option such as a dialer, must keep `grpcConnDirect`.

## 7. Decision needed

1. **(d), recommended.** It departs from the approval in two ways: the mark is on the deployment, and QuePaxa's proof changes a little.
2. (e): build the approved form and record the hole as a known limit. No closed theorem I know of is affected, but the condition is then partly prose.
