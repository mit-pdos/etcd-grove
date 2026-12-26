# Review: `grpcAddrAt_lisAddrProto` (the listening law), at `cb3c3a8eafc`

## Verdict

**Sound: no counterexample found. Approve it, after the corrections in section 4.**

- The law is a theorem and adds no trust. It moves **no trust row** (measured, section 5).
- Its one real effect is on condition 4: a raw program that accepts at a gRPC address may now rely on the axiom `grpcCliPI_first`. That axiom's claim held in every way of writing to such an address that I found.
- The request is accurate, but it understates two things: attack C of the earlier review loses its conclusion, and more comments go stale than the three it lists.
- A narrower law exists and is proved here (section 3). I do not recommend it: it exposes the names to fewer programs, but costs changes in shared definitions and buys no soundness.

## 1. Condition 4: is "what it read agrees with the preface" always true?

"Agrees" means: the bytes read so far are a prefix of the 24-byte preface, or start with it. The claim is about everybody who can write to an address `a` with `grpcAddrAt a Svc`. A write needs `addrProto a P _` and a proof of `P cn (bytes so far ++ new)`.

| Writer | Outcome |
|---|---|
| grpc client (`Invoke`, `NewStream`, the eager dial, reconnections) | True. grpc-go v1.84.0 writes `clientPreface` before anything else on a new connection (`http2_client.go`, `NewHTTP2Client`). Credentials that write first (TLS) have no spec with a gRPC address. |
| grpc client behind a proxy | Excluded: every constructor takes `grpcDialDirect`. In `delegatingresolver.New` the proxy is chosen once, from the target. If there is none, the target's own resolver is used, so a loopback target dials all its addresses directly. `proxyEnvKeys` has the four variables Go reads. |
| `clientv3`, k8s `CheckClient` | True: `Client.dial` goes through `NewClient`; `checkClientOk` has `clientDialsDirect`. |
| Raw dialer | True: the only law that lets it write is `grpcCliPI_preface`, so it writes a prefix of the preface. `AwaitAccept`, the raw dialer of the etcd-dist clients, writes nothing. The other examples' raw dialers use addresses with their own protocols. |
| HTTP client sent to `a` | Excluded: it needs `httpProtoAt a` (or `httpProtoAtG a`). An address is set once (check 3), and nothing equates `httpCliP` with `grpcCliPI`. |
| HTTP client **redirected** to `a` (a verified handler answers 3xx with `Location: http://a/`) | **The best attack, not considered in the request. It fails.** No sender with a spec follows a redirect: `leasehttp`'s two clients, `HashByRev`'s and the four of `cluster_util.go` return `ErrUseLastResponse`; `healthGet` and the prober call `RoundTrip`. **This must stay so:** a future spec of an `http.Client` with the default `CheckRedirect` could make `grpcCliPI_first` false. etcd has one such client, in `etcdmain/grpc_proxy.go:630` (`etcd grpc-proxy`); it has no spec today. (Added later: `notes/axiom-review/http-reqat-no-query.md` already lists the senders and forbids following redirects, for another reason: a followed redirect can carry a query.) |
| `promoteHTTPOk` | It lacks `httpProtoAt`, but nothing supplies it (already said in the axiom's docstring). |
| `third_party/bridge` | True. It copies from the start of the stream. After `Blackhole` a copying goroutine discards the rest and returns; `Unblackhole` closes the old connections. So it never sends a later part without the start. |
| Raw forwarder between two connections | Blocked: the protocols are per connection number and no law moves them. Naming them does not change this. |
| Client on another machine | Same rules: the protocols are global, one per address. That includes `127.0.0.1:p`, which is one address for all machines. |
| A process outside the deployment (port scanner, `curl`) | Not covered: the closed-world assumption that `Invoke`'s axiom already makes. |

**How the bytes arrive.** One read or many: the reader holds `protoPrefix` of all it has read, and any split of an agreeing string agrees. Early close or reset: a shorter prefix. Empty write: `[]` is a prefix.

**Run in Go.** A raw acceptor against real grpc-go v1.84.0 and `clientv3`: reads of 1, 5, 23, 24, 25 and 4096 bytes, stopping after 0, 3, 24 or 60 bytes, then closing, with the client's reconnections. All first bytes agreed (`-race`). In the control, an `http.Get` is detected. (`listen-review/x_test.go`.)

**"At every moment."** The protocols are set before anyone can listen or dial there, and never change. A crash or restart gives new connections, with new numbers, under the same protocols.

## 2. The other attacks

| Attack | Outcome |
|---|---|
| Raw acceptor answers a grpc client | Blocked: `grpcSrvPI` has no law, so it writes nothing. The client sees an error or a hang, which `Invoke`'s axiom allows. |
| Raw acceptor checks what follows the preface (`s2-interface.md` C2') | Blocked: `grpcCliPI_first` says nothing about those bytes. |
| Raw dialer checks the server's first byte (C2) | Blocked: `grpcSrvPI` has no law. |
| Two listeners, one after the other | Allowed and harmless: the listening token is lent for one step, and both see the same protocols. |
| Another protocol at the address (HTTP server, own framing) | Blocked: `chk_set_once`, `chk_set_once_left`. |
| Accept some connections, then `grpc.Serve(l)` | Allowed and true: `Serve` serves the later ones. |
| Accept while `Serve` or cmux runs | Blocked: `lisServe` is exclusive. |
| Read from a connection, then hand it to `Serve` through one's own `net.Listener` | Blocked by the seal of `lisServe`: only the modules in `etc/import-all.txt` build it. This was not listed; **the law makes that seal matter more**, since the protocols `grpcServeTokLis` asks for can now be named by all. |
| cmux in front of `Serve`, or `http.Serve` on `Match(HTTP1())` | True: cmux replays what it read, and no agreeing bytes match `HTTP1`. |
| A server with another table | Blocked: `grpcServes` is at the address's own `Svc`. |
| Listen from a client's machine | Real `Listen` fails, and the spec allows an error. Already possible through `grpc_listen_au`. |
| Wildcard addresses | The law is only about `grpcAddrAt`. `grpcLisAt` still hides its protocols. |

## 3. Could it be narrower?

Both variants below are proved (`listen-review/Narrow.lean`).

1. **Name the protocols only when the address is set** (`grpc_addr_set_lis`): `regCtx ∗ depSlotsCtx ∗ addrUnset a ={E}=∗ grpcAddrAt a Svc ∗ lisAddrProto a …`. Holders of `grpcAddrAt` alone, such as clients, learn nothing new. It serves `etcdMain_run` only if the row travels from the deployment's start to the member. Today a member gets its address through `Addr`, whose three forms (`etcdAddrAtW`, `maintAddrAt`, `snapshotAddrAt`) hold only `grpcAddrAt`. They would have to change, or a second fact be carried beside them. I did not try it, nor measure which rows it moves.
2. **Hide the names, export what is needed** (`grpcAddrAt_lisEx`): some `P` and `Q` with `lisAddrProto a P Q`, the preface fact, and a conversion of `lisServe` to grpc's protocols. It exposes the same fact about the bytes, so condition 4 is no better, and the specs of `StartEtcd` and `serveClients` would have to be restated.

A `Serve` contract without the names would mean changing an approved trusted contract. That is worse than this law.

**Recommendation: the law as proposed.** What it exposes is true for every holder, and the setter of an address could already name the protocols (`chk_named_before`).

## 4. Corrections to make

**The quotes.** I checked all of them. They are accurate, and `grpcCliPI_first` is approved in 8069835182 as claimed. Two are cut where it matters:
- Attack C of `grpc-clipi-preface.md` goes on: "A Go check such as `if got != X { panic }` on the bytes read cannot be discharged, so no proved program panics on a false belief about the wire." **This law makes that false.** After it, such a program is safe only because `grpcCliPI_first` is true. The request says so in its own words but does not quote it. The review file needs a note, there and at attack D.
- `s2-interface.md` says of the two protocols "trusted text with no law; nothing can produce or eliminate an opaque protocol's assertion". Stale since the two laws of `grpcCliPI`.

**Comments that go stale besides the request's three:**
- `InvGrpcDialOk.lean`, `grpcAddrAt_dialOk`: also "learning nothing of the bytes" and "`grpcAddrAt` stays sealed". The reason that remains is that `grpcSrvPI` has no law.
- `InvGrpcDialOk.lean`, `grpcCliPI_first`: "PROPOSAL, not approved" (also audit row 832). Not due to this law, but the law now rests on it.
- `EtcdMainLinked.lean`, `Stage1.mainRows`: the comment "only grpc's own modules can prove that".
- `EtcdMainStartLinked.lean`, `Stage1.mainNamed`: "`grpcAddrAt` is sealed and exports no such law". The row can go there too.
- `Server__Serve.lean` and `InvGrpcRun.lean`: "no program but grpc's transport reads or writes a connection to `a` meaningfully". An acceptor now reads something, though it still writes nothing.
- `net/http/AddrNet.lean`: "opaque protocols with no law, as grpc's". Already stale.

**The use.** `ListenUse.lean` unseals `grpcAddrAt` itself (`import all`), so it does not show that the law suffices. I re-proved it **through the law**, without `import all`, on `cb3c3a8eafc`: it holds (`listen-review/ListenUse.lean`). The old file does not fit that commit, which has no `DefaultLogLevel` row.

**For later, worth one sentence in the law's docstring:** when `grpcCliPI`/`grpcSrvPI` are replaced by the defined `grpcCliP`/`grpcSrvP`, everyone will hold those by name. Their bodies are sealed today (`@[no_expose]`, `InvGrpcCallLib.lean`) and must stay so, or C1, C2 and C2' come back (finding F2 of `s2-interface.md`).

## 5. Measured

In `p2-su-hostreq` off `cb3c3a8eafc`, with the law's file and its line in `etc/api/grpc.txt`:
- **Build:** the full `lake build` passes, and `lake build --no-build` confirms it.
- **Rows:** `etc/gates.sh` compared with the same commit without the law: 88 rows differ from the baseline in both, **0 differ between the two**. The collection results are the same. The gates fail in both, on the same lines. `import-all` finds no violation.
- **Axioms printed:** the use: `propext`, `Classical.choice`, `Quot.sound`. All nine checks of `ListenChecks.lean` compile again with the axioms the request states.

The use is a scratch file, so the rows of `etcdMain_run` with the row removed are not measured. No top-level result has that row.

## 6. Not checked

- No Lean proof of a whole raw program (listen, accept, read, panic on a mismatch). I rely on `chk_reader` and on reading `Read`'s contract.
- That no proof can write more than a prefix of the preface is an argument about opaque constants, as in the request.
- The senders in section 1 come from searching the trust baseline, the specs and the examples' Go code by name. It is not a mechanical enumeration, and no gate enforces it.
- The raw dialers of the other projects (`examples/dsverify`, bbolt) I only listed; I did not read their proofs.
- The bridge and grpc-go were read, not proved. The Go test covers a loopback address without a proxy, and no idle timeout.
- The approvals quoted were read on GitHub (#102); I did not look for later comments that change them.
