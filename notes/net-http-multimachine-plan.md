# #84: multi-machine trusted specs for net/http (plan and estimate)

Read on `origin/lean` at `159e59cd9d` (2026-12-03). Nothing was built or checked in Lean. Every
"rfl"/"defeq" claim below is a prediction, and step S0 checks it first.

## 0. Summary

- **What is machine-local today.** The HTTP registry: `httpProtoAtRaw`, `httpProtoOwn`, `httpListenerAt`,
  `respWriter`, ... are `opaque`s declared under the section variable `[hG : HeapGS]`. So `httpProtoAt a P`
  on member A's `HeapGS ⟨G, L_A⟩` and on member B's `⟨G, L_B⟩` are two unrelated predicates. The 2026-11-25
  review already noted it ("its registry predicates are indexed by `hG`: inferred, unchecked",
  `notes/etcd-dist-plan.md` §17.3). `reserve` (the only producer) also needs `httpProtoFree`, and only
  `goose_adequacy_start` hands that out.
- **The fix (design G1).** Fold the HTTP protocol `P` into the net extension's per-address protocols:
  `httpProtoAtG a P := ⌜P.srvOk⌝ ∗ ∃ π, addrProto a (httpCliP P) (httpSrvP P)`, with `httpCliP`/`httpSrvP` opaque
  *functions of `P`* in place of today's constant `httpNetCliP`/`httpNetSrvP`. It is a definition over
  `GooseGlobalGS` (global), and it is set once per address by the proved `addr_set_proto` from `addrUnset a`.
  Then `reserve` becomes a theorem (`http_set_proto`), and `httpProtoFree` is no longer needed by anyone. This
  is what Net's httpdriver already does with *defined* wire protocols (`Net/Proof/net/http/ProtoDefs.lean`:
  `protoLis la P := lisProto la (httpReqP P) (httpRespP P)`). G1 is its interim, opaque form for the
  names-only boundary.
- `roundTripperOk`'s and `Serve_spec`'s texts stay unchanged. The client-side `httpProtoAt a P` becomes
  `httpProtoAtG a P ∗ proxyOk a`, where the second conjunct is process-local: `netAddrLit a ∨ noProxyEnv`.
  This keeps the HTTP-proxy exclusion sound once addresses are no longer loopback-only. With that
  definition, `pipeReg`, `netHttpOk` and every rafthttp proof keep their text.
- **What must move to global vocabulary:** the protocol *values*: `raftProto (netRh γn)` and its parts
  (`pipeReq`, `streamReq`, `snapReq`, `streamResp`, `streamSent`, `snapSReq`, `pipeDeposit`, `streamReg`,
  `streamRegInv`, `srvNet`). They are written under `hG` but appear to read only global ghost state:
  raft's `sentMsg`/`msgCredits` are already stated over `[AllG][ReceiptGS][InvGS]`, `InvNode.lean:381-512`.
  The network names `γn` must also be *one per cluster*, allocated by the start. `NewServer_dist`'s post
  `∃ γn` (one per member) cannot work: a stream reader on A registers in A's `γn.reg` while B's handler looks
  in B's.
- **The size.** Phases A+B (`NewServer_dist` and `PeerServe_dist` theorems, the gate) take about **6–9
  session-days**. A third phase is making **`NewPeerHandler_dist` a theorem**. That is *etcd* code: the
  `etcdhttp` peer mux with the lease, members, promote, hashKV, downgrade and version handlers, all names-only
  today. Proving it takes **3–6 more weeks**, or one interim decision from Upamanyu (Q1).

## 1. Inventory

### 1.1 The ghost state the boundary is stated over

- Perennial (`Perennial/GooseLang/Lifting.lean:721-761`):
  - `GooseGlobalGS` (invariants `gooseInvGS`, `gooseAllG`, prophecies, the extensions' global ghost state,
    receipts) is one value for the whole distributed run.
  - `GooseLocalGS` (heap, Go state, threads, crash token, the extensions' local ghost state) is one per
    machine and generation.
  - `HeapGS := ⟨goose_globalGS, goose_localGS⟩`.
- Distributed adequacy:
  - `goose_dist_adequacy` / `goose_dist_mixed_crash_adequacy`: Perennial's `DistAdequacy.lean:475, 852`.
  - Restated as `Robust` by `robust_of_dist_crash_adequacy` (`Net/Statement/DistCrashAdequacy.lean:166`) and
    `robust_of_distBootIL[T]` (`DistBridgeExts.lean`).
- What the distributed adequacy hands out:
  - One update at `[G : GooseGlobalGS]` from the network's start resources, every deployment address unset
    (`[∗list] a ∈ addrs, addrUnset a`, through `addrs_start`), to a share `Ps j : IProp GF` per stable machine
    and `Pc i L` per crashing machine.
  - Machine `j`'s obligation, `DistBootWpSL` (`DistBridgeExts.lean:162`): ∀ `hG` with
    `hG.goose_globalGS = G`, from `Ps j`, its local start resources, an empty package state and its thread
    token, a WP at that `hG`.
  - So every `IProp GF` built from `G` alone (ghost maps, `inv`) means the same on every machine. Anything
    built from `hG.goose_localGS` is that machine's.
  - It hands out **no `addrClaim`, no `httpProtoFree`**: those two are axioms produced only by the
    single-process `goose_adequacy_start` (`Proof/runtime/Start.lean:240`, `startRights`).
- The net extension's global ghost state (`GooseLang/Ext/Net/Proto.lean`):
  - `addrUnset a := netPend NG a ∅ ∗ addrTok a ∗ netLisTok NG a` (exclusive, `:381`).
  - `addr_set_proto : regCtx -∗ addrUnset a ={E}=∗ addrProto a P Q` (proved, `:736`).
  - `addrProto a P Q := ∃ γa, inv (addrN a) (addrInvP a γa P Q) ∗ lisTokInv a ∗ addrTok a ∗ regCtx`
    (persistent, `:400`). `addrInvP` holds `netPend NG a S`, which is unique per address, so an address's
    protocols are set at most once, whatever the registry `π`.
  - There is no `addrProto` agreement law, and none is needed (see 2.6).
  - `regCtx` is the registry `π : NetProtoGS`, made by `netProto_alloc`.
  - In the dist start the registry is the start's `[π]`.
- Existing dist facts over `G`:
  - `httpAddrAt γ id a := addrProto a (httpPeerSvc γ.cl id).1 (…).2` (`S5Interim.lean`).
  - `etcdAddrAt`, `grpcAddrAt` (S2).
  - `memberShareD` and the other shares are written at `[G : GooseGlobalGS]` (`server/MemberDefs.lean`,
    `ClusterStart.lean`). A member turns them into its `hG`-facts with `nodeBoot_of_G`, `memberBoot_of_slice`
    (`etcdstart/AllocN.lean:364`). This is the precedent G1 follows.

### 1.2 The net/http axioms and opaques (main tree, `Proof/net/http/`)

"S" = used by the single-process line (`etcd-all-single-process.txt`), "D" = in `etcd-dist.txt` today.

| name | file:line | statement (resources) | machine-local? | used by |
|---|---|---|---|---|
| `httpProtoFree a` (axiom, `IProp`) | `Proof/net/InvNet.lean:65` | exclusive right to fix `a`'s HTTP protocol; producer `goose_adequacy_start` only | global type, but **no dist producer** | `reserve`; etcdstart's alloc* (S) |
| `reserve` | `Axioms.lean:60` | `httpAddrNet a -∗ httpProtoFree a ==∗ httpProtoAt a P ∗ httpProtoOwn a P` (`P.srvOk`) | **yes** (its post is at `hG`) | `reserveAddr` → `netHttp_reserve3/L`, `alloc3Http`, `allocN(On)`, `memberStartRes_split` (S) |
| `reserveAddr` (thm) | `Axioms.lean:67` | `netAddrFree a -∗ httpProtoFree a ={E}=∗ httpProtoAt ∗ httpAddrFree ∗ httpProtoOwn` | yes | as above |
| `register` | `Axioms.lean:93` | `netListenerAt l a -∗ httpProtoOwn a P ==∗ httpListenerAt l a P` | yes; also needs `addrClaim` (inside `netListenerAt`), which the dist line lacks | etcdstart's member start (S) |
| `Serve_ok` | `Axioms.lean:103` | `Serve_spec H`: `httpListenerAt l a (H.proto a) ∗ handlerOk H a Rs h ∗ httpProcSlots × Rs` ⊢ WP `http.Serve l h` {True} | listener/handler local (correct) | members serving `RaftHandler` (S) |
| `bodyRead_ok`, `bodyStreamRead_ok`, `respWriteHeader_ok`, `RespHeader_ok`, `ReadAll_ok`, `Flush_ok`, `Error_ok`, `WithContext_ok`, `ReadAll_resp_ok`, `respReadAny_of_ok`, `ReadAll_any_ok`, `RespClose_ok`, `NewRequest_ok`, `URLString_ok`, `reqURL_ok`, `URLStringAny_ok`, `respWrite_ok`, `ReadFull_resp_ok`, `RespCloseAny_ok`, `CloseIdleConnections_ok`, `NewServeMux_ok`, `Handle_ok`, `mux_handlerOk_ok` | `Axioms.lean:107-195` | operations on one machine's request, response, body and mux objects | local, and correctly so: kept unchanged | rafthttp's proofs (S); several are already in D through leasehttp and the client side |
| `transport.NewTimeoutTransport.wp_proof` | `Proof/go_etcd_io/etcd/client/pkg/v3/transport/NewTimeoutTransport.lean` | ∀ `H`, `tlsEmpty info` → an `*http.Transport` with `roundTripperOk H` | the round tripper is local; its `RoundTrip` needs `httpProtoAt R.host (H.proto R.host)` | `rafthttp.NewRoundTripper`, `newStreamRoundTripper` (S) |
| `roundTripperOk H rt` (def) | `Boundary.lean:808` | RoundTrip: `reqOwn ∗ reqStream ∗ reqCtxBg ∗ reqSendOk ∗ reqTicket γk ∗ httpProtoAt R.host (H.proto R.host) ∗ □ req` → `netErr` or a response with `□ ∃ w, resp R γk st w` | inherits `httpProtoAt`'s locality | rafthttp |
| `httpProtoAtRaw` (opaque), `httpProtoAt := □ raw` | `Boundary.lean:200-208` | "a is served with P" | **yes** (opaque under `hG`) | `pipeReg`, `netHttpOk`, `roundTripperOk` |
| `httpProtoOwn` (opaque, exclusive) | `Boundary.lean:213` | right to serve `a` with `P` | yes | `register` |
| `httpListenerAt` (opaque) | `Boundary.lean:217` | listener `l` at `a` registered as `P` | local (correct) | `Serve_spec` |
| `httpNetCliP`, `httpNetSrvP` (opaque constants) | `AddrNet.lean:40,46` | `a`'s net protocols when reserved for HTTP | global | `httpAddrNet`, `httpAddrFree`, `net.Listen.specHttp` |
| `httpAddrNet a` (def) | `AddrNet.lean:53` | `∃ π, addrProto (Gg := hG.goose_globalGS) a httpNetCliP httpNetSrvP` | global | `reserve`, `httpAddrFree` |
| `respWriter`, `respReader`, `reqRestRaw`, `reqCtxRaw`, `reqStreamRaw`, `bodyReader`, `bodyStreamRaw`, `respCloserRaw`, `netErrRaw`, `respHdrs`, `respReadAnyRaw`, `muxOwn`, `httpListenerCloser` | `Boundary.lean`, `ListenerClose.lean` | Go objects of one process | local (correct) | rafthttp, handlers |
| `urlOf`, `urlHostOk` | `Boundary.lean:225,231` | pure | — | rafthttp |
| `Perennial.net.http.initFuncsOk` | (S, D) | package init | — | — |

Other trust-boundary pieces in this picture:

- `rafthttp.addPeerToProber.wp_proof`: the prober's `GET /raft/probing`. It is in raftProto's "anything
  else", so nothing changes.
- `rafthttp.netErrNotRemoved_ok`.
- `leasehttp.RenewHTTP` (and `TimeToLiveHTTP`, `promoteHTTP`): names-only HTTP clients with **no
  `httpProtoAt` premise, any URL**. This is the known open hole of §17.3, see 5.4.

### 1.3 The dist line's interim pieces (`Proof/.../examples/etcd/dist/`)

| name | file | what | used by |
|---|---|---|---|
| `httpPeerSvc cl id` (opaque) | `S5Interim.lean` | the peer address's net protocols (dialer, acceptor), no law | `httpAddrAt` |
| `httpAddrAt γ id a`, `http_addr_set` (thm) | `S5Interim.lean` | `addrProto a (httpPeerSvc γ.cl id)…`; set from `addrUnset a` | `peerAddrFactsAt` (`server/MemberDefs.lean`), `specG_dist`'s `Hpeers`, `PeerServe_dist`, `bootRTOk` |
| `noProxyEnv` | `S5Interim.lean` | process-local: the four proxy variables empty (`goEnv`) | `specG_dist`, `bootRTOk` |
| `bootRTOk` | `S5Interim.lean` | `□ ∀ pid a, … -∗ httpAddrAt γ pid a` ∗ `noProxyEnv` | `bootstrap.wp_proof_dist` (axiom, `Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean:109`), `bootstrapUnserved` |
| `peerHandlerRaw (hh : HeapGS) h s` (opaque), `peerHandlerOf` | `S5Interim.lean` | machine-local, no law | `NewPeerHandler_dist` → `PeerServe_dist` |
| `NewServer_dist.wp_proof` (axiom) | `NewServerDist.lean` | `NewServer.specG_dist on cmp`: `specGAtA` with `netHttpOk γn id` replaced by `Hpeers` (`httpAddrAt`) ∗ `noProxyEnv`, and `∃ γn` in the post | `server/AdequacyMember.lean:141` |
| `PeerServe_dist.wp_proof` (axiom) | `PeerServeDist.lean` | `httpAddrAt γ id pa ∗ netListenerOpen pl pa ∗ peerHandlerOf h s ∗ srvNetMember ∗ isServerReqM ∗ httpProcSlots × srvServeRes` ⊢ WP `http.Serve pl h` | member main |
| `NewPeerHandler_dist.wp_proof` (axiom) | `NewPeerHandlerDist.lean` | `zapLoggerOk ∗ srvNetMember ∗ isServerReqM` ⊢ WP `NewPeerHandler lg s` {`peerHandlerOf h s`} | member main |
| `S5Draft`, `S5Holds` | `S5Draft.lean` | placeholder structure (no axiom) | `ClusterStart.lean` |
| `etc/dist-axiom-diff.py` | — | checks `specG_dist` against `specG`'s text | gates |

`etc/tcb-collections/etcd-dist.txt` has the three dist axioms and `opaque etcd_dist.httpPeerSvc`. It has
`opaque http.httpProtoAtRaw`, but neither `http.reserve`, `http.register` nor `http.Serve_ok`: no dist proof
reaches them, because `NewServer_dist` stands in front of rafthttp. It does have `http.respWrite_ok`,
`http.NewRequest_ok`, ... (the client and lease paths).

## 2. The multi-machine statements (before → after)

Notation: `[Gg : GooseGlobalGS .hasLC GF]`. Under `[hG]`, instance resolution supplies
`Gg := hG.goose_globalGS`, a reducible instance, so the proofs keep compiling.

### 2.1 The net protocols of an HTTP address (`AddrNet.lean`)

Before:
```lean
opaque httpNetCliP : Net.Proto GF        -- constant
opaque httpNetSrvP : Net.Proto GF
def httpAddrNet a := ∃ (_ : HasExt netExt) π, addrProto (Gg := hG.goose_globalGS) a httpNetCliP httpNetSrvP
```
After:
```lean
/-- what net/http's client writes on a connection to an address whose HTTP protocol is P (trusted
    reading: HTTP/1.1 requests R, each with some ticket γk and □ P.req R γk, streamed bodies per P.sreq) -/
opaque httpCliP (P : http.Proto GF) : Net.Proto GF
/-- what net/http's server writes back (responses whose status, headers, bytes meet P.resp/P.rhdr,
    or the server's own srvStatuses) -/
opaque httpSrvP (P : http.Proto GF) : Net.Proto GF

def httpProtoAtG [Gg] (a : GoString) (P : http.Proto GF) : IProp GF :=
  iprop(⌜P.srvOk⌝ ∗ ∃ (_ : HasExt netExt) (π : NetProtoGS), addrProto (Gg := Gg) (π := π) a (httpCliP P) (httpSrvP P))
-- persistent

def httpAddrNet [Gg] a := ∃ P, httpProtoAtG a P     -- what net.Listen.specHttp needs (listen_au)
def httpAddrFree a := addrClaim a ∗ httpAddrNet a    -- unchanged shape (single-process Listen)
```
`http.Proto GF` (`Boundary.lean:133`) does not depend on `hG`, so the types need no change.

### 2.2 The replacement for `reserve`/`httpProtoFree`: a theorem

```lean
-- NEW, proved (addr_set_proto):
theorem http_set_proto [Gg] [π] (E) (a) (P : http.Proto GF) (hP : P.srvOk) :
    ⊢ regCtx -∗ addrUnset a ={E}=∗ httpProtoAtG a P
-- single-process form, proved (netProto_alloc + the above, as httpAddrFree_set today):
theorem reserveAddr (E) a P (hP : P.srvOk) :
    ⊢ netAddrFree a ={E}=∗ httpProtoAtG a P ∗ httpAddrFree a
```
- **Retired:** `axiom reserve`, `axiom httpProtoFree`, `httpAddrFree_set` (subsumed). `startRights` drops
  `httpProtoFree`. That weakens `goose_adequacy_start`'s post, which is allowed but changes an axiom's text,
  so ask Upamanyu (Q4). Alternatively it can stay threaded and unused for one phase, to limit churn.
- **How a member obtains `httpProtoAt host P` from the start's agreement:**
  1. The dist start, at `G`, spends `addrUnset pa_i` for every peer address with
     `http_set_proto pa_i (raftProto (netRh γn))` (in place of `http_addr_set`, `httpPeerSvc`).
  2. Every member's share carries the persistent `[∗list] m, httpProtoAtG m.peer (raftProto (netRh γn))` and
     `streamRegInv (netRh γn)`.
  3. Member `id`, at its `hG` (`hG.goose_globalGS = G`, `subst`), adds its process's `proxyOk`. That gives
     `netHttpOk γn id` (`netHttpOk_of_dir`, unchanged).

### 2.3 The client side: `httpProtoAt` (process-local), `roundTripperOk` unchanged

```lean
def proxyOk (a : GoString) : IProp GF := iprop(⌜netAddrLit a = true⌝ ∨ noProxyEnv)    -- noProxyEnv moved to Proof/net/http
def httpProtoAt (a) (P) : IProp GF := iprop(httpProtoAtG (Gg := hG.goose_globalGS) a P ∗ proxyOk a)
-- roundTripperOk H rt: TEXT UNCHANGED (its RoundTrip still takes httpProtoAt R.host (H.proto R.host))
-- NewTimeoutTransport.spec: TEXT UNCHANGED
```
- **Why the proxy conjunct is needed.** Today `httpProtoAt` exists only for `goose_adequacy_start`'s `As`,
  which are loopback literals (`hAsLit`), and Go never proxies loopback. Under G1, `httpProtoAt` comes from
  any `addrUnset` (the dist deployment's addresses, `addrOk`, need not be loopback, `Impl.lean:618`). A
  `ProxyFromEnvironment` transport with `HTTP_PROXY` set would then get a proxy's `502`/`407`, which no
  protocol admits.
- `proxyOk` is process-local (`goEnv`), so it lives in the *client* fact, not in the global registry.
- Single-process discharges it with `netAddrLit` (the start's `hAsLit`). Dist discharges it with
  `noProxyEnv` (the program's own check, already in `specG_dist`).
- Since `pipeReg`/`netHttpOk` are written with `httpProtoAt`, **rafthttp's proofs and
  `NewServer.wp_proofG[AtA]` keep their text**. Only `httpProtoAt`'s *producers* change: `netHttp_reserve3/L`
  in single-process, the member's adapter in dist.

### 2.4 The server side

Before: `register : netListenerAt l a -∗ httpProtoOwn a P ==∗ httpListenerAt l a P`.

After (axiom, still about net/http's server):
```lean
axiom register (l a P) : ⊢ netListenerOpen l a -∗ httpProtoAtG a P ==∗ httpListenerAt l a P
-- httpProtoOwn: deleted (or `def httpProtoOwn := httpProtoAtG`, persistent, for a gentler migration)
```
- `netListenerOpen` (not `netListenerAt`) because the dist line has no `addrClaim`.
- **The soundness argument changes:** no exclusive right to serve is needed any more. Every connection to `a`
  carries bytes of `httpCliP P`, and the extension's per-address invariant enforces that for every machine.
  So whoever serves `a`, with any listener tied to `a` (`lisAt`, the `httpregfwd` fix), receives only
  requests a `RoundTrip` (or another trusted HTTP client) sent with `P`.
- **Single-process:** the claim's closed-world role is subsumed. In both settings the net extension's
  semantics is what excludes connections from outside the model, and under G1 the HTTP axioms are tied to it.
  Ask the axiom review to confirm (Q5).
- **Alternative:** `def httpListenerAt l a P := netListenerOpen l a ∗ httpProtoAtG a P` and drop `register`
  entirely. Then `Serve_ok` speaks of net facts directly. That is one axiom fewer; I recommend it if the
  review agrees.
- `Serve_spec H`, `handlerOk`, `handlerFor`, `respWriter`, `mux_handlerOk_spec`: **unchanged**.

### 2.5 The protocol values must be global vocabulary

- **Why.** The start (at `G`, with no `L`) must name `P` to call `http_set_proto`. Member A's
  `raftProto (hG := ⟨G, L_A⟩) Rh` and member B's `(hG := ⟨G, L_B⟩)` must then be that same term.
- **Two ways, decided by S0:**
  - **(a), recommended:** move the protocol's definitions from `[hG : HeapGS]` to `[Gg : GooseGlobalGS]`, as
    `rafthttp/Net.lean`'s `defsG1` (`netSlot`) and Net's `ProtoDefs` already do. The definitions:
    - `raftProto`, `raftHttpNet`, `pipeReq`, `pipeDeposit`, `streamReq`, `streamResp`, `streamReg`,
      `streamRegInv`, `streamSent`, `snapReq`, `snapSReq` (`rafthttp/Stream.lean`, `Pipe.lean`);
    - `srvNet` (`InvApplyAll.lean:102`);
    - `srvImage`/`srvImageOn`/`srvImageM`/`dbImage` (`InvImage.lean`, `ImageOn.lean`).

    Raft's `sentMsg`/`msgCredits` are already global. Under `hG`, instance resolution supplies
    `Gg := hG.goose_globalGS`, so the users' proofs should compile with at most local fixes.
  - **(b), fallback with no refactor:** a *constant family*:
    - `http_set_proto` takes `F : GooseLocalGS GF → http.Proto GF` with `hF : ∀ L L', F L = F L'`;
    - the address carries `httpCliP (F L₀)`. That still needs one `L₀`, so it is not quite free. Precisely:
      `httpProtoFamG a F := ⌜∀ L L', F L = F L'⌝ ∗ ∃ L₀, …`, which is awkward;
    - `hF` for `fun L => raftProto (hG := ⟨G, L⟩) Rh` is `rfl` if the body reads only `G`.

    This matches `SpecPlan`'s `protoFam` (Api.lean:395), but see the ledger entry in 2.7.
- `srvNet γ` must also not read `γ.reg`, because members' records are `{γ with reg := c.reg id}`. The
  single-process `allocN` already relies on this (`netNames_alloc (srvNet γ)` shared by members with distinct
  `reg`), so it holds or has a lemma.

### 2.6 What is false or meaningless across machines today

- **`pipeReg Rh to`** (`Sender.lean:42`) and so **`netHttpOk γn lid`** (`TransportState.lean:52`):
  - Today they read "each host of peer `to` is registered *in this machine's registry*" (`httpProtoAtRaw` at
    the member's own `hG`).
  - On member A nobody registers B's host, so `specG` is unsatisfiable across machines. That is why
    `NewServer_dist` exists.
  - After G1 they read the global `httpProtoAtG` (plus the local `proxyOk`): meaningful.
- **`netHttp_reserve3`/`netHttp_reserveL`/`netHttpOk_of_dir`** assume one process reserves all hosts.
  Across machines the start does it (at `G`), and each member assembles its own `netHttpOk`.
- **`NewServer_dist`'s `∃ γn` per member:**
  - The stream registry `γn.reg` (`streamRegInv`) ties a stream reader's ticket on A to B's stream handler.
    Separate per-member registries cannot agree.
  - `γn` must be the start's, one per cluster: `γn := ⟨srvNet c.γ, _, dirD d, reg⟩` from a G-level
    `netNames_alloc`. `NetNames.slots` is unused by `specG`.
- **`register`'s `netListenerAt`** (needs `addrClaim`; there is none in dist), and **`httpProtoFree`** (no
  dist producer).
- **`peerHandlerRaw (hh : HeapGS …)`:** fine as machine-local, but opaque with no law, so a theorem cannot
  use it. It is replaced by `handlerOk`.
- **`httpPeerSvc cl id`** (opaque): replaced by the protocol `raftProto (netRh γn)` itself.
  - The member-id index existed so that a second ghost cluster at the same addresses could not drive a
    duplicate member (2026-11-24 review).
  - Under G1, `raftProto (netRh γn)` names the cluster through `γn.N = srvNet γ` (`γ.cl`) and `γn.dir`, and
    the address is set once.
  - The member id is in `pipeReq` (`st.msg.To' = Rh.owner R.host`), checked by the raft handler
    (`X-Raft-To`). Duplicates *inside* `γ.cl` stay excluded by the exclusive `nodeVacant`/`raftState`.
  - The axiom review should recheck the duplicate-cluster attack (5.4).

Nothing about agreement needs a Lean law. No proof can derive `httpProtoAtG a P'` from
`httpProtoAtG a P` with `P ≠ P'`: `httpCliP` is an uninterpreted function, and the address's protocols are
set once. The soundness argument of `RoundTrip`/`Serve` reads `httpCliP`/`httpSrvP` as *determined by the
parts of `P` they use* (an injective reading exists, since both types are `IProp`-valued functions over
countable domains). That is the claim the axiom review must check (5.4, attack 1).

### 2.7 SpecPlan ledger entry (before editing any spec)

`SpecPlan/Spec/net/http/Api.lean`'s `protoFam a F` with `F : GooseLocalGS GF → Proto GF` and
`protoAt a (F hG.goose_localGS)` is **unsound across machines**:
- A client on A uses `F L_A` and the server on B serves `F L_B`.
- A family indexed by local state is sound only within one process's generations.
- Proposed change: across machines an address's protocol is a single global-vocabulary `P`, the protocol set
  once through the net extension (G1). The per-generation family survives only as a single-machine
  refinement, if at all.

Record it in `notes/specs-only/ledger.md`.

## 3. The registry move

- **No new global ghost resource is needed.** The registry *is* the net extension's per-address state:
  - `netPend NG a` (global, exclusive per address, from `addrs_start`);
  - the address invariant `addrInvP a γa P Q` (`inv` at `G`), whose statement carries the two protocols;
  - the registry `π : NetProtoGS` from `netProto_alloc` (the dist start already has its `[π]`).
- **Who owns what:** the start owns `addrUnset a` for each deployment address and spends it in
  `http_set_proto`. After that the fact is persistent, in every share. No one owns an HTTP-specific token.
- **Why piggy-backing is necessary.** A separate proved registry (a ghost map allocated by the start) would
  have a name chosen by the allocation: two allocations, two registries, and a `RoundTrip` at one and a
  `Serve` at the other could disagree. Only a resource unique per address *in the semantics* gives agreement,
  and that is `netPend`.
- Also allocated at `G` by the dist start: the cluster's `γn` (stream registry `inv streamRegN (∃ m,
  ghostMapAuth γn.reg 1 m)`, a G-level `netNames_alloc`; `netNames_alloc` today is stated at `hG`, as in
  `AllocN.lean:547`).

## 4. The impact

### 4.1 `Proof/net/http`

- `AddrNet.lean`: `httpCliP/httpSrvP`, `httpProtoAtG`, `httpAddrNet := ∃ P, …`, `http_set_proto`,
  `reserveAddr` (proved).
- `Boundary.lean`: `httpProtoAt` := `httpProtoAtG ∗ proxyOk`; delete `httpProtoAtRaw`, `httpProtoOwn`.
  Header text: "an address's protocol is set once through the net extension".
- `Axioms.lean`: delete `reserve`; restate `register`; move `noProxyEnv` into `Proof/net/http/Proxy.lean`.
- `InvNet.lean`: delete `httpProtoFree`.
- `Proof/runtime/Start.lean`: `startRights` without `httpProtoFree` (Q4).
- `net.Listen.specHttp` (`Spec/net/ListenHttp.lean`): text unchanged; re-prove over `∃ P` (still an
  `addrProto`, so `listen_au` works).
- `Boundary.lean` is imported very widely, so expect a large rebuild: rafthttp, the server, every etcd
  example. Budget hours of VM build per iteration (`etc/importers.py --count`).

### 4.2 rafthttp's proofs, `NewServer.wp_proofG`/`specG` (`netHttpOk`)

- **No textual change** under 2.3, apart from 2.5(a)'s section-variable move: definitions only, with proofs
  re-elaborated.
- `raftProto_srvOk` is unchanged.
- **If bootstrap's `/members` clause is added (Q3):** `raftProto.resp` gains a clause for `GET /members`, and
  `Transport.Handler`'s mux proof needs its `404` to meet it (trivial).
- `netHttp_reserve3`/`netHttp_reserveL` (single-process): `reserveAddr` without `httpProtoFree`, plus
  `proxyOk` from `netAddrLit`.
- The etcdstart alloc family (`AllocN`, `AllocNOn`, `Alloc3`, `Alloc3On`, `StartRes`, `AdequacyMembers`,
  `TransportState`): drop the `httpProtoFree` arguments. Mechanical, about 10 files.
- The single-process callers of `register` (`etcdstart.NewMember`, `StartMemberAuth`, `auth3.startMember`,
  `restart(N)`'s `newMember`): pass the open half of `netListenerAt`, plus `httpProtoAtG`.

### 4.3 The dist start and `etcd_dist`'s statement

- `S5Interim.lean`:
  - `httpPeerSvc`, `httpAddrAt`, `http_addr_set` → `peerAddrAt γn a := httpProtoAtG a (raftProto (netRh γn))`,
    set by `http_set_proto`;
  - `bootRTOk` → `□ ∀ pid a, … -∗ httpProtoAt a (raftProto (netRh γn))`;
  - `peerHandlerOf` deleted.
- `S5Draft.lean` deleted. `ClusterStart.lean`, `server/ClusterStartD.lean`, `server/MemberDefs.lean`
  (`peerAddrFactsAt`, `memberShareD`), `server/MemberSplit.lean`, `MainLogger*.lean`, `putgetk/Member.lean`,
  `crash/MemberCrashBoot.lean` and the other `NewServerDist*` variants: about 24 files mention the interim
  names.
- The start allocates `γn` once per cluster (`streamRegInv` at `G`). Each share holds `streamRegInv` and the
  peer facts.
- **`TopLevelRobustness` (`etcd_dist`'s statement): no change.** The statement names the deployment and
  programs, not ghost state, so `etc/no-weakening` concerns do not arise. Its proof (`Start.lean`,
  `AdequacyMember`) changes.

### 4.4 `NewServer_dist` → theorem

- Restate `NewServer.specG_dist` as `specGAtA` at the frame `R = emp`:
  - the binder `γn` comes back, with `%Hγn : γn.N = srvNet γ ∧ γn.dir = dir`;
  - `#Hnet ∷ netHttpOk γn id`;
  - the post takes `γn` from the binder.
- Simplest: `NewServer_dist.wp_proof := ` the linked `NewServer.wp_proofGAtA` (`Link.lean:3953`
  `wp_NewServerAtA` is the `on = false` one; add a linked form for `on = true` if `etcd_safe_nocrash` boots
  auth-on members).
- An adapter lemma `netHttpOk_of_peers : streamRegInv (netRh γn) ∗ (□ ∀ pid a, … -∗ httpProtoAtG a (raftProto
  (netRh γn))) ∗ noProxyEnv ⊢ netHttpOk γn id` lets the member's proof keep its current shape.
- `etc/dist-axiom-diff.py` and its allow file retire.
- The linking module `server/AdequacyMember.lean` imports the server's `Link` (linking tier, as allowed).
- This step alone brings `raft.Step`, `node.run`, `node.Propose`, `node.ReadIndex` and
  `EtcdServer.Process` into the closure (through `NewServer`'s linked callees: `srvApi_wp_Propose`,
  `srvApi_wp_ReadIndex`, `srvApi_wp_Step`, `EtcdServer.wp_Process`, `raftNode_of_StartNode_law_holds`). The
  gate (section 6) confirms it.

### 4.5 `PeerServe_dist` → theorem (from `register` + `Serve_ok`)

```lean
-- proof sketch
imod register pl pa (raftProto (netRh γn)) $$ Hlis HatG with Hl     -- httpListenerAt pl pa (raftProto …)
wp_apply (Serve_ok (raftHttpNet (netRh γn)) pl h pa (srvServeRes γn τ)) $$ [Hl Hh Hslots]
```
- It needs `handlerOk (raftHttpNet (netRh γn)) pa (srvServeRes γn τ) h` for etcd's peer handler. So
  **`NewPeerHandler_dist`'s post changes from the opaque `peerHandlerOf h s` to that `handlerOk`**. The spec
  takes `γn`, `pa` with `pa`'s directory entry, and `srvNetMember`.
- `PeerServe_dist.spec` loses `peerHandlerOf` and `httpAddrAt` for `handlerOk` and `httpProtoAtG`. It is
  then a corollary.

### 4.6 `NewPeerHandler_dist` → theorem (the large part; Q1)

- `etcdhttp.NewPeerHandler` (`etcdhttp/peer.go`) is `newPeerHandler(lg, s, s.RaftHandler(),
  s.LeaseHandler(), s.HashKVHandler(), s.DowngradeEnabledHandler())`. It builds an `http.ServeMux` with
  `HandleFunc("/", http.NotFound)`, `/raft`, `/raft/` (the raft handler), `/members`, `/members/promote/`,
  `/leases`, `/leases/internal`, `/downgrade/enabled`, `/members/hashkv` and `HandleFunc("/version", …)`.
- **The net/http part** is available or simple: `NewServeMux_ok`, `Handle_ok`, `mux_handlerOk_ok`, plus two
  new net/http axioms, `HandleFunc_ok` (today `Handle_spec` refuses a `HandlerFunc`) and `NotFound_ok`
  (Net's httpdriver has proved counterparts: `ServeMux__HandleFunc.lean`).
- `RaftHandler`'s `handlerOk` at `raftHttpNet` is **proved** (`EtcdServer.RaftHandler.spec`; the in-process
  `Transport.Handler`).
- **The etcd sub-handlers** need `handlerFor` at `raftProto`'s trivial `req` on their paths, and today all
  are names-only:
  - `leasehttp`'s `ServeHTTP`: unmarshal, `lessor.Renew`/`TimeToLive`, apply wait;
  - `peerMembersHandler`: JSON-encodes the cluster's members (marshalling);
  - `peerMemberPromoteHandler`: `s.PromoteMember`, a conf-change proposal through raft;
  - `hashKVHandler`: an mvcc hash;
  - `downgradeEnabledHandler`;
  - `versionHandler` (JSON).
- **Options:**
  - (i) Translate `etcdhttp` (`peer.go`, `version.go`) and `leasehttp/http.go` with bodies and prove each.
    The promote and hashKV handlers are the heavy ones.
  - (ii) Interim trust-boundary `handlerFor` specs for those six. These are new axioms about *etcd* code,
    which the issue's rule excludes, and probably on criterion 2's allowlist, since `isServerReqM` names the
    server's raft state.
  - (iii) Only (i)'s mux and raft parts, with (ii) for the rest.
- `/members` must answer etcd's encoding if `bootstrap.wp_proof_dist` stays (Q3), and that is a members
  handler proof.

## 5. The `axiomcx` counterexamples against G1

### 5.1 `httpreserve` (`examples/axiomcx/httpreserve/`)

The attack:
1. Reserve `a` with a `P` that excludes `200`.
2. Never register `a`.
3. Listen raw, set `a`'s net protocols to trivial ones (`netAddrLeft`, `addr_set_proto_tok`) or keep `netPend`
   for a vacuous `Qok`.
4. Answer `200`; `RoundTrip`'s post said that cannot happen.

Against G1 the reservation *is* `addr_set_proto`, which spends `netPend a ∅`: there is no `netAddrLeft a`,
and no second `addr_set_proto`. A raw `listen_au` and `Accept` are still possible, but the raw acceptor's
writes must meet the opaque `httpSrvP P`, so it can write nothing but the empty write. The reverse order
(raw protocols first) leaves no `addrUnset`, so no `httpProtoAtG`. **Survives.** The Go test still panics
in Go; the Lean derivation now fails at step 3.

### 5.2 `httpaddrleft`

The attack: register `a` (with `P.req := POST`), then a raw client of the same program writes a `GET` to
`a`.

Against G1 the raw client's writes on a connection to `a` must meet `httpCliP P` (opaque), and no
`netAddrLeft a` exists after `http_set_proto`. **Survives.** Note that `register` now takes the persistent
`httpProtoAtG`, so re-registration after a `Close` is allowed: every registration serves the same `P`.

### 5.3 `httpregfwd`

The attack: repack the facts of the listener at `A` around a raw listener at `B`.

Against G1 `register` still takes `netListenerOpen l a`, with the `lisAt` tie. **Survives, unchanged.**

### 5.4 New attacks for the `axiom` review (each new axiom and every changed statement goes through it)

1. **`httpCliP` collisions.** Can a program obtain `addrProto a (httpCliP P') (httpSrvP P')` for a `P'` other
   than the one set? Not by `addr_set_proto` (spent), and `lis_set_proto[D]` (wildcard) also spends
   `lisUnset`, which holds `a`'s `netPend`. Check that the intended reading is injective on what
   `RoundTrip`/`Serve` use.
2. **Replay of opaque facts.** Reading `a`'s server raw gives `□ httpSrvP P cn ext` facts for *that*
   connection number. Writing them as the acceptor of another address `b` with the same `P` needs
   `httpSrvP P cn' …`. The protocols are indexed by connection, so this should fail; check it.
3. **The proxy.** A non-loopback `httpProtoAtG` with `HTTP_PROXY` set is excluded by the `proxyOk` in the
   client fact. Check that every HTTP client axiom that dials an address takes it: `roundTripperOk` (yes,
   through `httpProtoAt`), and `RenewHTTP`/`TimeToLiveHTTP` (no: see 5).
4. **The single-process claim** (`register` no longer needs `addrClaim`). Can a single-process program
   `http_set_proto` an address outside `As` (the net extension's start gives `addrUnset` for every valid
   address) and serve it with handlers that trust `P.req`, while an *external* process connects? This is
   the Q5 argument: the net extension's semantics already models a closed network for raw code. Decide
   whether that is acceptable or whether `register` keeps `addrClaim ∨ <dist token>`.
5. **`leasehttp.RenewHTTP` / `TimeToLiveHTTP` / `promoteHTTP`** (known open, §17.3 (2)):
   - They post to any URL with no protocol premise. With `Serve_ok` parametric in `P`, a program can set an
     address's `P` to exclude `POST /leases` (single-process today: `reserve`; under G1: `http_set_proto`),
     serve a handler that panics on it, and call `RenewHTTP` at it. That is the `httpaddrleft` pattern through
     a names-only client.
   - I did not find an `axiomcx` for it, and believe the current single-process axiom set already has it.
     **Verify with the `axiom` skill.**
   - The fix the new design makes natural: these clients take `httpProtoAt host P ∗ □ (∀ R γk, ⌜R a
     lease request⌝ → P.req R γk)`. That needs `EtcdServer.LeaseRenew`'s callers to know the leader's peer
     URL, the obstacle §17.3 records.
   - Out of #84's done criterion, but it limits what the review can certify.
   - **Reviewed 2026-12-03: confirmed unsound today** (server side: `handlerOk`'s `□ P.req`), Go counterexample and
     fixes in `notes/axiom-review/renewhttp-anyurl.md`; the `/members` attack (7) is reviewed there too. The options
     are in `notes/net-http-multimachine-axioms.md` §1.6 and §1.8.
6. **Duplicate clusters/members** (2026-11-24 attack). The peer address carries `raftProto (netRh γn)` of
   one `γn`. A second ghost cluster `γ'` cannot meet `netHttpOk γn' id` at these addresses. Recheck now that
   the member index of `httpPeerSvc` is gone.
7. **`bootstrap.wp_proof_dist`'s reliance on `/members` answers.** Under the opaque `httpPeerSvc` it read
   "etcd's peer API". Under `raftProto`, a `200` to `GET /members` is unconstrained, so a proved handler
   answering `[null]` meets the protocol and `bootstrap` panics. Either add a `/members` clause to
   `raftProto.resp`, or restate that axiom (Q3).

## 6. The criterion check as an `etc/` gate

The VM's `.axcheck.lean`, `.reach.lean` and `.axanchor.lean` (sync dir `de2468745aa8453d`) are not reachable
from here. `etc/tcb-report.lean` already has the needed pieces:
- `closure` / `usedConstants` (`:190-269`): constants reachable from roots through types *and values*,
  including proof terms. It loads full environments (`importModules`, `ciExprs` with `value?`).
- `statementDefs` (`:301`): the definitions a statement is written in terms of, unfolded transitively.
- `meaningDeps` (`:284`): a definition's or opaque's body.

Proposal: extend the collection format, with no new script.
```
# etc/tcb-collections/etcd-dist.txt
roots ^Proof/.../examples/etcd/dist/TopLevelRobustness\.lean$
require go_etcd_io.raft.v3.raft.Step.wp_proof          # closure must contain (criterion 1)
require go_etcd_io.raft.v3.node.run.wp_proof
require ... node.Propose / node.ReadIndex / EtcdServer.Process (and later Put, Range)
nomention isNode nodeBoot raftState srvRaftLogInv raftPropose srvRaftNode etcdSvc   # criterion 2
allow-mention etcd_dist.monitorClusterVersions.wp_proof   # each with a "# why: only consumes" line
```
- `tcb-report.lean` gets a mode that, for the roots, reports:
  1. every `require` name absent from `closure roots` (the `.reach` check);
  2. for each axiom in the roots' axiom set, the `nomention` names in `statementDefs` of its *type*, minus the
     `allow-mention` axioms (the `.axanchor` check);
  3. the axiom list (already there, the `.axcheck` check).
- `etc/tcb-report.py --collection … --check` fails on (1) or (2), as it fails on a baseline difference today.
- It needs an up-to-date `lake build`, as the TCB report does, so CI runs it after the build and
  `etc/gates.sh` runs it where a build exists (the land queue's VM).
- **Name the unfolding rule** (stop at opaques; follow `@[no_expose]` definitions, which the report's full
  environment sees). The VM scripts' rule should be matched, so the gate agrees with today's check: ask for
  `.axanchor.lean`'s exact rule.

## 7. Size, order, risks, questions

### Order (riskiest first)

**S0, spike (0.5 day, one scratch file, VM build of a few modules).**
- Is `raftProto (hG := ⟨G,L⟩) Rh = raftProto (hG := ⟨G,L'⟩) Rh` by `rfl`? Likewise `srvNet`, `netRh`,
  `streamRegInv`, `srvImageM`.
- Does `srvNet {γ with reg := r} = srvNet γ` hold (`srvNet` has `letI := srvStor γ`)?
- Is anything in the closure `@[no_expose]`-sealed so that importers cannot unfold it? Raft's
  `sentMsg`/`msgCredits` are sealed, but already global, so the move needs no unfolding there.
- Outcome: refactor 2.5(a), fallback (b), or discovery that some piece reads local state (then that piece
  must be restated globally first: the real risk).

**S1, the registry (1.5–2 days).**
- 2.1–2.4 in `Proof/net/http`.
- Retire `reserve` (and, per Q4, `httpProtoFree`).
- Restate `register`; add `proxyOk`; fix the single-process producers (about 10 files); update tcb
  baselines (`etcd-all-single-process.txt`, `tcb-baseline.txt`).
- The `axiom`-skill review of `register`, `http_set_proto`'s reading of `httpCliP/httpSrvP`, and the proxy.

**S2, global protocol vocabulary (1–2 days).** 2.5(a); a G-level `netNames_alloc`.

**S3, the dist start and `NewServer_dist` (2–3 days).**
- 4.3 and 4.4: one `γn` per cluster, `http_set_proto` for the peer addresses, the shares, the adapter.
- Restate `specG_dist` (γn binder); the theorem from the linked `NewServer.wp_proofGAtA`.
- `bootRTOk` per Q3; retire `S5Draft`, `httpPeerSvc`, `etc/dist-axiom-diff.py`.

**S4, `PeerServe_dist` theorem (1 day).** 4.5, with `NewPeerHandler_dist` restated to a `handlerOk` post.

**S5, the gate (1 day).** Section 6, with the collection's `require`/`nomention` lines for #84's five names.

**S6, `NewPeerHandler_dist` theorem (3–6 weeks, or 1–2 days for Q1(ii)).** 4.6.

**Total:** S0–S5 about **7–9.5 session-days** (calendar 1.5–2.5 weeks with VM builds, since `Boundary.lean`
rebuilds most of the tree), plus S6.

### The riskiest point

The protocol values crossing machines (S0/S2). If any part of `raftProto`'s closure (`srvNet`'s payload,
`srvImageM`, the stream registry, `MemStorReg`) reads machine-local ghost state, then the address's single
protocol cannot be the in-process one. Then rafthttp's proofs are *not* reusable unchanged: they are stated
for `raftHttpNet (netRh γn)`. The second risk is S6's scope.

### Open questions for Upamanyu

1. **`NewPeerHandler_dist`.** It is etcd code: the lease, members, promote, hashKV, downgrade and version
   handlers. Choose:
   - (i) translate and prove them (weeks);
   - (ii) interim `handlerFor` axioms on those six handlers (new axioms on etcd code; criterion-2 allowlist);
   - (iii) close #84 with `NewServer_dist` and `PeerServe_dist` as theorems and `NewPeerHandler_dist`
     restated to a `handlerOk` post, which is all that criterion 1 needs, and split the handlers into a new
     issue.
2. **The proxy conjunct.** Is the client-side `httpProtoAt := httpProtoAtG ∗ (netAddrLit ∨ noProxyEnv)`
   acceptable? It keeps `roundTripperOk`'s text. The alternative is a premise on `NewTimeoutTransport.spec`
   or on `RoundTrip`, both shape changes.
3. **Bootstrap's `/members`.** `bootstrap.wp_proof_dist` relies on `GET /members` answers being etcd's.
   Choose:
   - add a `/members` clause to `raftProto.resp` (then the peer handler's members handler must meet it:
     ties into Q1);
   - keep that axiom on a narrower statement.
4. **May `goose_adequacy_start`'s `startRights` drop `httpProtoFree`** (an axiom's text weakened) in the same
   change? Or should it be threaded unused for one phase?
5. **`register` without `addrClaim`** in the single-process line (5.4, attack 4). Is relying on the net
   extension's closed-network semantics acceptable? Or should `register` take `addrClaim a` in single-process
   and a dist variant without it? Relatedly, may `httpListenerAt` become a definition, so that `register`
   disappears?
6. **`leasehttp.RenewHTTP`'s any-URL hole** (5.4, attack 5). Should it be closed as part of this work, now
   that the protocol facts are global and checkable, or stay recorded as open?
7. **SpecPlan's `protoFam`** (2.7). Is the convergence target for net/http across machines a single global
   `P` per address (G1)?
