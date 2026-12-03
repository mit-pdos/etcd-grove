# #84: the multi-machine net/http axiom set (one item for Upamanyu's review)

Drafted 2026-12-03 on `plan84/2026-12-03`, read on `origin/lean` at `159e59cd9d`. Nothing was built: every
statement below is Lean text written to compile against the names on `lean`, not checked. Inputs: the plan
(`notes/net-http-multimachine-plan.md`), coordinator-E's answers (#84 7395636778), the S0 result (#84 7395700281:
the raft protocol values are global by `rfl`, the one exception being `mvcc.api.mvccImage`), and the soundness
review of `leasehttp.RenewHTTP` and `/members` (`notes/axiom-review/renewhttp-anyurl.md`, this commit).

Every file:line is on `origin/lean` `159e59cd9d`. Abbreviations: `B` = `Proof/net/http/Boundary.lean`,
`Ax` = `Proof/net/http/Axioms.lean`, `AN` = `Proof/net/http/AddrNet.lean`, `IN` = `Proof/net/InvNet.lean`,
`St` = `Proof/runtime/Start.lean`, `NP` = `GooseLang/Ext/Net/Proto.lean`, `S5` =
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/S5Interim.lean`, `DS` = `Spec/github_com/mit_pdos/etcd_grove/
examples/etcd/dist/`, `DP` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`, `RH` =
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/`.

## 0. At a glance

Only trust items are counted: axioms, and trusted `opaque`s of this repository. Definitions and theorems are
listed where a statement's meaning changes through them.

| item | kind | status | § |
|---|---|---|---|
| `httpProtoFree` | axiom (`IProp`) | **removed** | 1.2 |
| `http.reserve` | axiom | **removed** (theorem `http_set_proto`) | 1.2 |
| `goose_adequacy_start` | axiom | **changed** (`startRights` without `httpProtoFree`; weaker) | 1.3 |
| `http.httpNetCliP`, `http.httpNetSrvP` | opaque constants | **changed** to opaque functions `httpCliP P`, `httpSrvP P` | 1.1 |
| `http.httpProtoAtRaw` | opaque | **removed** (`httpProtoAtG`, a definition) | 1.1, 1.4 |
| `http.httpProtoOwn` | opaque | **removed** | 1.5 |
| `http.httpListenerAt` | opaque | **removed** (a definition), *conditional on the `axiom` review* | 1.5 |
| `http.register` | axiom | **removed**, *same condition*; fallback: changed | 1.5 |
| `http.Serve_ok`, `Handle_ok`, `respWrite_ok`, `mux_handlerOk_ok`, the other 20 operation axioms | axioms | **kept** (text unchanged) | 1.5 |
| `transport.NewTimeoutTransport.wp_proof` | axiom | **kept** | 1.4 |
| `leasehttp.RenewHTTP.wp_proof` | axiom | **placeholder**: kept (option ii) or changed (option i) | 1.6 |
| `etcd_dist.httpPeerSvc` | opaque | **removed** | 1.7 |
| `etcd_dist.peerHandlerRaw` | opaque | **removed** | 1.7 |
| `etcd_dist.NewServer_dist.wp_proof` | axiom | **removed** (theorem) | 1.7 |
| `etcd_dist.PeerServe_dist.wp_proof` | axiom | **removed** (theorem) | 1.7 |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | axiom | **changed** (`handlerOk` post) | 1.7 |
| `bootstrap.wp_proof_dist` | axiom | **changed** (`bootRTOk` over the protocol; *open point O-2*) | 1.8 |
| `addrClaim` | axiom (`IProp`) | kept (gRPC's `etcd_noRefusal` and `bootstrap.wp_proofUnserved` rest on it) | — |

**Counts** (trust items, recommended options): kept 26 (the 24 HTTP operation axioms incl. `Serve_ok`, the
transport axiom, `addrClaim`), changed 5 (`goose_adequacy_start`, `NewPeerHandler_dist`, `bootstrap.wp_proof_dist`,
the two opaques `httpCliP`/`httpSrvP`), removed 10 (axioms `httpProtoFree`, `reserve`, `register`,
`NewServer_dist`, `PeerServe_dist`; opaques `httpProtoAtRaw`, `httpProtoOwn`, `httpListenerAt`, `httpPeerSvc`,
`peerHandlerRaw`), new 0. `RenewHTTP` is the placeholder (1.6), not counted. If the `axiom` review keeps
`register`, it moves from removed to changed and `httpListenerAt` stays an opaque (removed 8, changed 6). If
O-2 picks the `/members` clause, `mux_handlerOk_ok` moves to changed and one opaque (`membersBodyOk`) is new.

## 1. Before and after, per item

### 1.1 An HTTP address's net protocols, and the global registry fact (`AN`, `B`)

**`httpNetCliP` / `httpNetSrvP` (`AN:43`, `AN:48`): changed.**

Before:
```lean
opaque httpNetCliP : Net.Proto GF := fun _ _ => iprop(True)
opaque httpNetSrvP : Net.Proto GF := fun _ _ => iprop(True)
```
After (moved to `B`, after `Proto` (`B:133`), since they now take a `Proto`):
```lean
/-- **What net/http's client writes on a connection to an address whose HTTP protocol is `P`** (opaque, trusted
text with no law). Intended reading: HTTP/1.1 requests `R`, each sent by `RoundTrip` with a ticket `γk` and
`□ P.req R γk`, a streamed body keeping `P.sreq`. Opaque so that no program but net/http's client writes on such a
connection anything but the empty write. -/
opaque httpCliP (P : Proto GF) : Net.Proto GF := fun _ _ => iprop(True)
/-- **What net/http's server writes back on such a connection** (opaque, no law): responses whose status, headers
and bytes meet `P.resp`/`P.rhdr`, or the server's own (`srvStatuses`). -/
opaque httpSrvP (P : Proto GF) : Net.Proto GF := fun _ _ => iprop(True)
```
Why: the address's HTTP protocol has to be recorded in state every machine shares. The net extension's per-address
protocols (`addrProto`, `NP:400`) are that state, and they are set once per address (`addr_set_proto`, `NP:736`,
spends `netPend a ∅`). Making the opaque protocols functions of `P` puts `P` into that record.

**`httpProtoAtG` (new definition, in `B`, replacing `httpProtoAtRaw`, `B:200`):**
```lean
section global
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

/-- **The address `a`'s HTTP protocol is `P`** (persistent, global: the same predicate on every machine of a run).
`a`'s net protocols are net/http's for `P`, set once (`http_set_proto`). -/
def httpProtoAtG (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(⌜P.srvOk⌝ ∗ ∃ (_ : HasExt netExt) (π : NetProtoGS),
    addrProto (Gg := Gg) (π := π) a (httpCliP P) (httpSrvP P))

instance httpProtoAtG_persistent a P : Persistent (httpProtoAtG (Gg := Gg) a P) := by
  unfold httpProtoAtG; infer_instance
end global
```
`⌜P.srvOk⌝` moves here from `reserve`'s premise. Under `[hG : HeapGS]` the instance `Gg := hG.goose_globalGS` is
found by instance resolution.

**`httpAddrNet` (`AN:55`): changed; `httpAddrFree` (`AN:64`): kept.**
```lean
-- before
def httpAddrNet (a : GoString) : IProp GF :=
  iprop(∃ (_ : HasExt netExt) (π : NetProtoGS),
    addrProto (Gg := hG.goose_globalGS) (π := π) a httpNetCliP httpNetSrvP)
-- after
def httpAddrNet (a : GoString) : IProp GF := iprop(∃ P : Proto GF, httpProtoAtG (Gg := hG.goose_globalGS) a P)
def httpAddrFree (a : GoString) : IProp GF := iprop(addrClaim a ∗ httpAddrNet (hG := hG) a)   -- unchanged
```
`net.Listen.specHttp` (`Spec/net/ListenHttp.lean:33`) keeps its text. Its proof unpacks `∃ P` to an `addrProto`,
which is all `listen_au` needs.

**`http_set_proto` (new theorem, in `AN`; replaces `reserve` and `httpAddrFree_set`, `AN:70`):**
```lean
theorem http_set_proto [Gg : GooseGlobalGS HasLC.hasLC GF] [HasExt netExt] [π : NetProtoGS]
    (E : CoPset) (a : GoString) (P : Proto GF) (hP : P.srvOk) :
    ⊢ regCtx (Gg := Gg) -∗ addrUnset (Gg := Gg) a ={E}=∗ httpProtoAtG (Gg := Gg) a P
-- proof: addr_set_proto E a (httpCliP P) (httpSrvP P), then ⌜hP⌝ and the ∃ witnesses
```

**`reserveAddr` (`Ax:67`): theorem, changed** (no `httpProtoFree`, no `httpProtoOwn`):
```lean
theorem reserveAddr (E : CoPset) (a : GoString) (P : Proto GF) (hP : P.srvOk) :
    ⊢ netAddrFree (hG := hG) a ={E}=∗
      httpProtoAtG (Gg := hG.goose_globalGS) a P ∗ httpAddrFree (hG := hG) a
-- proof: unfold netAddrFree; netProto_alloc; http_set_proto; the claim is kept in httpAddrFree
```

### 1.2 The protocol right: removed

**`httpProtoFree` (`IN:26`): removed.**
```lean
axiom httpProtoFree {GF : BundledGFunctors} [GooseExts] (addr : GoString) : IProp GF   -- deleted
```
**`http.reserve` (`Ax:60`): removed.**
```lean
axiom reserve (a : GoString) (P : Proto GF) (hP : P.srvOk) :
  ⊢ httpAddrNet (hG := hG) a -∗ httpProtoFree (GF := GF) a ==∗ httpProtoAt a P ∗ httpProtoOwn a P   -- deleted
```
Why: `addrUnset a` is already exclusive per address and global (`NP:381`), and the distributed adequacy hands it
out for every deployment address. `httpProtoFree` duplicated it with a second exclusive right that only the
single-process start produced, so no member of a distributed run could ever meet `pipeReg`.

### 1.3 `goose_adequacy_start` (`St:240`): changed (weakened)

Only `startRights` (`St:203`) changes; the axiom's text is otherwise identical.
```lean
-- before
def startRights {GF : BundledGFunctors} [GooseExts] (As Ds : List GoString) : IProp GF :=
  iprop(([∗list] a ∈ As, addrClaim a) ∗
    ([∗list] a ∈ As, httpProtoFree a) ∗ ([∗list] d ∈ Ds, dataDirFresh d))
-- after
def startRights {GF : BundledGFunctors} [GooseExts] (As Ds : List GoString) : IProp GF :=
  iprop(([∗list] a ∈ As, addrClaim a) ∗ ([∗list] d ∈ Ds, dataDirFresh d))
```
The WP proof is handed less, so the axiom claims less (coordinator-E, answer 4). Its satisfiability argument
(rights read as `True`) is unchanged.

### 1.4 The client side

**`httpProtoAtRaw` (`B:200`): removed. `httpProtoAt` (`B:204`): changed (still persistent, still under `[hG]`).**
```lean
-- before
opaque httpProtoAtRaw (a : GoString) (P : Proto GF) : IProp GF
def httpProtoAt (a : GoString) (P : Proto GF) : IProp GF := iprop(□ httpProtoAtRaw a P)
-- after
/-- No HTTP proxy in this process (moved from `S5:110`, `etcd_dist.noProxyEnv`, unchanged). -/
def noProxyEnv : IProp GF := iprop(⌜∀ k ∈ proxyEnvKeys, goEnv (GF := GF) k = go!""⌝)
/-- **`a` is dialed directly** (process-local): a numeric address literal, which Go never proxies, or no proxy
variable set. -/
def proxyOk (a : GoString) : IProp GF := iprop(⌜netAddrLit a = true⌝ ∨ noProxyEnv (hG := hG))
def httpProtoAt (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(httpProtoAtG (Gg := hG.goose_globalGS) a P ∗ proxyOk (hG := hG) a)
```
(`proxyEnvKeys` moves with `noProxyEnv`. `netAddrLit` is `IN:188`.) Coordinator-E, answer 2: OK. The deployments
use IP literals, so the first disjunct holds. A statement that needed `noProxyEnv` would state it as an
initial-state assumption on `σ.env`, as for `GRPC_BINARY_LOG_FILTER`.

**`roundTripperOk` (`B:808`): kept, text unchanged.** Its `RoundTrip` still takes `httpProtoAt R.host (H.proto R.host)`.
Its meaning changes only through `httpProtoAt`.

**`transport.NewTimeoutTransport.wp_proof`** (`Proof/go_etcd_io/etcd/client/pkg/v3/transport/NewTimeoutTransport.lean:24`,
statement `Spec/.../transport/NewTimeoutTransport.lean:54`): **kept, text unchanged.**

**`pipeReg` (`RH/Sender.lean:42`), `netHttpOk` (`RH/TransportState.lean:52`): text unchanged.** So rafthttp's proofs and
`NewServer.wp_proofGAtA` keep their text. Their producers change: `netHttp_reserve3` (`RH/TransportState.lean:92`) and
`netHttp_reserveL` (`DP/../lib/etcdstart/AllocN.lean:47`) in the single-process line, and a new adapter in the
distributed line:
```lean
theorem netHttpOk_of_peers (γn : NetNames GF) (lid : w64) (hd0 : γn.dir 0 = []) :
    streamRegInv (netRh γn) ∗
    (□ ∀ (pid : w64) (a : GoString), ⌜(netRh γn).member pid ∧ pid ≠ lid ∧ go!"http://" ++ a ∈ γn.dir pid⌝ -∗
        httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh γn))) ∗
    noProxyEnv (hG := hG) ⊢ netHttpOk γn lid
```

### 1.5 The server side

**`httpProtoOwn` (`B:213`): removed.**
```lean
opaque httpProtoOwn (a : GoString) (P : Proto GF) : IProp GF   -- deleted
```

**`httpListenerAt` (`B:217`): becomes a definition** (recommended; coordinator-E, answer 5: yes, if the `axiom`
review finds it sound under the net extension's closed network, attack N4):
```lean
-- before
opaque httpListenerAt (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF
-- after
/-- **The listener `l` is open at `a`, and `a`'s HTTP protocol is `P`.** What `Serve` takes. -/
def httpListenerAt (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(netListenerOpen (hG := hG) l a ∗ httpProtoAtG (Gg := hG.goose_globalGS) a P)
```
**`http.register` (`Ax:92`): removed** with it.
```lean
axiom register (l : GoInterface) (a : GoString) (P : Proto GF) :
  ⊢ netListenerAt (GF := GF) l a -∗ httpProtoOwn a P ==∗ httpListenerAt l a P   -- deleted
```
*Fallback* if the review keeps a registration step: `httpListenerAt` stays opaque and `register` changes to
```lean
axiom register (l : GoInterface) (a : GoString) (P : Proto GF) :
  ⊢ netListenerOpen (GF := GF) l a -∗ httpProtoAtG (Gg := hG.goose_globalGS) a P ==∗ httpListenerAt l a P
```
Either way `netListenerOpen` (`IN:60`) replaces `netListenerAt` (`IN:153`), which also holds `addrClaim a`.
The distributed line has no claim. The `lisAt` tie (the `httpregfwd` fix) stays inside `netListenerOpen`.

**Kept, text unchanged:**
- `Serve_ok` (`Ax:102`, `Serve_spec`, `B:926`). Its premise `httpListenerAt l a (H.proto a)` now unfolds to net
  facts.
- `Handle_ok` (`Ax:177`, `B:1326`), `respWrite_ok` (`Ax:160`, `B:998`), and `mux_handlerOk_ok` (`Ax:180`, `B:1354`),
  except under O-2(A), see 1.8.
- `handlerOk` (`B:901`), `handlerFor` (`B:1336`), `respWriter` and the other process-local opaques (`B:546-883`,
  `muxOwn` `B:1292`).
- The other 20 operation axioms, `Ax:106-174`: `bodyRead_ok`, `bodyStreamRead_ok`, `respWriteHeader_ok`,
  `RespHeader_ok`, `ReadAll_ok`, `Flush_ok`, `Error_ok`, `WithContext_ok`, `ReadAll_resp_ok`, `respReadAny_of_ok`,
  `ReadAll_any_ok`, `RespClose_ok`, `NewRequest_ok`, `URLString_ok`, `reqURL_ok`, `URLStringAny_ok`,
  `ReadFull_resp_ok`, `RespCloseAny_ok`, `CloseIdleConnections_ok`, `NewServeMux_ok`.

These are about one process's request, response, body and mux objects. They are correctly machine-local.

### 1.6 `leasehttp.RenewHTTP` (placeholder: the review picks)

Current (`Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/RenewHTTP.lean:120`, axiom
`Proof/.../leasehttp/RenewHTTP.lean:27`): any URL, any `*http.Transport`, no protocol premise.
```lean
abbrev leasehttp.RenewHTTP.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (url : GoString) (rt : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp ∗
      v3rpc.ctxDoneErr ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗
      ⌜∃ t : Loc, rt = GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩⌝ }}
    (...RenewHTTP ctx id url rt)
  {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err);
      ⌜err = GoInterface.nil⌝ ∨ (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ leasehttp.notLeaseNotFound err) }}
```
**The review's result** (`notes/axiom-review/renewhttp-anyurl.md`): this is **unsound today**, in the
single-process line. The hole is on the server side, not in the reply: `Serve_ok`'s `handlerOk` gives the handler
`□ (H.proto a).req R γk` of every request at `a`, and `RenewHTTP` sends a `POST` (header `Content-Type` only) to an
address whose protocol may exclude it. Go panics 6 of 6 runs. G1 would carry the hole into the distributed line
with no premise, so #84 closes it either way. There are two options:

- **(i) A protocol premise on the target address** (the proper fix). `RenewHTTP` takes the host's protocol and that
  the protocol admits its request:
  ```lean
  ∀ … (host path : GoString) (P : http.Proto GF), url = http.urlOf host path →
  {{ … ∗ http.httpProtoAt host P ∗
      □ (∀ (R : http.HReq) (γk : GName), ⌜R.host = host ∧ http.namesOnlyReq R⌝ → P.req R γk) ∗
      ⌜∀ R, R.host = host → http.namesOnlyReq R → ¬ P.streamed R⌝ }} … {{ unchanged }}
  ```
  It is blocked by `notes/etcd-dist-plan.md` §17.3: `EtcdServer.LeaseRenew`'s callers do not know the leader's peer
  URLs as protocol facts.
- **(ii) A clause in every registered protocol** (the interim fix, which keeps `RenewHTTP.spec`'s text).
  - The brief's wording was "a reply clause". The review shows it must be a **request** clause: the post says
    nothing of the reply.
  - Like `srvOk`, it is checked where a protocol is set (inside `httpProtoAtG`, so by `http_set_proto`):
  ```lean
  /-- The requests etcd's names-only peer clients send to any URL (`RenewHTTP`, `TimeToLiveHTTP`, the promote
  client): a `POST` whose only header the client sets is `Content-Type: application/protobuf`. -/
  def namesOnlyReq (R : HReq) : Prop :=
    R.meth = go!"POST" ∧ R.hdr = [(go!"Content-Type", go!"application/protobuf")]
  /-- **A protocol admits the names-only clients' requests** at any path: their request knowledge holds with no
  premise, and none is streamed. -/
  def Proto.namesOnlyOk (P : Proto GF) : Prop :=
    ∀ R γk, namesOnlyReq R → ¬ P.streamed R ∧ ⊢ P.req R γk
  -- httpProtoAtG gains ⌜P.namesOnlyOk⌝ beside ⌜P.srvOk⌝; http_set_proto takes it.
  ```
  - The `¬ P.streamed R` conjunct is new in this draft (not in the review). A `RenewHTTP` to `/raft/snapshot` is a
    `POST` there, so `raftProto.streamed` (`snapStreamed`, `RH/Stream.lean:444`) would hand the handler
    `reqBody`'s streamed branch, with `snapSReq`'s deposit, for a fixed body. That is the same root cause, untested
    in Go.
  - `raftProto` (`RH/Stream.lean:482`) does not meet the clause yet. Its pipeline and snapshot premises, and
    `streamed`, must become conditional on the `X-Etcd-Cluster-ID` header, which rafthttp's senders always set
    (`createPostRequest`) and its handlers check first (`412` without it):
  ```lean
  def clusterHdr (R : http.HReq) : Prop := http.hdrGet R.hdr go!"X-Etcd-Cluster-ID" ≠ ""
  -- raftProto.req: (⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdr R⌝ → pipeReq Rh R γk) ∗ … ∗
  --                (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdr R⌝ → snapReq Rh R γk)
  -- raftProto.streamed R := snapStreamed R ∧ clusterHdr R
  ```
  - The pipeline and snapshot handlers' proofs then use the premise only after their cluster-id check.

**The review recommends (ii) now and (i) when §17.3 is solved; Upamanyu picks (O-1).** Under (ii) `RenewHTTP`'s
axiom is kept and `raftProto` changes. Under (i) the axiom changes, and `EtcdServer.LeaseRenew`'s proof needs the
leader's protocol fact.

### 1.7 The distributed line's interim pieces

**`httpPeerSvc` (`S5:64`), `httpAddrAt` (`S5:76`), `http_addr_set` (`S5:85`): removed.**
```lean
opaque httpPeerSvc [GooseExts] {GF : BundledGFunctors} (cl : Cluster) (id : w64) : Proto GF × Proto GF   -- deleted
def httpAddrAt (γ : SrvRaft) (id : w64) (a : GoString) : IProp GF :=
  addrProto (Gg := Gg) a (httpPeerSvc (GF := GF) γ.cl id).1 (httpPeerSvc (GF := GF) γ.cl id).2      -- deleted
```
The start sets each peer address with `http_set_proto pa (raftProto (netRh γn))` for the cluster's single `γn`
(below). The fact every share carries is `httpProtoAtG pa (raftProto (netRh γn))`.

**`peerHandlerRaw` (`S5:148`), `peerHandlerOf` (`S5:152`): removed.** Their role goes to `handlerOk`.

**`NewServer_dist.wp_proof` (`DP/NewServerDist.lean:74`): removed (a theorem).** Its statement
`NewServer.specG_dist` (`DS/NewServerDist.lean:59`) changes in three places, to `specGAtA`'s
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean:514`) at frame `emp`:
```lean
-- binders: + (γn : NetNames GF)
-- premise:  + γn.N = srvNet γ → γn.dir = dir →
-- precondition, before (DS/NewServerDist.lean:235-237):
      "#Hpeers" ∷ (□ ∀ (pid : w64) (a : GoString), ⌜pid ∈ γ.vs ∧ pid ≠ id ∧ go!"http://" ++ a ∈ dir pid⌝ -∗
        etcd_dist.httpAddrAt (Gg := hG.goose_globalGS) γ pid a) ∗
      "#Hnoproxy" ∷ etcd_dist.noProxyEnv ∗
-- after:
      "#Hnet" ∷ netHttpOk γn id ∗
-- post: ∃ (γn : NetNames GF) … ⌜γn.N = srvNet γ ∧ γn.dir = dir ∧ …⌝  becomes  ∃ … (γn the binder's) ⌜…⌝
```
The theorem is `NewServer.wp_proofGAtA` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean:2993`), linked
(`wp_NewServerAtA`, `Proof/.../etcdserver/Link.lean:3953`, `on = false`; a linked `on = true` form if an auth-on
member needs it). `etc/dist-axiom-diff.py` retires.

**`PeerServe_dist.wp_proof` (`DP/PeerServeDist.lean:70`): removed (a theorem).** New statement
(`DS/PeerServeDist.lean:38`):
```lean
abbrev PeerServe_dist.spec : Prop :=
  ∀ [π : NetProtoGS] (pl h : GoInterface) (pa : GoString) (γn : NetNames GF) (τ : SrvTr GF),
  {{ http.httpProtoAtG (Gg := hG.goose_globalGS) pa (raftProto (netRh γn)) ∗ netListenerOpen pl pa ∗
      http.handlerOk (raftHttpNet (netRh γn)) pa (srvServeRes γn τ) h ∗
      ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) }}
    (App (App (Val (@! _root_.Perennial.net.http.Serve)) (Val #pl)) (Val #h))
  {{ (err : GoInterface), RET #err; True }}
-- proof: Serve_ok (raftHttpNet (netRh γn)) pl h pa (srvServeRes γn τ), httpListenerAt unfolded (or `register`)
```
It is `Serve_spec` at `raftHttpNet`. The member-specific premises (`srvNetMember`, `isServerReqM`, the directory
entry) move into `NewPeerHandler_dist`'s post.

**`NewPeerHandler_dist.wp_proof` (`DP/NewPeerHandlerDist.lean:39`): changed, still an axiom.** It is about etcd's
`etcdhttp`/`leasehttp` handlers, not net/http (coordinator-E, answer 1(c): a new issue translates and proves them).
```lean
-- before (DS/NewPeerHandlerDist.lean:35)
abbrev NewPeerHandler_dist.spec : Prop :=
  ∀ (lg s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames),
  {{ zapLoggerOk lg ∗ srvNetMember γn s id τ ∗ isServerReqM on s E ρ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)))
  {{ (h : GoInterface), RET #h; peerHandlerOf h s }}
-- after
abbrev NewPeerHandler_dist.spec : Prop :=
  ∀ (lg s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (pa : GoString),
  go!"http://" ++ pa ∈ γn.dir id →
  {{ zapLoggerOk lg ∗ srvNetMember γn s id τ ∗ isServerReqM on s E ρ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)))
  {{ (h : GoInterface), RET #h; http.handlerOk (raftHttpNet (netRh γn)) pa (srvServeRes γn τ) h }}
```
This is a *stronger* axiom than today's, since its post now means something. It is true of Go only once
`raftProto.resp`'s `200` clause is narrowed: today every `200` off the prober's path must be a stream's
(`streamResp`, `RH/Stream.lean:391`), and etcd's `/members`, `/leases`, `/leases/internal`, `/version`,
`/members/hashkv` and `/downgrade/enabled` handlers answer `200`. The narrowing, as the review proposes:
```lean
-- raftProto.resp, the stream conjunct:  (⌜R.path ≠ probingPath⌝ → streamResp …)  becomes
   (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w)
```
This weakens what a stream reader's client learns of nothing it uses: the stream reader sends only `GET`s under
`streamPfx`. It must land with the restated axiom. The handlers issue inherits the obligation.

### 1.8 `bootstrap.wp_proof_dist` and `/members` (changed; open point O-2)

Current `bootRTOk` (`S5:131`), the round-tripper contract of `bootstrap.specDist`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean:57`, used at `:71`; axiom
`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean:109`):
```lean
def bootRTOk (γ : SrvRaft) (id : w64) (dir : w64 → List GoString) : IProp GF :=
  iprop((□ ∀ (pid : w64) (a : GoString), ⌜pid ∈ γ.vs ∧ pid ≠ id ∧ go!"http://" ++ a ∈ dir pid⌝ -∗
      httpAddrAt (Gg := hG.goose_globalGS) γ pid a) ∗ noProxyEnv (hG := hG))
```
The axiom relies on every `GET /members` answer at those addresses being etcd's: a JSON list with a `null`
element panics `bootstrap` (`membership.NewClusterFromMembers`, `nonissues/etcd-bootstrap-members-null-panic.md`).
Under `httpPeerSvc`, only `PeerServe_dist`'s etcd handler wrote there.

**Coordinator-E's answer 3 (narrow the axiom so it does not rely on the answers being etcd's) cannot be met by
narrowing alone.**
- `getClusterFromRemotePeers` never reads `StatusCode`.
- A `404` with `X-Etcd-Cluster-ID` and body `[null]` meets `raftProto` as it stands, at a non-`/raft` path: any
  non-`200`, non-`410` status, any bytes, headers only `verHdrOk`. It crashes `bootstrap` (review, Go test
  `bootnull/null404_test.go`).
- So no statement of `bootstrap` that admits every answer `raftProto` admits is true of Go.

The narrowing removes the reliance on *etcd's handler* and the cluster `γ` (any protocol with the clause will do).
The reliance on the *answers* is then stated as a protocol clause. Two options for O-2:

- **(A) A `/members` clause in the protocol** (the review's smallest fix; recommended):
  ```lean
  /-- **A body `bootstrap`'s members decode cannot crash on** (opaque, pure, trusted reading): it does not decode as
  a JSON `[]*membership.Member`, or it decodes to a list with no `null` element. -/
  opaque membersBodyOk (w : List w8) : Prop
  def membersReq (R : HReq) : Prop := R.meth = go!"GET" ∧ R.path = go!"/members"
  /-- **The protocol's `/members` answers are not a `null`-element list** (keyed on path and method, not status). -/
  def Proto.membersOk (P : Proto GF) : Prop :=
    ∀ R γk st w, membersReq R → st ∉ srvStatuses → P.resp R γk st w ⊢ ⌜membersBodyOk w⌝
  -- raftProto.resp gains  ⌜membersReq R ∧ st ∉ http.srvStatuses → membersBodyOk w⌝ ; theorem raftProto_membersOk
  def bootRTOk (γ : SrvRaft) (id : w64) (dir : w64 → List GoString) : IProp GF :=
    iprop(□ ∀ (pid : w64) (a : GoString), ⌜pid ∈ γ.vs ∧ pid ≠ id ∧ go!"http://" ++ a ∈ dir pid⌝ -∗
      ∃ P : http.Proto GF, http.httpProtoAt a P ∗ ⌜P.membersOk⌝)
  ```
  - `bootstrap.specDist`'s text is otherwise unchanged (`bootRTOk` keeps its arguments). The axiom now rests on
    `RoundTrip`'s post and the clause, not on who serves.
  - `noProxyEnv` moves inside `httpProtoAt` (`proxyOk`). The deployments' addresses are literals.
  - The server-made statuses are excluded because `srvOk` must admit any bytes at them. Go's server-made bodies are
    plain text, which does not decode as a list.
  - **Cost:** `mux_handlerOk_spec` (`B:1354`) asks the protocol to admit the mux's `404`/`307` with *every* `w`. A
    `/members` request routed nowhere (the single-process `RaftHandler` mux) would then need `membersBodyOk w` for
    every `w`, which is false. So `mux_handlerOk_ok` changes: its obligation is stated at the bodies Go's mux
    writes, `http.NotFound`'s `"404 page not found\n"` and `Redirect`'s, for the methods concerned.
  - That changes a trusted statement. It is true of Go (`net/http/server.go`, `NotFound` = `Error(w, "404 page not
    found", 404)`, `Fprintln`), and it needs a Go example.
  - Under (A) the handlers issue must prove etcd's `peerMembersHandler` meets the clause (`cluster.Members()` holds
    no nil).
- **(B) Keep `bootRTOk` on an opaque members-specific fact** (`peerMembersAt a`, given by the start beside
  `httpProtoAtG`).
  - Under G1 nothing ties such a fact to who answers at `a`: `PeerServe_dist` as a theorem lets any `handlerOk`
    of `raftProto` serve.
  - So its soundness would rest on an unstated claim that only etcd's handler serves peer addresses. That is an
    axiom about the deployment, the kind #84 removes.
  - Not recommended.

**Callers whose needs change** (under A; B changes only the producers' names):
- the producers of `bootRTOk`, which now build it from the shares' `httpProtoAtG … (raftProto (netRh γn))`, with
  `proxyOk` and `raftProto_membersOk`:
  - `DP/server/MainLogger.lean:303, :546`;
  - `DP/crash/MemberCrashBoot.lean:504`;
  - `DP/BootDist.lean:65, :102` (`bootPremiseDist`);
  - the share definitions (`DP/server/MemberDefs.lean`'s `peerAddrFactsAt`, `memberShareD`);
  - `DS/StartMemberDist.lean:90-92` (`S5.httpAddrAt`);
- the single-process `Transport.Handler` mux proof (rafthttp), for the 404 at the mux's real body;
- `NewPeerHandler_dist`'s handlers issue (the members handler);
- not affected: `bootstrap.wp_proofUnserved` (it takes `netAddrLit` and no `bootRTOk`).

### 1.9 Global vocabulary: `mvcc.api.mvccImage` (definition, changed)

S0: everything inside `raftProto (netRh γn)` and `srvNet` is global by `rfl`, except `mvccImage`. Its body is global,
but it is sealed and declared under `[hG : HeapGS]`, so importers see an opaque constant applied to `hG`.
`Spec/go_etcd_io/etcd/server/v3/storage/mvcc/EtcdBackend.lean:94`:
```lean
-- before (section vocab, variable [hG : HeapGS HasLC.hasLC GF], EtcdBackend.lean:44)
@[no_expose] def mvccImage (D : backend.Data) (L : Log) (c : Int) (u : Bool) : IProp GF :=
  iprop(⧖ (logCh L) ∗ ⌜snap.imageOk D L c u⌝)
-- after: in a section of its own, still sealed
section vocabG
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
@[no_expose] def mvccImage (D : backend.Data) (L : Log) (c : Int) (u : Bool) : IProp GF :=
  iprop(⧖ (logCh L) ∗ ⌜snap.imageOk D L c u⌝)
end vocabG
```
The receipt `⧖` is `Gg`'s (receipts are in `GooseGlobalGS`). Under `[hG]`, uses resolve `Gg := hG.goose_globalGS`,
and the old and new terms agree by `rfl` (checked in S0 with `import all`). It is the first commit of S2. 51 files
mention it and rebuild. The same restatement applies to whatever else S2 finds declared under `[hG]` but reading only
`G`. S0 found nothing else in `raftProto`'s closure.

## 2. Where the ghost state lives

`[Gg : GooseGlobalGS]` is one value per distributed run; `[hG : HeapGS] = ⟨Gg, L⟩` is one per machine and generation.

| name | after | why |
|---|---|---|
| `httpCliP`, `httpSrvP` | no ghost state (functions of `P`) | values |
| `httpProtoAtG` | `[Gg]` | the address registry: shared |
| `http_set_proto` | `[Gg] [π]` | the start runs at `G`, before any machine |
| `httpAddrNet` | `[hG]`, via `Gg := hG.goose_globalGS` | used by single-process `Listen` |
| `httpProtoAt`, `proxyOk`, `noProxyEnv` | `[hG]` | `goEnv` is the process's environment |
| `httpListenerAt` (def) | `[hG]` | `netListenerOpen` is the machine's listener |
| `roundTripperOk`, `handlerOk`, `respWriter`, the operation specs | `[hG]` (unchanged) | process objects |
| `raftProto`, `raftHttpNet`, `pipeReq`, `streamReq`, `streamResp`, `snapSReq`, `pipeDeposit`, `streamReg`, `streamSent` | written under `[hG]`, global by `rfl` (S0); move to `[Gg]` sections in S2 for clarity | named by the start at `G` |
| `streamRegInv` | `[Gg]` already (`RH/Stream.lean:315`, `section defsG1`) | — |
| `srvNet`, `srvImage(M)` | global by `rfl` once `mvccImage` is | — |
| `mvcc.api.mvccImage` | `[Gg]` (1.9) | the S0 exception |
| the cluster's `γn` (`NetNames`, `RH/Net.lean:108`) | allocated once at `G` by the start | one stream registry `γn.reg` per cluster |
| `addrClaim` | unchanged (`IN:18`, untyped by `hG`) | — |
| `membersBodyOk`, `namesOnlyReq` (options) | pure | — |

A caution from S0: sections that declare `[GoLocalContext]` must not leak it into a moved definition's signature.

## 3. Rationale (short)

- **Why the registry rides on `addrProto`.** Agreement across machines needs a resource unique per address *in the
  semantics*. A ghost map allocated by the start has a name the allocation chooses: two allocations, two registries.
  The net extension's `netPend NG a` is the one per-address-unique resource. `addr_set_proto` spends it once,
  whatever the registry `π`. Net's httpdriver already does this with defined protocols
  (`Net/Proof/net/http/ProtoDefs.lean`, `httpReqP P`).
- **Why no agreement law is needed.** No proof can derive `httpProtoAtG a P'` from `httpProtoAtG a P` with
  `P ≠ P'`: `httpCliP` is uninterpreted and the address's protocols are set once. The soundness reading of
  `RoundTrip`/`Serve` takes `httpCliP`/`httpSrvP` as determined by what they use of `P` (attack N1).
- **Why `register` can go.** Its exclusive `httpProtoOwn` existed so that one process could not serve an address
  with two protocols. Under G1 the protocol is the address's, set once, so every listener at `a` serves the same `P`.
  Re-serving after a `Close`, or a listener on another machine at the same address string (net v3.4 allows it),
  serves `P` too.
- **Why the proxy conjunct is process-local.** `HTTP_PROXY` is read from the process's environment, so it cannot
  be in the global fact. It was implicit before: every `httpProtoAt` came from `goose_adequacy_start`'s `As`, which
  are loopback literals.
- **Why `NewPeerHandler_dist` stays an axiom.** The six handlers are etcd code (names-only `etcdhttp`, `leasehttp`).
  #84's done criterion (the raft proofs in `etcd_safe_nocrash`'s closure) does not need them.

## 4. The attacks

### 4.1 The existing counterexamples (`examples/axiomcx/`), against the new statements

- **`httpreserve`** (`notes/axiom-review/http-reserve-addrproto.md`): reserve `a` with a `P` excluding `200`,
  never register, listen raw, set trivial net protocols, answer `200`. Fails now at step 3:
  - the reservation *is* `addr_set_proto` (`http_set_proto`), which spends `netPend a ∅`;
  - there is no `netAddrLeft a` and no second `addr_set_proto`;
  - a raw acceptor at `a` may listen (`net.Listen.specProto`) and accept, but its writes must meet the opaque
    `httpSrvP P`, so it can write only the empty write;
  - the reverse order (raw protocols first) leaves no `addrUnset a`, so there is no `httpProtoAtG a P`.
- **`httpaddrleft`** (`notes/axiom-review/http-register-addrleft.md`): register `a` with `P.req := POST`, then
  write a raw `GET` to `a` from the same program. Fails: a raw dialer's writes on a connection to `a` must meet
  `httpCliP P` (opaque), and no `netAddrLeft a` exists after `http_set_proto`.
- **`httpregfwd`**: repack the facts of the listener at `a` around a raw listener at `b`. Fails as before:
  `httpListenerAt` (definition or `register`'s premise) contains `netListenerOpen l a`, whose `lisAt t lv x` ties
  the Go value to the extension's listener at `a`.
- **`renewcx`** (new, the review; to become `examples/axiomcx/renewhttpanyurl/`): succeeds against today's axioms.
  - Under option (ii) it fails: `http_set_proto` refuses a `P` (`P.req R := R.meth = GET`) that is not
    `namesOnlyOk`, so the program cannot serve such a handler.
  - Under option (i) it fails: `RenewHTTP` needs `□ (namesOnlyReq → P.req)` of its host's `P`, which that `P`
    refutes.
- **`bootnull` / `null404`** (new, the review): fails against today's `bootRTOk`, because `httpPeerSvc`'s acceptor
  is only `PeerServe_dist`'s. It would succeed against the plan's first restatement (`httpProtoAt a (raftProto …)`
  alone). It fails against O-2(A), since the `404 [null]` handler cannot meet `membersBodyOk`.

### 4.2 The new attacks, one line each (for the `axiom` review)

- **N1, `httpCliP` collisions.** Obtain `addrProto a (httpCliP P') (httpSrvP P')` for `P'` other than the set
  `P`. Expected to fail: `addr_set_proto` is spent, and `lis_set_proto[D]` spends `lisUnset`, which holds `a`'s
  `netPend`. The intended reading must be injective on what `RoundTrip`/`Serve` use.
- **N2, replay of opaque facts.** Read `□ httpSrvP P cn bs` facts on one connection and write them as the acceptor
  of another address with the same `P`. Expected to fail: the protocols are indexed by the connection number `cn`.
- **N3, proxy.** A non-literal `httpProtoAtG` with `HTTP_PROXY` set. Excluded by `proxyOk` inside `httpProtoAt`.
  Check every client axiom that dials: `roundTripperOk` (yes), `RenewHTTP` (only under option (i)), `bootRTOk` (yes,
  through `httpProtoAt`).
- **N4, `register`/`httpListenerAt` without `addrClaim` in the single-process line.**
  - Every `httpProtoAtG a` comes from `addrUnset a`. The single-process net start (`netAddrFrees_start`,
    `DP/../lib/etcdstart/NetExts.lean:152`, over `Net.addrs_start`) can give `addrUnset` for addresses outside
    `As`, so a program can serve an HTTP handler at an address `addrsUnclaimed`'s world assumption (a) does not
    cover.
  - Raw net code can already do the same today (`addr_set_proto`, `net.Listen.specProto`), so this adds no new kind
    of gap. Both rest on the extension's closed network beyond `As`.
  - The review decides whether that is acceptable, or whether (a) is restated for every address a program listens
    at (open point O-3).
- **N5, `RenewHTTP` / `TimeToLiveHTTP` / promote client.** See 1.6. Also the streamed-body variant (`POST
  /raft/snapshot` with a fixed body), which the `¬ P.streamed R` conjunct covers.
- **N6, duplicate clusters and members** (the 2026-11-24 attack). The peer address carries `raftProto (netRh γn)`
  of one `γn`. A second ghost cluster `γ'` cannot meet `netHttpOk γn' id` at these addresses. A duplicate inside the
  cluster is excluded by the exclusive `nodeVacant`/`raftState`. Recheck now that `httpPeerSvc`'s member index is
  gone: the member id is in `pipeReq` (`st.msg.To' = Rh.owner R.host`, checked through `X-Raft-To`).
- **N7, `/members`.** See 1.8. Also check the `200` narrowing of 1.7 does not let a stream reader accept a non-`GET`
  answer.

## 5. Trust-base delta

Axioms (recommended options; `RenewHTTP` under option (ii)):
- removed (5): `httpProtoFree`, `http.reserve`, `http.register`, `etcd_dist.NewServer_dist.wp_proof`,
  `etcd_dist.PeerServe_dist.wp_proof`;
- changed (3): `goose_adequacy_start` (weaker), `etcd_dist.NewPeerHandler_dist.wp_proof` (stronger post),
  `bootstrap.wp_proof_dist` (contract over the protocol; with O-2(A) also `http.mux_handlerOk_ok`);
- added: 0.

Trusted opaques:
- removed (5): `http.httpProtoAtRaw`, `http.httpProtoOwn`, `http.httpListenerAt`, `etcd_dist.httpPeerSvc`,
  `etcd_dist.peerHandlerRaw`;
- changed (2): `http.httpNetCliP` → `http.httpCliP`, `http.httpNetSrvP` → `http.httpSrvP` (renamed; type
  `Net.Proto GF` → `Proto GF → Net.Proto GF`);
- added: 0, or 1 with O-2(A) (`http.membersBodyOk`).

**Net: −5 axioms, −5 opaques** (−4/−4 if `register` stays).

Collections (`--check --update` after the build; by hand, exactly these lines, where no build is at hand):
- `etc/tcb-baseline.txt`, `etc/tcb-collections/etcd-all-single-process.txt`, `k8s-all-single-process.txt`,
  `grpc.txt`:
  - drop `axiom http.reserve`, `axiom httpProtoFree`, `axiom http.register`, `opaque http.httpProtoAtRaw`,
    `opaque http.httpProtoOwn`, `opaque http.httpListenerAt`;
  - rename `http.httpNetCliP`/`httpNetSrvP`.
- `mvccfull.txt`, `putget-dist.txt`: drop `axiom httpProtoFree` (and `putget-dist`'s `opaque http.httpProtoAtRaw`).
- `server.txt`, `snapshot.txt`: drop `opaque http.httpProtoAtRaw`.
- `etcd-dist.txt`, `k8s-dist.txt`:
  - drop `axiom etcd_dist.NewServer_dist.wp_proof`, `axiom etcd_dist.PeerServe_dist.wp_proof`,
    `opaque etcd_dist.httpPeerSvc`, `opaque etcd_dist.peerHandlerRaw`, `opaque http.httpProtoAtRaw`;
  - **gain** the in-process proofs' trust base, now in the closure. That is the point of #84. Expected:
    - `http.Serve_ok`, `Handle_ok`, `NewServeMux_ok`, `mux_handlerOk_ok`, `bodyRead_ok`, `bodyStreamRead_ok`,
      `respWriteHeader_ok`, `RespHeader_ok`, `ReadAll_ok`, `ReadAll_any_ok`, `Error_ok`, `CloseIdleConnections_ok`;
    - `transport.NewTimeoutTransport.wp_proof`, `rafthttp.netErrNotRemoved_ok`;
    - opaques `http.httpCliP`, `http.httpSrvP`, `http.bodyReader`, `http.bodyStreamRaw`, `http.muxOwn`;
    - raft's own trust base (`etc/tcb-collections/raft.txt`'s lines).

    The exact list comes from the build.
  - The criterion gate's `require` lines (in its own commit, coordinator-E) flip from failing to passing.
- `etcd-dist-lease.txt`: unchanged (no line above).

## 6. Draft ledger entry (`notes/specs-only/ledger.md`, before any SpecPlan edit)

```
## 2026-12-03: net/http's address protocol is one global protocol per address, set once through the net extension; SpecPlan's per-generation `protoFam` is unsound across machines (#84)

- **Spec.** `SpecPlan/Spec/net/http/Api.lean`: `protoFam` (`:217`), `protoAt` (`:221`), `reserve.spec`,
  `protoFam_at.spec`, `protoFam_gen.spec`, the header's closed-world and generations paragraphs (`:22-50`), and the
  persistence law (`:380`). Real side: `Proof/net/http/{Boundary,AddrNet,Axioms}.lean` (`httpProtoAtRaw`,
  `httpProtoOwn`, `reserve`, `register`), restated by #84.
- **Defect.** `protoFam a F` takes `F : GooseLocalGS GF → Proto GF` and serves `protoAt a (F hG.goose_localGS)`.
  Across machines a client on machine A uses `F L_A` and the server on machine B serves `F L_B`, so a request's
  knowledge is stated in one machine's vocabulary and consumed in another's. The family is sound only within one
  process's generations. Both `protoFam` and the real tree's `httpProtoAtRaw` are also indexed by `[hG : HeapGS]`,
  so two machines' facts are unrelated predicates (`notes/etcd-dist-plan.md` §17.3, "inferred, unchecked").
- **Evidence.** #84 plan §2.6–2.7 (`notes/net-http-multimachine-plan.md`); S0 (#84 7395700281): the raft protocol
  is global by `rfl` at `⟨G,L1⟩` and `⟨G,L2⟩`, except `mvccImage`, fixed by restating it over `GooseGlobalGS`.
- **Change.** An address's HTTP protocol is one `P : Proto GF` of global vocabulary. It is set once through the net
  extension (`httpProtoAtG a P := ⌜P.srvOk⌝ ∗ ∃ π, addrProto a (httpCliP P) (httpSrvP P)`, from `addrUnset a` by
  `http_set_proto`), persistent, the same on every machine. `protoFam`/`protoFam_at`/`protoFam_gen` retire.
  `protoAt` becomes the client-side `httpProtoAt a P := httpProtoAtG a P ∗ proxyOk a`. A protocol whose predicates
  named generation-local vocabulary (the header's lease-view example) must restate them over global ghost state
  (e.g. indexed by a generation number recorded globally) before it can be an address's protocol. That is a
  convergence obligation on the client address's etcd contract, recorded here and not yet discharged.
- **Decision.** Coordinator-E, #84 7395636778, answer 7 (target adopted). Upamanyu reviews it with the axiom set.
```

## 7. Open points for Upamanyu

- **O-1, `RenewHTTP`** (1.6): option (ii), the request clause `Proto.namesOnlyOk` (interim; changes `raftProto`
  to condition on `X-Etcd-Cluster-ID`), or option (i), the protocol premise (blocked by §17.3)? The review
  recommends (ii) now.
- **O-2, `/members`** (1.8): coordinator-E's answer 3 (narrowing only) is not enough, by the `404 [null]` test.
  Choose (A), a `/members` clause in `raftProto.resp` plus `mux_handlerOk_ok` stated at the mux's real bodies (one
  new opaque `membersBodyOk`), or (B), an opaque members fact (not recommended).
- **O-3, `register` without `addrClaim`** (N4): accept that HTTP serving rests on the net extension's closed network
  beyond `As`, as raw net code already does (then `httpListenerAt` is a definition and `register` goes), or keep
  `register` (fallback text in 1.5)?
- **O-4, the `200` narrowing of `raftProto.resp`** (1.7), needed for the restated `NewPeerHandler_dist` to be
  true. Land it with the restatement, or keep today's post (`peerHandlerOf`) until the handlers issue?
- **O-5, the ledger's convergence obligation** (6): a generation-local client contract must be restated globally.
