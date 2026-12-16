# #94 `dyn`: interface-method facts pinned by the producer's type (2026-12-15, zeldovich-proving-2)

The design is `/shared/tmp/ps2/dyn/PROPOSAL.md`, approved by coordinator-E on #94 (7746664961; producer-pins-type
7742502006; option (a) 7742572960). A `dyn` row of `etc/pin-baseline.txt` is an axiom whose conclusion claims the
behaviour of `methods x.ty m` for an interface value `x` whose dynamic type nothing fixes: an instance binding that
entry to a panicking body refutes the axiom. The fixes in this batch:

- **produced values (G1/G2/G3):** the producer's post pins the dynamic type (`⌜c.ty = ptr T⌝`, `⌜c = interface.mk T v⌝`,
  or a finite disjunction for errors), true of the pinned Go source (file:line in each row), and the axiom takes `T`'s
  package `Assumptions`, so that the gate's type-fact rewrite (change 1) makes `methods T m` a fixed, pinned key;
- **consumed values (C) and callbacks handed a value the axiom creates (Dc\*):** the precondition or the callback's
  argument spec fixes the type, supplied by the producer;
- **witnesses** (change 3) where the axiom is over an `opaque` and its post is concrete.

Each helper's notes give the per-axiom detail (Go evidence file:line, the exact statement change, callers adjusted):
`pindyn-ctx1.md` (contexts), `pindyn-err.md` (errors and producers), `pindyn-prod.md` (featureGate, producers),
`pindyn-net.md` (the Net part's server), `pindyn-boot.md` (bootstrap), `pindyn-grpc.md` (grpc, otelgrpc).
`WithRequireLeader`/`withVersion` (pinned to `*context.valueCtx`, commit `d6e0a6b957c`) land with N6's conversion
(`pinN6-clientv3.md`, the ledger entry there). Every change strengthens a post or a definition its producers already
establish; no precondition a caller must meet got stronger except `init_0_implOk`'s (which claims less), and no
top-level statement changed.

| package | axiom | change | pinned type(s) (Go) |
|---|---|---|---|
| context | `context.WithValue.wp_proof` | post `c'.ty = ptr valueCtx` | go1.27.3 `context.go:738` |
| context | `context.WithCancelValCtx.wp_proof` | post `ctx'.ty = ptr cancelCtx` | `context.go:241-243,274-281` |
| v3rpc | `v3rpc.wp_WithTimeout_weak` | post `ptr timerCtx ∨ ptr cancelCtx` | `context.go:637-648,657` |
| client/v3 | `WithRequireLeader`, `withVersion` | post `ptr valueCtx` (+ `WithCancel`'s `ptr cancelCtx`) | `client/v3/ctx.go:28-51`, grpc `metadata.go:243-245` |
| fmt | `fmt.ErrorfStrs.wp_proof` | post `ptr errorString ∨ ptr wrapError ∨ ptr wrapErrors` | `fmt/errors.go:31-64` |
| bcrypt | `bcrypt.GenerateFromPassword.wp_proof` | `ptr errors.errorString`; takes `bcrypt.Assumptions` | x/crypto v0.57.0 `bcrypt.go:87,97` |
| io | `io.MultiReader.wp_proof` | returns `mkOk (ptr multiReader) #l` | `io/multi.go:73-77` |
| storage | `storage.NewBackendQuota.wp_proof` | `ptr passthroughQuota ∨ ptr BackendQuota` | `server/storage/quota.go:86,102,123` |
| etcdserverpb | `NewLoggableTxnRequest.wp_proof` | returns `mkOk (ptr txnRequestStringer) #p` | `raft_internal_stringer.go:81-83` |
| probing | `probing.NewProber.wp_proof` | returns `mkOk (ptr prober) #l` | probing `prober.go:31-39` |
| util/feature | `DefaultMutableFeatureGate_init` (generated) | post `g.ty = ptr featureGate` (+ witness) | component-base `feature_gate.go:331-355` |
| features | `features.init_0_ok` → `init_0_implOk` | opaque `init.«0».impl`; pre takes the equation; `featureGate.Enabled`/`Set` trusted opaques | |
| net/http (Net part) | `net.http.Serve.wp_proof`, `ServeMux.ServeHTTP.wp_proof` | handler argument: `w.ty = ptr response`, body `ptr body ∨ noBody ∨ ptr expectContinueReader`; `body.Read` etc. translated | go1.27.3 `server.go:1105,2129-2157,3427`, `transfer.go:574-589` |
| net/http (Net part) | `net.http.ReadResponse.wp_proof_resp` | body `ptr body ∨ noBody` | `response.go:203`, `transfer.go:574-589` |
| etcdserver | `bootstrap.wp_proof{One,Restart,Unserved,_dist}` | `isMetaBackend`: receiver `ptr backend.backend`, `ReadTx` returns `ptr readTx`; `transport.peerRtOk` exposes `ptr http.Transport` | `bootstrap.go:326,341,557`, `backend.go:127,192,218`, `read_tx.go:78,130` |
| grpc | `ClientConn.{Invoke,NewStream,Close}` | `grpcResolverCCOk`: `ptr ccResolverWrapper`; Invoke errors `ptr status.Error ∨ ptr errorString`; (NewStream's stream pin dropped: false, E 7753660214, `grpc-streamer-wrapper.md`) | grpc-go v1.84.0 `resolver_wrapper.go:89`, `call.go:69-97`, `stream.go:465`; `models/grpc` |
| otelgrpc | `otelgrpc.NewServerHandler.wp_proof` | returns `mkOk (ptr serverHandler) #l` | otelgrpc v0.71.0 `stats_handler.go:55,91` |

Measured rows (gate changes 1–3 merged): see "Measured" below.

## The `net/http`-boundary axioms, under option (a)

E's ruling (a) (7742572960): these claim methods of values behind sealed `net/http` predicates (a request body, a
response writer, a response reader, or an error from the transport), whose dynamic type the predicate does not expose.
A witness under a private reading of those predicates would add nothing. The real fix is to prove them over the
verified `net/http` reference implementation in `models/` (the `Net/` part), #24 phase 7, not started. Each predicate's
reading in that model must imply the type equation that clears the row (for example, `respWriter w` implies
`w.ty = ptr net.http.response.ty`). N2 (`pinN2-http.md`) already recorded `ClientGet_implOk`, `leasehttp.ClientDo.implOk`,
`MaxBytesReader_implOk` and `ReqContext_implOk`; N2b pins the last two's returned types. N4 (`pinN4-snap.md`) has
`snap.Snapshotter.SaveDBFrom`, which returns an error from `io.Copy` over a response body (`errStrOk`). The rest:

| axiom (`Proof/net/http/Axioms.lean`, specs in `Boundary.lean`) | `dyn` methods | witness needs a shared model of |
|---|---|---|
| `http.bodyRead_ok` | `.As .Read .Unwrap` | `bodyReader`, `readerOk`, `errAt`, `respWriter` |
| `http.bodyStreamRead_ok` | `.Error .Is .Read .Unwrap` | `bodyStream`, `readFullAt`, `errStrOk` |
| `http.ReqBodyClose_ok` | `.Close .Error .Is .Unwrap` | `bodyReader`, `errStrOk` |
| `http.respWriteHeader_ok` | `.WriteHeader` | `respWriter`, `hdrsReady`, `reqAt`, `reqStream`, `httpProtoAt` |
| `http.RespHeader_ok` | `.Header` | `respHdrs`, `hdrOwn` |
| `http.Flush_ok` | `.Flush` | `respWriter` |
| `http.respWrite_ok` | `.Error .Is .Unwrap .Write` | `respWriter`, `hdrsReady`, `errStrOk` |
| `http.mux_handlerOk_ok` | `.ServeHTTP` | `muxOwn`, `handlerOk` |
| `http.ReadAll_resp_ok` | `.Error .Is .Unwrap` | `respReader`, `respReadAny`, `respReadAnyRaw`, `errStrOk` |
| `http.ReadAll_any_ok` | `.Error .Is .Unwrap` | `respReadAny`, `netErr`, `errStrOk` |
| `http.ReadFull_resp_ok` | `.Error .Is .Unwrap` | `respReader`, `errStrOk` |
| `http.respRead_ok` | `.Error .Is .Read .Unwrap` | `respReader`, `readErrOf`, `errStrOk` |
| `http.RespClose_ok` | `.Close` | `respReader` |
| `http.RespCloseAny_ok` | `.Close .Error .Is .Unwrap` | `respCloser`, `roundTripperOk`, `errStrOk` |
| `leasehttp.transportErr_notLeaseNotFound` (`lease/leasehttp/RenewErr.lean`) | `.Is .Unwrap` | `http.transportErr` (with `v3rpc.ctxDoneErr`, `v3rpc.ctxCauseOk`) |

The follow-up is noted on #24 (phase 7). These rows stay in the baseline until then.
