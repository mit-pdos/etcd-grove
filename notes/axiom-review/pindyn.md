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

The per-package sections below list each axiom with its measured rows. (Filled in after the build.)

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
