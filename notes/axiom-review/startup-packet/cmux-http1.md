# Request: translate bufio's ReadLine and net/http's ParseHTTPVersion with their bodies

Branch `p2-su-http1/2026-12-24`, trusted commit `5ad1eee2374`, head `02c88e8b62e`, base `bddbf7c9349` (p2-su-start).

## Why
`cmux.HTTP1.spec` says that cmux's HTTP/1 matcher never matches a connection whose client writes the HTTP/2 preface. etcd's main uses it to
send gRPC clients to grpc. The matcher calls these two functions, and both were translated by name only. It is needed whichever way the
preface law is decided.

## The change
- `Code/bufio.toml`, `translate`: add `"Reader.ReadLine"`. `ReadSlice` and `fill` were already translated.
- `Code/net/http.toml`, `translate`: add `"ParseHTTPVersion"`; `imports`: add `"strings"`, `"strconv"`, which its body calls.
- Regenerated files (`etc/goose.py`, `etc/gen-init.py`, `etc/gen-specs-pkginit.py`).
- `bufio`'s package fact goes from `True` to "`ErrBufferFull` holds the error `bufio: buffer full`". The package's initializer proves it.
  `ReadLine` compares its error with that variable on every call.

The bodies come from goose. There is no axiom, model, skipped name or premise.

## Rows
No axiom is added or removed. The same 81 axioms differ from the baseline as on the base branch; 52 of them have a new value. The list is
below. The definitions that changed: `bufio.Reader.TypeAssumptions`, `bufio.ReadWriter.TypeAssumptions`, `net.http.Assumptions` (one field for
each new body, and the two imports) and the two packages' `isPkgInit` instances. By package: 14 rows through both, 11 through `bufio` only, 27
through `net/http` only (split by what each axiom reaches, not by separate builds).

A small package of its own for one function would avoid this, but it would declare the same Lean names, so cmux could not import it.

## What is proved over it
`ReadSlice`, `ReadLine`, `ParseHTTPVersion`, `cmux.parseRequestLine` and `cmux.HTTP1`. The linked result `cmux_links.cmux.wp_HTTP1` rests on Lean's
three axioms only.

**One hypothesis is left:** `bytes.IndexByte.spec`, the first index of a byte. Perennial has the name only. Its Go body is one call of
`bytealg.IndexByte`. The fix is a Perennial change, written down in `notes/perennial-changes.md` and not tried.

## What could go wrong
- 52 fingerprints move, many of them axioms on net/http. Their texts are the same; the assumption classes they take have more fields.
- `p2-su-serve-fix` also edits `imports` in `Code/net/http.toml` (`"log"`). The two lines have to be merged, and the rows measured again in landing order.
- A stronger package fact is a claim. This one is proved by the initializer, so it adds no trust.

## Checked
Full build passes. The gates fail only on `tcb` and 36 collections, the same ones as on the base branch. `etc/goose.py --check` is clean for project etcd.

## The 52 rows
```
Perennial.EtcdGrove.EtcdServer.leaseTimeToLive.implOk
Perennial.EtcdGrove.EtcdServer.leaseTimeToLive.implOk_peerProto
Perennial.EtcdGrove.EtcdServer.monitorClusterVersions.implOk
Perennial.EtcdGrove.EtcdServer.monitorStorageVersion.implOk
Perennial.EtcdGrove.bootstrap.wp_proofOne
Perennial.EtcdGrove.bootstrap.wp_proofRestart
Perennial.EtcdGrove.bootstrap.wp_proofUnserved
Perennial.EtcdGrove.bootstrap.wp_proof_dist
Perennial.EtcdGrove.http.ClientGet_implOk
Perennial.EtcdGrove.http.CloseIdleConnections_implOk
Perennial.EtcdGrove.http.Error_implOk
Perennial.EtcdGrove.http.Flush_implOk
Perennial.EtcdGrove.http.HandleFunc_implOk
Perennial.EtcdGrove.http.Handle_implOk
Perennial.EtcdGrove.http.NewRequest_implOk
Perennial.EtcdGrove.http.NewServeMux_implOk
Perennial.EtcdGrove.http.ReqBodyClose_implOk
Perennial.EtcdGrove.http.ReqContext_implOk
Perennial.EtcdGrove.http.RespCloseAny_implOk
Perennial.EtcdGrove.http.RespClose_implOk
Perennial.EtcdGrove.http.RespHeader_implOk
Perennial.EtcdGrove.http.Serve_implOk
Perennial.EtcdGrove.http.WithContext_implOk
Perennial.EtcdGrove.http.bodyRead_implOk
Perennial.EtcdGrove.http.bodyStreamRead_implOk
Perennial.EtcdGrove.http.mux_handlerOk_okP
Perennial.EtcdGrove.http.requestTooLarge_implOk
Perennial.EtcdGrove.http.respRead_implOk
Perennial.EtcdGrove.http.respWriteHeader_implOk
Perennial.EtcdGrove.http.respWrite_implOk
Perennial.EtcdGrove.leasehttp.ClientDo.implOk
Perennial.EtcdGrove.otelgrpc.NewServerHandler.implOk
Perennial.EtcdGrove.probing.NewHandler.implOk
Perennial.EtcdGrove.rafthttp.addPeerToProber.implOk
Perennial.EtcdGrove.snap.NewMessage.implOk
Perennial.EtcdGrove.snap.Snapshotter.ReleaseSnapDBs.implOk
Perennial.EtcdGrove.snap.Snapshotter.SaveDBFrom.implOk
Perennial.EtcdGrove.storage.NewBackendQuota.wp_proof
Perennial.EtcdGrove.storagefeature.defaultFeatureSupportChecker.CheckClient.implOk
Perennial.EtcdGrove.transport.NewTimeoutTransport.implOk
Perennial.EtcdGrove.txn.WarnOfExpensiveRequest.implOk
Perennial.EtcdGrove.txn.WarnOfFailedRequest.implOk
Perennial.EtcdGrove.v3rpc.logUnaryRequestStats.implOk
Perennial.net.http.ReadResponse.wp_proof_resp
Perennial.net.http.Serve.wp_proof
Perennial.net.http.ServeMux.ServeHTTP.wp_proof
Perennial.raxos.msg.pbDecideRequestT_reqReg
Perennial.raxos.msg.pbDecideResponseT_repReg
Perennial.raxos.msg.pbDecisionsT_reqReg
Perennial.raxos.msg.pbEmptyT_repReg
Perennial.raxos.msg.pbProposerMessageT_reqReg
Perennial.raxos.msg.pbRecorderResponseT_repReg
```
