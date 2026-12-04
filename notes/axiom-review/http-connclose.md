# `http.respHdrsOk`: a handler's `Connection: close` does not reach the client (#85, 2026-12-04)

Found by reading go1.27.3's `http.MaxBytesReader` while drafting its spec for #85's lease handler
(`leasehttp.leaseHandler.ServeHTTP`); not by the `axiom` skill. Status: **open**, reported on #85 to
the R4 bundle's lead (zeldovich-coordinator) and to `Proof/net/http/Boundary.lean`'s owner (#84).

**Retracted (2026-12-04, #85 7398020976): not a soundness gap.** What a client learns of a response's
committed headers `hs` is `∃ hs, rhdr R hs ∧ srvView hs hc` (`roundTripperOk`), and `srvView` says
nothing of the keys Go's server sets itself (`srvKeys`), `Connection` among them: no client can
conclude from `rhdr` that a `Connection: close` reached it, and Go deleting it refutes no triple.
Only `hdrsReady`'s docstring overclaimed ("which Go carries to the client unchanged"); it now
excepts `srvKeys`. `respHdrsOk (hdrSet hs "Connection" "close")` holds, so the server's own
`Connection: close` (`MaxBytesReader` past its limit) needs only `MaxBytesReader_spec` to state it and
the protocol's `rhdr` to admit it. The proposed fix below is withdrawn; the Go test stays as the
record of what Go does.

## The claim

`http.respHdrsOk hs` (`Proof/net/http/Boundary.lean:444`) is what `hdrsReady` asks of the headers a
handler commits, "which Go carries to the client unchanged": each key non-empty, of token bytes, its
value `hdrValOk`, and the key not in `respNoKeys` (`Content-Encoding`, `Trailer`, `Keep-Alive`,
`Proxy-Connection`, `Upgrade`, `Pragma`). `Connection` is not in `respNoKeys`, and `close` is
`hdrValOk`, so `[("Connection", "close")]` is `respHdrsOk`.

## Why it is false of `Connection: close`

go1.27.3 `net/http/transfer.go:510`: `readTransfer` of a `*Response` calls
`shouldClose(major, minor, header, removeCloseHeader=true)`, which (`:767`) deletes `Connection`
from the response's header map when it holds the token `close` (HTTP/1.1). The client's
`resp.Header` lacks a `Connection: close` the handler set; a protocol whose `resp`/`rhdr` claims it
there, with a client that panics without it, would have a Hoare triple that Go refutes.

`examples/premisefix/httpconnclose` runs it (`TestConnectionCloseStripped`: the handler sets
`Connection: close` and `X-Other: kept`; the client reads `Connection = ""`, `X-Other = "kept"`).

Not reachable from etcd's verified paths today: no handler in them sets `Connection`. It becomes
reachable with #85's lease handler, below.

## `MaxBytesReader` sets it without a `Set`

go1.27.3 `net/http/request.go:1234-1275`: `maxBytesReader.Read` past its limit asserts its writer to
`requestTooLarger` and calls `requestTooLarge()`, which for the server's `*response` (`server.go:566`)
sets `closeAfterReply`, `requestBodyLimitHit` and, if nothing was written yet,
`w.Header().Set("Connection", "close")`. So a `Read` of the limited reader changes the header map the
handler owns (`respHdrs`) without a `Header().Set` of its own. `TestMaxBytesReaderSetsConnectionClose`:
the read returns a `*MaxBytesError`, the handler's `Header()` then holds `Connection: close`, the client
gets the `413` without it. `TestMaxBytesReaderWithinLimit`: within the limit, the header map is untouched.

## Proposed fix (for the lead and #84's owner to decide)

1. `Connection` joins `respNoKeys`: a handler may not set it (Go's HTTP/2 server also drops it).
2. `hdrsReady wr a R none` admits the server's own `Connection: close` on top of headers that meet it:
   `∃ hs hs0, respHdrs wr hs ∗ ⌜(hs = hs0 ∨ hs = hdrSet hs0 "Connection" "close") ∧
   (H.proto a).rhdr R hs0 ∧ respHdrsOk hs0⌝`, and the client's view of the committed headers is `hs0`
   (`Connection` deleted: `hs0` holds none, by 1).
3. `MaxBytesReader`'s spec (#85's R4 text) then states the header effect exactly: the limited reader's
   state owns the writer's `respHdrs` while it reads and gives back `hs` or `hdrSet hs "Connection" "close"`.
