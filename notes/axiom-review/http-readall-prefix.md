# `http.ReadAll_resp_spec`'s prefix conjunct (#85 D1) — and a raw-key gap in `respHdrsOk` it shares

2026-12-04, helper h19 of the #85 lead (`axiom` skill). Branch `i85-readall/2026-12-04` off `lean`
`f32f863d92`. Go: go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`), the examples module's etcd pin.

## What was reviewed

- `http.ReadAll_resp_ok : ReadAll_resp_spec H` (`Proof/net/http/Axioms.lean`), as strengthened by D1
  (coordinator-E, #85 7421090032; ledger entry of 2026-12-04): its post gains
  `□ ∃ w, ⌜bs <+: w⌝ ∗ (H.proto R.host).resp R γk st w` of the bytes `bs` that `io.ReadAll(rd)`
  returns, with or without an error.
- The same claim made per read by `respRead_spec` and `ReadFull_resp_spec`
  (`Proof/net/http/Boundary.lean`), and what it rests on: the server side (`respWrite_spec`,
  `respWriteHeader_spec`, `hdrsReady`/`respHdrsOk`, `RespHeader_spec`), the client side
  (`roundTripperOk`, given by `transport.NewTimeoutTransport.wp_proof` and rafthttp's round trippers).

## Verdict

1. **The D1 conjunct claims nothing `respRead_spec` does not.** `io.ReadAll` (go1.27.3 `io/io.go:709`)
   is a loop of `r.Read(b[len(b):cap(b)])` appending the `n` bytes each returns and returning them all
   at the first error (`EOF` mapped to `nil`); successive reads from `respReader … r` give
   `r ++ ys` a prefix of some `w`, so the concatenation is one. Every transport-level attack below
   **survives** (Go check `examples/axiomcx/readallresp`, `TestReadAllPrefix`: 59 subtests, PASS,
   3 repeated runs).
2. **But the shared claim is FALSE, for all three specs, through a premise gap: `respHdrsOk` checks the
   raw keys of the handler's header map.** `respHdrsOk hs` requires `p.1 ∉ respNoKeys` of each pair,
   where `p.1` is the key *as stored*; `respNoKeys` holds canonical keys. `RespHeader_spec` hands the
   handler the map itself (`hdrOwn hm hs`, a `hdrMap`: any `GMap` with read-only value slices), so
   `w.Header()["content-encoding"] = []string{"gzip"}` (plain map assignment) gives
   `hs = [("content-encoding", "gzip")]`, which satisfies `respHdrsOk` (`"content-encoding" ≠
   "Content-Encoding"`, token bytes, `hdrValOk "gzip"`). Go's server writes the key as stored
   (`Header.writeSubset`, `net/http/header.go:190-208`); the client canonicalizes it
   (`textproto.ReadMIMEHeader`), and the `Transport`, having added `Accept-Encoding: gzip` itself
   (`transport.go:3021-3038`), decompresses (`transport.go:2599-2601`). The handler wrote gzip bytes
   `1f 8b …`; every read returns bytes of `"hello"`, not a prefix (`TestRawKeyContentEncoding`, with
   Go's `http.Transport` and with etcd's `NewTimeoutTransport`, rafthttp's). A second key does the
   same: a raw `"transfer-encoding": "chunked"` is invisible to the server's canonical lookups
   (`server.go:1369`, `header.get("Transfer-Encoding")`), which frame the body with a `Content-Length`,
   while the client honours the raw header and decodes the handler's `5\r\nhello\r\n0\r\n\r\n` as
   chunked, reading `hello` (`TestRawKeyTransferEncoding`). **So `respRead_spec`,
   `ReadFull_resp_spec` and the strengthened `ReadAll_resp_spec` are false of Go as stated; the D1
   conjunct is no more false than the two already landed.**
3. **The same gap falsifies `srvView`** (in `roundTripperOk`'s post): `hdrGet hs k` compares the stored
   keys with `canonKey k`, so a raw `"x-foo": "v"` gives the model `hdrGet hs "X-Foo" = ""` while the
   client's `resp.Header.Get("X-Foo")` is `"v"` (`TestRawKeyView`).

**Status: refuted in Go; the Lean counterexample is not built.** It would be a program serving a handler
that assigns the raw key and writes `G = gzip("hello")` under a protocol with `rhdr := True` and
`resp R γk st w := ⌜w <+: G⌝`, and a client (`transport.NewTimeoutTransport` → `roundTripperOk`) that
`RoundTrip`s, `io.ReadFull`s one byte and panics unless it is `0x1f`: `ReadFull_resp_spec`'s
`□ ∃ w, ⌜[b] <+: w⌝ ∗ resp … w` makes the branch dead, Go reads `'h'`. Its steps are each a
`wp_apply` of an axiom already used by etcd's proofs (`reserve`, `register`, `Serve_spec`,
`handlerOk`, `RespHeader_spec` plus Perennial's map store, `respWrite_spec`, `roundTripperOk`,
`ReadFull_resp_spec`); building that whole client-server program in Lean is beyond this helper's brief
(stop rule of the task: the claim found false is reported before pushing).

**No etcd result is affected in fact**: every etcd handler proved sets its headers with `Header().Set`
(`respHdrsOk_hdrSet`, `respHdrsOk_set_raft`, `leaseHandler`'s, `downgradeEnabledHandler`'s,
`serveVersion`'s), whose keys are canonical, and none sets `Content-Encoding`. The axioms are false
only for a handler the proofs never build; but they are axioms, so a proof could.

## The fix (applied: `i85-rawkeys/2026-12-04`, landed `e925146bd1`; coordinator-E #85 7421864836; review `http-hdr-canonical.md`)

**Status:** fixed before D1 landed. `respHdrsOk` requires canonical keys and `reqOwn` carries `hdrsCanon`
(the request side had the same gap, folded into that item). What follows is the proposal as written.

`respHdrsOk` also requires every key canonical: `canonKey p.1 = p.1` (or, equivalently for these
attacks, test `canonKey p.1 ∉ respNoKeys` and add the canonical-key requirement for `srvView`'s sake).
With canonical keys Go's server sees the handler's framing headers and frames the body itself:
`TestCanonFramingKeys` (canonical `Transfer-Encoding: chunked | identity | gzip | "gzip, chunked" | 5`,
`Content-Length: 3 | 7 | x`, three clients) keeps the prefix or fails the round trip. `srvView`'s
`hdrGet` then sees what the client sees. The cost for etcd's proofs: `respHdrsOk_hdrSet` gains the
hypothesis `canonKey (canonKey k) = canonKey k`, which `decide` discharges for etcd's fixed keys (as it
already does `hk`). The request side (`reqHdrView`, `reqTpKeys`) should be checked for the same raw-key
pattern (a client setting a raw `"accept-encoding"` or `"host"`); not done here.

## Attacks on the prefix claim that failed (all in `TestReadAllPrefix`, clients `h1` = `http.Transport{}`, `etcd` = `transport.NewTimeoutTransport`, `h2` = HTTP/2 over TLS)

The check: the handler records `p[:n]` of each `Write` (`w`); the client's `io.ReadAll(resp.Body)`
result is a prefix of the final `w`, whatever the error.

| case | result |
|---|---|
| complete bodies: small (server's `Content-Length`), explicit `Content-Length` 100000 in pieces, chunked with `Flush`es, `POST` | whole body, `nil` |
| `panic(http.ErrAbortHandler)` after `Flush` (1000 flushed, 500 more) | 1000 bytes, `unexpected EOF` (h2: `INTERNAL_ERROR`) |
| abort without `Flush`: 100 bytes / 100000 bytes / 30000 of a 100000 `Content-Length` | no response (RoundTrip error) / the bytes sent, `unexpected EOF` |
| short `Content-Length` (1000 declared, 500 written) | 500, `unexpected EOF` |
| write past `Content-Length` 10 | h1: the `Write` returns `0, ErrContentLength`, 7 read; h2: the `Write` returns `9, nil`, the client reads 10 and "server replied with more than declared Content-Length": a prefix of what the writes reported |
| hijack and close mid-body (chunked; `Content-Length`), h1 only | 5000, `unexpected EOF` |
| server closes its connections mid-body (`CloseClientConnections`) | 5000 (h2: 0), `unexpected EOF` |
| 16 MiB, `Content-Length` and chunked | whole body |
| client timeout mid-body (`Client.Timeout`); etcd transport's read timeout | 3000, `context deadline exceeded`; the read timeout never fires (`NewTimeoutTransport`'s `Dial` is shadowed by `NewTransport`'s `DialContext`: known, `issues/etcd-timeout-transport-rw-timeouts-unused.md`), so the whole body after the handler's 10 s wait |
| `103 Early Hints` before `200` | the `200`'s body |
| `HEAD` (handler writes a body); `204` (`Write` returns `ErrBodyNotAllowed`) | 0 bytes |
| gzip bytes without `Content-Encoding` (the client's own `Accept-Encoding: gzip`) | the raw bytes (no decompression; `examples/premisefix/httpgzip`) |

Not attacked by this check, argued: a proxy (`ProxyFromEnvironment`) is excluded for the loopback-only
`netAddrLit` (`notes/axiom-review/http-boundary-fix.md`, `examples/premisefix/httpproxy`); a retried
request on a reused connection (`isReplayable`) is a second handler run of the same request, whose
writes are also in the protocol (`roundTripperOk`'s concern, `httpreplay`); the server's own statuses
are in every protocol (`srvOk`); `Content-Encoding` set canonically is excluded by `respHdrsOk`
(`httpgzip`). Concurrent readers of one body are `respReadAny`'s, outside these specs.

## Evidence

- `examples/axiomcx/readallresp/readallresp_test.go`; run
  `cd examples && GOTOOLCHAIN=go1.27.3 GOWORK=off go test ./axiomcx/readallresp/ -v -timeout 300s`
  (about 12 s; every handler bounded: waits at most 10 s, the test at most 20 s per case).
- Output of the run: `TestReadAllPrefix` PASS (59 subtests); `TestRawKeyContentEncoding` PASS (h1 and
  etcd: read `"hello"`, the handler wrote `1f 8b 08 …`); `TestRawKeyTransferEncoding` PASS (read
  `"hello"`, wrote `"5\r\nhello\r\n0\r\n\r\n"`); `TestRawKeyView` PASS (`Get("X-Foo") = "v"`);
  `TestCanonFramingKeys` PASS.
