# net/http's boundary and raw header keys (`respHdrsOk`, `reqOwn`; `hdrsCanon`)

2026-12-04, helper h19 of the #85 lead (`axiom` skill), branch `i85-rawkeys/2026-12-04` off `lean`
`ab78dfbda0`. Go: go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`), the examples module's etcd pin. Found while
reviewing #85 D1 (`ReadAll_resp_spec`'s prefix conjunct, branch `i85-readall/2026-12-04`,
`notes/axiom-review/http-readall-prefix.md` there). **Our boundary's bug**, not Go's or etcd's.

## What was reviewed

The header facts of `Proof/net/http/Boundary.lean` and the axioms that rest on them
(`Proof/net/http/Axioms.lean`):

- response side: `respHdrsOk` (through `hdrsReady`, the precondition of `respWrite_ok`,
  `respWriteHeader_ok`, `Error_ok` on an uncommitted writer), `RespHeader_ok` (lends the raw map,
  `hdrOwn`), and what the client concludes: `respRead_ok`, `ReadFull_resp_ok` (and D1's `ReadAll_resp_ok`)
  of the body, `srvView` of the headers (`roundTripperOk`'s post: `NewTimeoutTransport.wp_proof`,
  `rafthttp.NewRoundTripper.wp_proof`, `newStreamRoundTripper.wp_proof`);
- request side: `reqOwn` (the request being built, its map a raw `hdrOwn`), `NewRequest_ok`,
  `WithContext_ok`, and what the handler concludes: `reqAt`'s `reqHdrView` and the body it reads of `R.body`
  (`bodyRead_ok`, through `Serve_ok`/`handlerOk`).

## Verdict: false before the fix, on both sides; fixed (coordinator-E, #85 7421864836)

A header map is `hdrMap`: any `GMap` whose values are read-only slices. A program holding it (`hdrOwn`) may
store any key, `h["content-encoding"] = []string{"gzip"}`, as Go allows. The boundary tested such keys as
stored (`p.1 ∉ respNoKeys`; `hdrGet hs k` finds `kv.1 = canonKey k`), while Go writes a key as stored
(`Header.writeSubset`, `net/http/header.go:190-208`; the request's `Header.write` likewise) and the peer
canonicalizes it on reading (`textproto.Reader.ReadMIMEHeader`), with every lookup Go makes by the
canonical key. So (all in `examples/premisefix/httphdrcanon`, `TestRaw*`, PASS):

| side | raw key | what Go does | false claim |
|---|---|---|---|
| response | `content-encoding: gzip` (handler) | the client, having added `Accept-Encoding: gzip` (`transport.go:3021-3038`), decompresses (`transport.go:2599-2601`): reads `hello` of the handler's `1f 8b …` | `respRead_spec`, `ReadFull_resp_spec` (and D1's `ReadAll_resp_spec`): the reads a prefix of what the handler wrote |
| response | `transfer-encoding: chunked` | the server's `header.get("Transfer-Encoding")` (`server.go:1369`) misses it and frames with a `Content-Length`; the client dechunks: reads `hello` of `5\r\nhello\r\n0\r\n\r\n` | the same |
| response | `x-foo: v` | the client's `Header.Get("X-Foo")` is `v` | `srvView` (`hdrGet hs "X-Foo" = ""`) |
| request | `x-foo: v` (client) | the handler's `Get("X-Foo")` is `v` | `reqHdrView` (`hdrGet R.hdr "X-Foo" = ""`) |
| request | `transfer-encoding: chunked` | the server dechunks the client's body: the handler reads `hello` of the client's `5\r\nhello\r\n0\r\n\r\n` | the handler's body reads of `R.body` (`bodyRead_spec`) |

Other raw keys were tried and do no harm of this kind: a raw `content-length` or `host` duplicates Go's
own and the peer refuses the message (`400`, or the client's "multiple Content-Length headers"), which
the specs allow; a raw `transfer-encoding: identity` on a response makes the client fail
("unsupported transfer encoding"). A Lean counterexample was not built: the program is a whole client and
server over the boundary (`reserve`, `register`, `Serve_ok`, a handler assigning the raw key, a client
through `NewTimeoutTransport`, then `io.ReadFull` of one byte and a panic unless it is `0x1f`), each step a
`wp_apply` of an axiom etcd's proofs already use.

**No etcd result rests on the gap in fact**: every handler and client proved sets headers with
`Header().Set` (`respHdrsOk_hdrSet`, `respHdrsOk_set_raft`, `setPeerURLsHeader`, `createPostRequest`,
`streamReader.dial`), whose keys are canonical.

## The fix (applied)

- `hdrsCanon hs := ∀ p ∈ hs, canonKey p.1 = p.1`, with `hdrsCanon_nil` and `hdrsCanon_hdrSet` (needs
  `canonKey (canonKey k) = canonKey k`, `decide` for a literal key).
- `respHdrsOk` gains `canonKey p.1 = p.1` of each pair; `respHdrsOk_hdrSet`'s key hypothesis gains
  `canonKey (canonKey k) = canonKey k` (every caller's `by decide` proves it unchanged).
- `reqOwn r R` gains `⌜hdrsCanon R.hdr⌝`: `NewRequest_ok` gives `[]`, `WithContext_ok` and `RoundTrip`
  return the same `R`, and a client rebuilding it after `Header.Set` proves it by `hdrsCanon_hdrSet`
  (`createPostRequest`, `setPeerURLsHeader`, `streamReader.dial`; `checkPostResponse` drops it). A raw
  store into the map can no longer give back a `reqOwn`, so every request reaching `RoundTrip`, hence
  every `R` a handler sees through `reqAt`, has canonical keys.

Every change only adds a premise to what the axioms assume (or a conjunct to what `NewRequest_ok`
gives, true of `[]`); the axiom count and texts in `etc/tcb-baseline.txt` are unchanged.

## Why the fixed claim holds (`TestCanon*`, PASS, three clients: Go's `Transport`, etcd's `NewTimeoutTransport`, HTTP/2)

- With canonical keys Go's server and client see the framing and encoding headers they act on: a handler's
  `Content-Encoding` is excluded (`respNoKeys`); a handler's canonical `Transfer-Encoding: chunked |
  identity | gzip` and `Content-Length: 3 | 7 | x` give the client a prefix of what the writes reported, or
  no response (`gzip`: "too many transfer encodings"); a client's canonical `Transfer-Encoding` and
  `Content-Encoding` leave the body the handler reads unchanged (Go's client writes the transfer encoding
  from the request's fields, `reqWriteExcludeHeader`; the server does not decode a request's content
  encoding).
- `hdrGet` of canonical keys is Go's `Get`: `X-Foo`, `X-Etcd-Cluster-Id` read back as set, both ways.
- The canonical form is `textproto.CanonicalMIMEHeaderKey` as `canonKey` models it (stage 5e); HTTP/2
  lowercases keys on the wire and canonicalizes on reading, the same view.

Not covered: a header value's own transformations (trimming, `hdrValOk`) are as before; `respNoKeys`,
`reqTpKeys` and `srvKeys` unchanged.
