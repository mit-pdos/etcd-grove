# Review: the server's own answers' bodies, `Proto.srvOk` narrowed (T4 of #85, 2026-12-04)

**Target.** The proposed narrowing of `http.Proto.srvOk` (`Proof/net/http/Boundary.lean:174`), trusted through
`Serve_ok` (whose promise to a client, via `RoundTrip`'s `□ ∃ w, resp R γk st w`, covers the answers no handler made
only because every registered protocol has `srvOk`: `httpProtoAtG`), and its consequence `raftProto`'s `/members`
clause without `st ∉ http.srvStatuses` (`rafthttp/Stream.lean:585`). Two texts:

1. the note's draft (`notes/bootstrap-imb-leg.md` §2 T4, branch `i85-imb/2026-12-04` at `75510910d1`):
   `srvOk P := (∀ R γk st w, st ∈ srvStatuses → srvBody st w → ⊢ P.resp R γk st w) ∧ ...` with
   `srvBody st w := ∃ t, w = decimal st ++ t`;
2. the replacement (`notes/axiom-review/t1-t4-draft.md`, "T4"): `(st, w) ∈ srvAnswers`, an exact list of ten
   (status, body) pairs.

Read against go1.27.3 `net/http` (`GOROOT/src/net/http/server.go`), on `lean` at `0386a3c8c4`. Interactions read:
`Serve_ok`, `mux_handlerOk_ok`, `Handle_ok`, `namesOnlyReq`/`namesOnlyOk`, `raftProto`/`raftProto_srvOk`/
`raftProto_resp_members`, `PeerHandlerDefs.dgProtoOk_raft`, etcd's peer handler (`etcdhttp/peer.go:108-123`) and
`bootstrap.wp_proof_dist`'s `bootRTOk` (`dist/S5Interim.lean`). By the `axiom` skill, for coordinator-E and Upamanyu
(#85 7404301648).

**Evidence.** `examples/axiomcx/srvbody/` (`go test`, go1.27.3, 2026-12-04, PASS): a real `http.Serve` (a zero
`http.Server` on a TCP loopback listener, as `Serve_spec`'s) driven with raw requests into every server-written error
path; the status, the exact body, and whether a handler ran.

| request | status | body |
|---|---|---|
| garbage request line; bad method token; bad version; bad / duplicate `Content-Length`; header without `:`; a TLS ClientHello; unparsable request URI; `\r\n` then EOF; an invalid header name or value (rejected by `textproto` first) | 400 | `400 Bad Request` |
| `HTTP/1.1` without `Host` | 400 | `400 Bad Request: missing required Host header` |
| `Host: a b`; a continuation line (folded into `Host`) | 400 | `400 Bad Request: malformed Host header` |
| `Expect: foo` (GET and POST) | 417 | *(empty; `Content-Length: 0`)* |
| a header or a request line over `MaxHeaderBytes` | 431 | `431 Request Header Fields Too Large` |
| `Transfer-Encoding: gzip` / `identity` / `gzip, chunked` | 501 | `Unsupported transfer encoding` |
| `HTTP/2.0` (not `PRI *`), `HTTP/3.0`, `HTTP/0.9` | 505 | `505 HTTP Version Not Supported: unsupported protocol version` |
| `PRI * HTTP/2.0` or `GET *` to a `ServeMux` | 400 | *(empty: the mux's, before routing)* |

and, not server-made: `Expect: 100-continue` (an informational `100`, then the handler), the HTTP/2 preface and an
`h2c` upgrade to a plain handler (served as HTTP/1.1 by the handler), `HTTP/1.0` without `Host` (the handler),
`Content-Length` with `chunked` (the handler), `OPTIONS *` (`globalOptionsHandler`: `200`, empty).

## Verdict

* **The note's draft: false of Go (as stated), not exploitable by a client of the model.** Two of the five statuses
  have bodies without the status digits: `417` (`sendExpectationFailed`, `server.go:2280-2296`: `WriteHeader(417)`,
  `finishRequest`, no body) and `501` (`server.go:2107`: `"HTTP/1.1 %d %s%sUnsupported transfer encoding"`: the
  digits are in the status line). The note misread the `501` format. And it misses `ServeMux`'s own `400` with an
  empty body for a request for `*` (`server.go:2910-2915`), which `mux_handlerOk_spec` does not state: today it is
  covered by the present `srvOk` (every body at `400`), so the draft would have made `mux_handlerOk_ok`'s intended
  reading false for the preface request `PRI *` (which `namesOnlyReq` admits). No counterexample program: the only
  client of an HTTP address in the model is `RoundTrip` (raw net code writes nothing there, `httpCliP` opaque), and
  no spec builds a request with `Expect` other than `100-continue`, an unsupported transfer coding, or the target `*`
  (`NewRequest_spec`: `GET`/`POST` to a path starting with `/`; Go's client never sends `Transfer-Encoding: gzip`);
  the `417`'s empty body is a prefix of any body. Still a false trusted statement, so not taken.
* **The replacement `srvAnswers`: survives.** Every server-written path of a zero `http.Server` on a TCP listener in
  go1.27.3 is in the list, and each was measured.

## Attacks tried on `srvAnswers`

1. **Another server-written body at a listed status.** Every write the server makes without a handler, found by
   reading (`grep` of `Fprintf(c.rwc`, `WriteString`, `WriteHeader(Status`, `statusError{` in `server.go`): the four
   `Fprintf`s of `conn.serve` (`2094`, `2107`, `2115`, `2119`), the TLS one (`1999`), `sendExpectationFailed`
   (`2294`), the `100 Continue` (`1002`), `ServeMux`'s `*` (`2914`), `globalOptionsHandler` (`4187`), the mux's
   404/307/405 (`2394`, `2743-2779`). `statusError` has two constructors, `505` "unsupported protocol version" and
   `badRequestError` (four reasons): all in the list. Failed.
2. **TLS** (`"Client sent an HTTP request to an HTTPS server.\n"` at `400`): only on a `*tls.Conn`; `Serve_spec`'s
   listener is `httpListenerAt l a P`, the net extension's TCP listener. A ClientHello to the plain server is a parse
   error (`400 Bad Request`, measured). Failed.
3. **HTTP/2** (its `431` body `<h1>HTTP Error 431</h1>...`, `RST_STREAM`s): a zero `http.Server`'s `protocols()`
   (`server.go:3658-3690`) has no unencrypted HTTP/2, so `maybeServeUnencryptedHTTP2` is never taken; the preface
   reaches the handler as `PRI *`, an `Upgrade: h2c` is served as HTTP/1.1 (measured). `GODEBUG` can only disable
   HTTP/2. Failed.
4. **`Expect: 100-continue`**: the server writes an informational `100 Continue` (never a final status) when the
   handler reads the body, then the handler's answer; Go's `Transport` skips `1xx` (and `respWriteHeader_spec`
   allows no `1xx` final). Not server-made at a listed status. Failed.
5. **Hijacked connections**: the server never hijacks; a handler cannot in the model (no spec of
   `http.Hijacker`: a call is stuck). Failed.
6. **Handler panics, `ErrAbortHandler`, shutdown, timeouts**: no answer, or the handler's bytes cut (a prefix).
   A zero `http.Server` has no timeouts. Failed.
7. **A server-made answer read as a different request's**: Go's client does not pipeline; the error paths run only
   at a request boundary; and `srvOk` is for every `R`. Failed.
8. **`GODEBUG=httpmuxgo121=1`**: the `*` check precedes the `use121` dispatch (`server.go:2910`). Same answer. Failed.
9. **Cross-world**: `srvOk` is a pure proposition about a protocol; no entailment from heap cells. Not applicable.

## Interactions

* **`Serve_ok`**: its statement is unchanged; what it promises a client of an unlisted answer becomes stronger (the
  protocol need only admit the listed bodies), which is exactly the claim measured above.
* **`mux_handlerOk_spec`**: covers the mux's `404` and `307` by its premise; its `400` to `*` is in `srvAnswers`
  (entry `(400, "")`), its `405` arises only with method patterns, which `litPathPat` excludes. Sound with the list,
  unsound with the note's draft (above).
* **`raftProto`**: with the clause keyed on method and path only, every answer to `GET /members` must be
  `membersBodyOk`: the server's (`membersBodyOk_srvAnswers`, decided: no body starts with `[`), the mux's (`404`,
  `307`: `membersBodyOk_notFound`, `_redir`), etcd's members handler (`etcdhttp/peer.go:108-123`: JSON of
  `Members()`, or `http.Error(w, "bad path", 400)`, unreachable at that path, `"bad path\n"`), `/` (`http.NotFound`).
  So the peer handler's trust statement (`NewPeerHandlerDist`) stays true; `raftProto_srvOk` is reproved (checked to
  elaborate), `raftProto_resp_members` loses its premise, `dgProtoOk_raft`'s `show` drops it.
* **`bootstrap.wp_proof_dist`'s `bootRTOk`**: it carries `httpProtoAtG a (raftProto ...)`; with T4 the members clause
  holds at every status, which is what `getClusterFromRemotePeers` needs (it never reads the status). Nothing else
  of the bootstrap contracts reads `srvOk`.

**Caveats.** (C1) Exactness: the list is go1.27.3's text; a toolchain bump re-runs the test (it fails on any new or
changed body). (C2) `globalOptionsHandler`'s `200` to `OPTIONS *` is a server-made answer outside `srvStatuses`
that no protocol is asked to admit (pre-existing; unreachable: no spec builds an `OPTIONS` request).
