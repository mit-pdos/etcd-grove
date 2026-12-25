# `(*http.Server).Serve` and `(*grpc.Server).Serve` over a listener of any type

T2a and T2b of `notes/real-startup-plan.md`, 2026-12-24. By the session that wrote the texts. An independent review refuted the
first version (below, "What an error of a connection may be"). A second one, of the repaired version, found no false triple
that a proof can reach, the limit below ("`(*response).ReadFrom`") and grpc's `PassServerTransport`. A third one refuted that version for
http (below, "A `Read` that failed keeps failing"); the text here is the repair, not reviewed yet.
Go: go1.27.3, grpc v1.84.0. Texts: `ServerServe_implOk` (`Proof/net/http/AxiomsCore.lean`), in place of `Serve_implOk`;
`grpc.Server.Serve.wp_proof`, its text unchanged, its precondition `grpcServeTok` with a third case, `grpcServeTokLis`.

Method: every use the two servers make of the listener and its connections was read in the source and matched with a clause of
the contract (`Proof/net/ListenerOk.lean`, whose header is the list). A use with no clause is a way to a panic.

## Panics found, now excluded by the contract

| what a listener could do | effect | clause |
|---|---|---|
| `SyscallConn()` of the listener returns `nil, nil` | grpc's `Serve` panics (`server.go:933`, `channelz.GetSocketOption`, always called) | `lisSharedOk` |
| `ReadOnReady` of a connection panics | grpc panics (`internal/transport/http_util.go:432`) | `connOptOk` |
| `PassServerTransport` of a connection panics (the second review) | grpc panics (`server.go:1014`); only a type inside grpc can name its parameter's type | `connOptOk` |
| an error of `Read` has an `Unwrap` that panics | a handler that calls `errors.Is` on a body's error panics; the axioms of the body say it does not | `connErrOk` |
| `RemoteAddr()` is not the connection's | http's `RemoteAddr` need not be ASCII, grpc's `peer.Peer` need not hold a `*net.TCPAddr`; the handlers' contracts say so | `connAddrsOk` |

The first three have a Go test that panics in the real server or a handler of it (`examples/stdlib/servelis`). The last is by
reading. `PassServerTransport`'s is the reviewer's, not kept here: its type must be inside grpc's module.

## What an error of a connection may be

The first version let `Read` return any error that `netErrOk` allows, and bytes after any error. Four connections that lose and
add no byte met it, and each makes the real server break what its axiom says, or, the last, would say of a handler that copies
to its response writer (`examples/stdlib/servelis/errors_test.go` and `failedread_test.go`):

| the connection | the server | now excluded by |
|---|---|---|
| `Read` returns `0, io.EOF` inside a body, then the rest (the independent review) | http takes the body for ended, finds nothing to drain, and parses the rest as a request nobody sent (`transfer.go`, `(*body).readLocked`, `Close`) | `connReadOk`: `io.EOF` is final |
| `Read` returns an `http2.StreamError` (the independent review) | grpc resets that stream and goes on (`http2_server.go:656-673`); the client retries a refused stream; one `Invoke`, two runs of the handler | `connErrOk`: an `*net.OpError` |
| `Read` times out inside the header, and the next `Read` succeeds with no deadline set between (the third review) | http's header parser drops the error and takes the partial line for a whole one: a handler gets a request nobody sent | `connReadOk`: a failed `Read` keeps failing (next section) |
| `Write` of the type's own fails once, `ReadFrom` is the `*net.TCPConn`'s | http's `(*response).ReadFrom` ignores the flush's error and copies the body: the client reads it as the response | this connection by `connOptOk` (`ReadFrom` comes with `Write`), **the effect not**: the section on `ReadFrom` |

Errors are listed by what is allowed, not by what is excluded: `io.EOF` from `Read`, else an `*net.OpError` of net's own, as a
`*net.TCPConn` returns. A connection type with errors of its own (TLS) does not meet the contract; allowing one means reading
the servers again. What was read, by operation:

* `Read`, grpc: the preface and the first frame (`http2_server.go:315-340`): every error closes. After them, every error but an
  `http2.StreamError` value closes: a pointer to one, one wrapped with `%w` (`err.(T)`, not `errors.As`), an
  `http2.ConnectionError`. `connError` is unexported, and asserted only of the frame parsers' errors.
* `Read`, http: between requests every error ends the connection, some after a 400 answer (`isCommonNetReadError`); in a body, the
  count of the bytes left is kept over an error, the chunked reader keeps its first error, and a body not read to its end
  closes the connection; the background read ignores a timeout it caused, and cancels the request's context for the rest.
* `Write`: http's `bufio.Writer` and grpc's `bufWriter` keep the first error and write no more. grpc wraps the error (`ioError`)
  before anyone asks its type. grpc's `loopyWriter` then stops and leaves the connection to the reader: a handler may still run,
  and its client waits. Only http's `ReadFrom` goes round the buffer (its section below).
* `Accept`: `Temporary()` true is retried, any other error returned; the axioms say nothing of the error returned.
* `Close`, the deadline methods: the errors are ignored. A deadline that was not set, or not taken back, only changes when
  `Read` and `Write` fail; a call of `SetReadDeadline` or `SetDeadline` that failed counts as a call (above).

## A `Read` that failed keeps failing

`connReadOk`: after an error no `Read` returns a byte until the server has called `SetReadDeadline` or `SetDeadline`, and only the server may call these
two (`rdlLaws`: an exclusive right that counts the calls). A `*net.TCPConn` behaves so: the runtime keeps an expired deadline expired until it is set again.

Why http needs it. `bufio.(*Reader).ReadLine` returns the part of a line it holds with a `nil` error, and `net/textproto` drops the errors of its `Peek(1)`, its
`Peek(2)`, `skipSpace` and `upcomingHeaderKeys`. The parser then reads on. It cannot end a header without reading a `\n`, so if that next `Read` fails too, the parser
returns the error; if it succeeds, the rest of the cut line is the next line.

Why it is enough. http calls the two methods between requests, before it reads a request's header and body, and inside a request in `startBackgroundRead` (`server.go:741`),
which runs only once the body has ended (an `io.EOF` of the connection is final, so no failed `Read` precedes it). After an error it calls them only

* in `abortPendingRead`, which takes back the background read's own deadline; that read's one byte is kept;
* before it reads the next request, when what it read before was whole: a body whose read failed ends the connection (`(*body).didEarlyClose`).

grpc needs less: every error of `Read` closes the transport, and it reads frames with `io.ReadFull`, which drops no error.

**Limit: full-duplex mode.** After `(*response).EnableFullDuplex`, a failed read of a chunked body's trailer leaves `didEarlyClose` false: the server sets a new deadline and reads
the connection on, on a plain `*net.TCPConn` too (`failedread_test.go`). A handler that calls `(*response).SetReadDeadline` can clear the error as well. The axiom says nothing
about handlers that reach either method: neither has a translation, model or spec, and `etc/response-readfrom-check.py` fails if one appears.

**Who does not meet it.** A type that sets a read deadline of its own before each `Read`: etcd's `timeoutConn` with a read timeout, so its peer listener as `embed` builds
it (5s). There the wrong request is real: `issues/etcd-peer-read-timeout-truncated-header.md`. (2026-12-25: so until the fork's 886590a69, which keeps a `Read`'s error until the
deadline is set again. With it the listener meets the contract: `transport.NewListenerWithOpts.spec`.)

## `(*response).ReadFrom`: a limit, not excluded

`(*response).ReadFrom` (go1.27.3 `server.go:609`) flushes the header, ignores the error, and calls the connection's `ReadFrom`.
If the header's write fails and the next one succeeds, the client reads the body's bytes as the response. A write deadline that
has passed and is then cleared does that, and the contract lets any thread set the write deadline at any time, as Go does. Two
connections that meet the contract (`examples/stdlib/servelis/readfrom_test.go`, 20 of 20 runs):

* the plain `*net.TCPConn`, its write deadline past when accepted, cleared by another goroutine;
* a wrapper whose `Write` sets a past deadline and forwards, and whose `ReadFrom` clears it and forwards (the second review
  proved in Lean that it meets `connMethodsOk`).

So the axiom says nothing about a handler that reaches this method. It is not false, because no proof runs the method:

* No class gives its table entry: `response` has it in its method set (`Code/net/http/chunk2.lean`, and `Net/`'s), with no
  `MethodUnfold`; no axiom or spec names it. A call through `io.ReaderFrom` or `io.Copy`'s translated body resolves to that entry.
* `io.Copy.spec`: `typeSetContains td ReaderFrom.ty = false`. `io.CopyN`'s two specs: `writerPlain`. The others are of a
  destination that is `io.Discard` or a file. `io.CopyBuffer` has no spec, and no axiom names any of the three.
* `http.ServeContent`, `ServeFile`, `ServeFileFS`: a name, no entry. `httputil.ReverseProxy`: not translated.
  `bufio.Writer.ReadFrom`, `bufio.Reader.WriteTo`: in the method sets, no entry.
* `Write` and `Flush` go through the buffer: a handler that calls only these gives no response there (same test file).

`etc/response-readfrom-check.py` (in `etc/gates.sh`) walks the elaborated constants of every environment and fails on a table entry of one of the
methods or of a function that passes its response writer to them, and on an axiom, `opaque`, class field or `sorry` that claims something of those, of `io.Copy` and
its like, or of an unknown method of an unknown type, however it is spelled. The functions it looks for are a list made by hand from go1.27.3: an axiom on another function that
reaches `ReadFrom` inside its Go body is not seen.

`connOptOk`'s clause that `ReadFrom` comes with the `*net.TCPConn`'s `Write` excludes only a `Write` of the type's own that
fails by itself. No soundness argument needs it while the limit stands. It is kept because it asks more of a listener, so the
axiom claims less, and etcd's types meet it.

## `(*http.Server).Serve`

* `Accept` fails: a temporary `net.Error` is logged and retried after a sleep, any other returned.
* Another thread closes `l`: `Accept` fails. For `*net.TCPListener` that is `http-serve-close.md`. For another type the contract
  says only that `Accept` returns.
* `s.trackListener`, `s.trackConn`: maps keyed by pointers that `Serve` allocates, so no key is compared by a type's own `==`.
* The configuration (`httpSrvCfgOk`). `BaseContext`, `ConnContext` returning `nil` panic, so they are `nil`; so are `ConnState`,
  `TLSNextProto`, `TLSConfig`, `Protocols`. Timeouts only set deadlines. `HTTP2` is read by HTTP/2 connections only: there is
  none without TLS or `Protocols`; `configureHTTP2` with an empty TLS configuration returns `nil` (`http2.go:52`,
  `internal/http2/server.go:151`).
* The logger: `ErrorLog` with `isDiscard` set returns before it touches its writer (`log/log.go:202`). A logger with a writer
  that panics would make `Serve` panic, and `log.ownLogger` hides the writer, so the premise is the flag.

Not covered: with `ErrorLog` `nil`, `Serve` logs through the standard logger, and a program that gave it a panicking writer
(`log.SetOutput`) makes `Serve` panic. `Serve_implOk` had the same gap.

The server's memory is `Serve`'s for good: a program that calls `srv.Shutdown` or `srv.Close` has no proof from this text.

## `(*grpc.Server).Serve`

* The key of `s.lis` is a `*listenSocket` in Go, the listener in this repository's model: the contract has `l == l` not panic.
* `rawConn.(*net.TCPConn)` (`SetTCPUserTimeout`): another type is skipped.
* `Accept` fails: retried if it has `Temporary() == true`, else returned.

## What the claims rest on

* For a `*net.TCPConn`: decision D27 of the net extension (v3.6), that an expired read deadline stays expired (`notes/net-sticky-read.md`).
* The seals of `Proof/net/ListenerServe.lean` and `Proof/net/ListenerOk.lean`, checked by `etc/import-all-check.py` only.
* The witness (`ServerServe_implOk_witness`) returns an error at once: it shows that the statement has a model, nothing about
  serving. grpc's axiom has none, as before.
