# grpc's preface at any address (#84 S3's axiom review, 2026-12-04)

Finding F of the axiom review of #84 S3 (the HTTP registry on the net extension, branch `s3-registry/2026-12-04`).

**The hole.** #84 S3 makes `http.httpListenerAt l a P` a definition, `netListenerOpen l a ∗ httpProtoAtG a P`, with
no `addrClaim a` (open point O-3 of `notes/net-http-multimachine-axioms.md`): a program may serve HTTP at any valid
address it sets with `http_set_proto`. `Serve_ok` promises the handler `□ P.req R` of every request it is given.
`grpc.DialContext`'s spec has no premise on its target beyond a numeric passthrough string, and grpc's model
connects lazily, but real grpc-go (v1.84.0) leaves idle mode at `Dial`: its transport dials the address and writes
the HTTP/2 client preface `PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n`. Go's HTTP/1 server (no h2c) parses it as a request of
method `PRI` and hands it to the handler. A protocol with `P.req R := R.meth ≠ "PRI"` met `srvOk` and
`namesOnlyOk` (then a `POST` or a `GET`), so a handler relying on it was proved not to panic and panics
(`examples/axiomcx/grpcpri/`, `go test`: 6 of 6). The preface's bytes are outside the net extension, so the opaque
`httpCliP P` does not constrain them.

**Fixes.**
- **F2 (the HTTP case; approved by coordinator-E, #84 7397025787; done on `s3-registry/2026-12-04`):**
  `http.namesOnlyReq` admits a `PRI` (`R.meth = POST ∨ GET ∨ PRI`, the header condition unchanged), so every
  address's HTTP protocol admits the preface's request with no premise (`Proto.namesOnlyOk`, inside
  `httpProtoAtG`). `raftProto` already admits it (its premises need `POST` or `GET` and `X-Etcd-Cluster-ID`).
- **F1 (the root cause, #81's, #81 7397034428):** grpc's model should send its preface at `DialContext`, as real
  grpc does. It predates #84: before S3 a grpc client could dial an address served by `http.register` too
  (`addrClaim` excluded foreign processes, not the program's own grpc dialer). Recorded as a known gap in
  `addrsUnclaimed`'s docstring (`Proof/runtime/Start.lean`).

**Agreement** (the same review): sound with no injectivity law on `httpCliP`/`httpSrvP`. A client's guarantees come
only from the `httpProtoAtG a P` the start or `reserveAddr` set, never from a free `P`; the opaques' docstrings
(`Proof/net/http/Boundary.lean`) state the obligations.
