# The grpc model's lazy dial (F1, #81, 2026-12-04)

A fidelity bug in our own trusted model (`models/grpc`), found by the grpc track (#81, design approved
by coordinator-E, comment 7397069790, option (a)). Not a bug of grpc-go.

## The bug

grpc-go v1.84.0 connects eagerly when a ClientConn leaves idleness. `DialContext` calls `exitIdleMode`
(`clientconn.go:278-306`), which starts the resolver; its update goes to the balancer
(`resolver_wrapper.go:129-143`, `clientconn.go:807-870`, `balancer_wrapper.go:111`), and pick_first (the
default policy, and round_robin's child per endpoint through endpointsharding:
`balancer/roundrobin/roundrobin.go:50-53`, `balancer/endpointsharding/endpointsharding.go:137-145`)
calls `SubConn.Connect()` for its first address (`balancer/pickfirst/pickfirst.go:210-335`,
`startFirstPassLocked` `:370-378`, `requestConnectionLocked` `:508-535`). The subchannel dials and writes
the HTTP/2 client preface, then its SETTINGS frame, with no RPC (`clientconn.go:981-1000` `connect`,
`:1325` `resetTransportAndUnlock`, `:1489` `createTransport`; `internal/transport/http2_client.go:431`
`t.conn.Write(clientPreface)`, `:454` `WriteSettings`).

The model's `exitIdleMode` only built the resolver, and its wrapper only recorded the addresses: the
model dialed only for an RPC's attempt (`getTransportConn`). So a `DialContext` with no RPC wrote no
byte in the model, and `grpc.DialContext`'s proved spec (over the model) admitted programs that panic in
real Go: a raw listener at the target whose dialers' protocol admits no bytes (and which checks it with
a `panic`) reads 33 bytes from grpc-go (the 24-byte preface and a 9-byte SETTINGS frame header) and
panics, where the model's run never writes to it. The spec's statement asked nothing of the target's
protocol, since nothing in the model wrote to it before an RPC.

## The fix

1. **The model** (`models/grpc/model_clientconn.go`, `ccResolverWrapper.update` and the new
   `eagerDial`, a `MODEL:` note citing the lines above): each address an update newly reports is
   dialed at once by a goroutine (`dialAddr`: dial, insecure handshake, client preface out, the
   server's SETTINGS in, as an attempt's), the connection, if made, closed; at the model's choice
   (`modelChoose`) it dials again unless the wrapper is closed. Evidence: `models/internal/grpcdifftest`'s
   `TestDialContextConnects` (both builds: a raw listener reads the preface after a `DialContext` with
   no RPC; no connection after a `NewClient` with none), failing on the old model. `models/README.md`
   ("The connection management") and the choice-point table of
   `notes/axiom-review/grpc-g0-inventory.md` record it.
2. **The proof obligation**: every dial writes the client preface, so the address's dialer protocol must
   admit it: `ccDialOk a` (`∃ Pc Ps, addrProto a Pc Ps ∗ □ ∀ cn, Pc cn clientPrefaceBytes`), a premise
   of `ccResolverWrapper.update`, `UpdateState` and `ClientConn.exitIdleMode`, and of `grpc.DialContext`
   and `grpc.Dial` at their target (ledger, `notes/specs-only/ledger.md`). `NewClient` is unchanged: it
   never leaves idleness.
3. **The interim trust question** (option (a) of the design): a caller that holds only `grpcAddrAt a Svc`
   has the opaque `grpcCliPI Svc` as its dialers' protocol; the law `grpcCliPI_preface` (one axiom,
   true of the intended reading `grpcCliP Svc`, whose `grpcCliP_preface` is proved) lets it discharge
   `ccDialOk a`.

Status: see `notes/STATUS.md` and the branch `grpc-f1/2026-12-04`'s report for what has landed.
