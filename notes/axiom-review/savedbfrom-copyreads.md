# Non-author review: #88 F1's fix (`SaveDBFrom`'s WriteTo-free premise; `http.bodyStream`'s no-`WriteTo` clause)

Branch `i88-savedb-f1`, commit `c1b9da97fc` (diff `d34a6b933e..c1b9da97fc`). Reviewer: non-author subagent,
2026-12-06. Read-only on the repository: no commits, no posts, no Lean run (the Lean side is not built,
here or by the author: "draft, unbuilt"). I read the diff and the Go code at go1.27.3
(`/root/go/pkg/mod/golang.org/toolchain@v0.0.1-go1.27.3.linux-amd64/src`) and at the etcd fork's pin
(`github.com/upamanyus/etcd/server/v3@v3.0.0-20261205215301-a86c6b48653c`). I ran Go tests (go1.27.3, the pin,
`examples/go.mod`'s replaces) (committed as `examples/axiomcx/srvbodytypes` and `examples/axiomcx/savedbcopyreads`):
- `srvbody/`: the server's body types (target 1);
- `syscallconn/`: the counterexamples to the restated `SaveDBFrom` (target 2).

Each directory keeps its test output in `test-output.txt`.

## Verdicts

| Axiom | Verdict |
|---|---|
| `http.bodyStreamRead_ok` (`bodyStreamRead_spec`: the post now claims "no `WriteTo` once `r ++ ys ≠ []`") | **OK.** True of go1.27.3. I read every body the server hands a handler, and checked them by test on HTTP/1.0, HTTP/1.1 and HTTP/2 over TLS and h2c. Only `http.noBody` has a `WriteTo`, and it never yields a byte (F0). |
| `http.Serve_ok` (`Serve_spec`, via `handlerOk`/`reqBody`) | **OK; unchanged in strength.** `reqBody` hands the handler `bodyStream rd Pre Φ []`. At `r = []` the new clause is vacuous, so `Serve_ok` claims nothing new. The claim comes from `bodyStreamRead_ok` (above). |
| `snap.Snapshotter.SaveDBFrom.wp_proof` (restated: pre gains `methodSet ri.ty !! "WriteTo" = none`) | **FALSE (semantically refuted: Go tests panic; Lean side not built).** The `WriteTo` gap is closed. But `io.Copy`'s other fast path, `*os.File.ReadFrom`, calls the source's **`SyscallConn`** method. It does so directly, and also after unwrapping an `*io.LimitedReader`. For a stream socket it then splices from the socket and never calls `Read` (F2). |
| `http.mux_handlerOk_ok`, and the handler specs taking `reqBody` as a hypothesis (`peerMembersHandler`, `peerMemberPromoteHandler(Raft)`, `raftSwap`, `snapshotHandler` (proved)) | **OK.** `reqBody` sits on the hypothesis side, where the stronger `bodyStream` only weakens what a handler must show. The mux passes `rd` through unchanged (F3). |
| `http.ReadFull_stream_ok` | Proved (a theorem): not trusted. Its proof re-establishes the pure part from the post of `bodyStreamRead_ok` (`exact Hpre`), which now has three conjuncts. The `Hpre.2 → Hpre.2.1` edit looks right; the build will tell. |

**Does a finding refute a target?** Yes, target 2. The restated `SaveDBFrom` axiom is still false (F2).
Targets 1 and 3 hold.

## F0 (target 1): the `bodyStream` clause is true of go1.27.3's server

**Where Go makes the body.** Every value Go's server puts in a handler's `Request.Body`:

| Body | Where | Methods (pointer and value receivers) |
|---|---|---|
| `*http.body` (Content-Length, chunked, HTTP/1.0 read-to-close) | `net/http/transfer.go:576,581,586` | `Read`, `Close`, and unexported ones (`transfer.go:847-1066`) |
| `http.NoBody` (no length, `Content-Length: 0`) | `transfer.go:574,579,589` | `Read`, `Close`, `WriteTo` (`http.go:190-196`) |
| `*http.expectContinueReader` (`Expect: 100-continue`, `ContentLength != 0`) | `server.go:2126-2131` | `Read`, `Close` (`server.go:994,1011`) |
| `*http2.requestBody` (HTTP/2, TLS ALPN or unencrypted) | `internal/http2/server.go:2205,2223` | `Read`, `Close` (`:2443-2470`) |

**No wrappers.**
- The HTTP/2 bridge passes the body through unwrapped (`net/http/http2.go:122,147`).
- `unencryptedHTTP2Request` and `initALPNRequest` only replace a `nil` body by `NoBody` (`server.go:2217-2221`,
  `:4219-4221`).
- `*maxBytesReader` (`Read`, `Close`: `request.go:1234,1276`) appears only through `MaxBytesHandler`
  (`server.go:4312`) or a handler's own call: the server never applies one.
- `net/http` has exactly one `WriteTo` method: `noBody`'s.

**Go test.** `srvbody/srvbody_test.go` sends requests to `http.Serve(l, h)` and to HTTP/2 servers, reads one byte in
the handler, and records the body's dynamic type. It checks for `io.WriterTo`, `syscall.Conn` and `*io.LimitedReader`.
Results (go1.27.3):

```
content-length               *http.body                   read=1 WriteTo=false SyscallConn=false LimitedReader=false
chunked                      *http.body                   read=1 WriteTo=false SyscallConn=false LimitedReader=false
expect-100 content-len       *http.expectContinueReader   read=1 WriteTo=false SyscallConn=false LimitedReader=false
expect-100 chunked           *http.expectContinueReader   read=1 WriteTo=false SyscallConn=false LimitedReader=false
empty (no length)            http.noBody                  read=0 WriteTo=true  ...
content-length 0             http.noBody                  read=0 WriteTo=true  ...
chunked empty                *http.body                   read=0 WriteTo=false ...
HTTP/1.0 content-length      *http.body                   read=1 WriteTo=false ...
h2 TLS *strings.Reader       *http2.requestBody           read=1 WriteTo=false ...
h2 TLS *bytes.Reader         *http2.requestBody           read=0 WriteTo=false ...
h2c prior knowledge          *http2.requestBody           read=1 WriteTo=false ...
```

So no handler can see a body with `WriteTo` after reading at least one byte. The `r ≠ []` guard is exactly what
`NoBody` needs: it returns `(0, io.EOF)`, so `bodyStreamRead_spec`'s `sint.Z n = ys.length` forces `ys = []`.

**The Lean side.**
- `methodSet` (`GoTypeFns.methodSet`, Perennial `GooseLang/Lang.lean:423`; `Golang/Defn/MethodSet.lean`) is
  `go/types.NewMethodSet`'s: `*T`'s set contains the value- and pointer-receiver methods.
- So `methodSet (PointerType http.body.ty) !! "WriteTo" = none` agrees with Go. For a type the model leaves
  unconstrained (an untranslated package), the clause adds a fact that is true of Go.
- `bodyStreamRaw` is opaque. `bodyStream` is produced only by `Serve_ok` (at `[]`) and kept only by
  `bodyStreamRead_ok` and the proved `ReadFull_stream_ok`. So the clause cannot be attached to another reader.
- In the tree (all parts included), `bodyStream`/`bodyStreamRaw` appear only in `Proof/net/http/{Boundary,Axioms}.lean`,
  the `SaveDBFrom` spec's docstring, and `snapshotHandler.ServeHTTP`'s proof.

**Satisfiable for etcd's caller.** `rafthttp/http.go:228,279` (pin):
- the decoder reads the frame from `r.Body`;
- then `SaveDBFrom(r.Body, …)` gets the same value.

The proof's `bodyStream_noWriteTo` at `msgFrame bs ≠ []` matches that order.

## F2 (target 2, refutes): `io.Copy` → `*os.File.ReadFrom` calls `SyscallConn` and splices

**The Go path.**
1. `SaveDBFrom`: `f, err := os.CreateTemp(s.dir, "tmp")`; `n, err = io.Copy(f, r)` (`etcdserver/api/snap/db.go:42,47`
   at the pin). `f` is an `*os.File`, not in append mode.
2. `io.copyBuffer`: with `WriteTo` now excluded, the next check is `if rf, ok := dst.(ReaderFrom); ok { return
   rf.ReadFrom(src) }` (`io/io.go:414`).
3. `(*os.File).ReadFrom` → `f.readFrom(r)` (`os/file.go:175-183`) → `copyFileRange`, then `spliceToFile`
   (`os/zero_copy_linux.go:42-57`).
4. Both start with `tryLimitedReader(r)` (`os/zero_copy_posix.go:26-36`): an `*io.LimitedReader`'s `R` replaces `r`.
   With `N <= 0` they return `(0, handled)` without reading.
5. `copyFileRange` takes an `*os.File` source (`:100`). `spliceToFile` calls `getPollFDAndNetwork(r)`
   (`zero_copy_linux.go:68`), which asserts `r.(syscall.Conn)` and **calls `sc.SyscallConn()`** (`:124-129`).
   - If the `RawConn` returned is a real stream socket's, `poll.Splice` copies from the socket's descriptor to the
     file. `r.Read` is never called.

So two things happen that `streamReaderOk`, which specifies only `Read`, does not cover:
- a user method other than `Read` runs, which may panic;
- bytes that are not the stream's reach the file.

**The Go programs** (`syscallconn/syscallconn.go`, `syscallconn_test.go`; all pass, i.e. each run panics,
deterministically):

```
=== RUN   TestSyscallConnPanic
    syscallconn_test.go:18: panic: SyscallConn called by SaveDBFrom
=== RUN   TestLimitedPanic
    syscallconn_test.go:18: panic: SyscallConn called by SaveDBFrom
=== RUN   TestSplice
    syscallconn_test.go:18: panic: saved file is not the empty stream
    syscallconn_test.go:48: saved file: "NOT THE EMPTY STREAM: any bytes, e.g. a bbolt image of txid 2^61"
PASS
```

1. **`RunPanic`: `SaveDBFrom(P{}, 1)`.**
   - `P` has two methods: `Read`, which returns `(0, io.ErrUnexpectedEOF)`, and `SyscallConn`, which panics. It has no
     `WriteTo`.
   - This is the earlier review's `Panicky` with `WriteTo` renamed. Its Lean plan carries over unchanged:
     `Φ := fun _ => False` (the premise vacuous), `Pre`, `Src`, `img` trivial, `r0 := []`, `T := 0` (`preceipt_zero`).
   - The new pure premise holds: goose emits `P`'s `MethodSetIs` = {`Read`, `SyscallConn`}, so `!! "WriteTo" = none`
     is provable.
   - Perennial translates `syscall` (`Perennial/Code/syscall.lean` has `RawConn`), so the method's signature should
     translate. Not checked by a translation run.
2. **`RunLimited`: `SaveDBFrom(&io.LimitedReader{R: P{}, N: 1<<20}, 1)`.**
   - `*io.LimitedReader`'s method set is {`Read`}: no `WriteTo`, no `SyscallConn`.
   - `os` unwraps it anyway and calls `P.SyscallConn`.
   - So a premise that only lists forbidden methods on the outer type is not enough.
3. **`RunSplice`: `SaveDBFrom(S{c}, 1)`.**
   - `S.Read` returns `(0, io.EOF)`, the empty stream, so `Φ := (· = [])`, `D := ∅`.
   - `S.SyscallConn` returns a Unix stream socket's (`c`, one end of a `socketpair`). The peer has written `X` and
     closed.
   - The saved file is `X`, not `[]`. This is the same receipt hole as the earlier `RunEmpty` (`WriteTo`), now
     without `WriteTo`. With `X` an image of txid `2^61` it mints `⧖ 2^61` from `T := 0`.
   - The triple can quantify over `c`, since `S.Read` never touches it.
   - The Lean side would need the `savedbrcpt` plan's steps; program 1 is the cheap counterexample.

**Negative or oversized `n` (checked, no gap left once F2 is closed).**
- On the remaining path, `genericReadFrom` → `io.Copy(fileWithoutReadFrom{f}, r)` (`os/file.go:204-206`; its
  ambiguous `ReadFrom` selector hides both, so `dst.(ReaderFrom)` fails) → the `Read` loop (`io/io.go:432-`).
  - `nr < 0` is ignored (`if nr > 0`), so `written` stays at least 0.
  - `streamReaderOk` admits `n = -1` (`sint.nat (-1) = 0`, `ys = []`), and Go does no harm with it.
  - An oversized `nr > len(buf)` would panic Go (`buf[0:nr]`). But `streamReaderOk`'s `p ↦* (ys ++ zs)` with
    `ys.length = sint.nat n > xs.length` contradicts the slice's length (`ownSlice_len`), so the contract excludes it.
- The `*io.LimitedReader` check at `io/io.go:419` only sizes the buffer.
- `copyFileRange`'s other case, `fileWithoutWriteTo`, is unexported to `os` and unreachable as a source here. An
  `*os.File` source has `WriteTo` (`os/file.go:265`), so the new premise already excludes it.

**Proposed restatement (not applied; a trusted statement, so the owner decides).**

The `SaveDBFrom` pre's pure fact becomes:

```lean
⌜∀ ri : GoInterfaceOk, rd = GoInterface.ok ri →
   methodSet ri.ty !! go!"WriteTo" = none ∧ methodSet ri.ty !! go!"SyscallConn" = none ∧
   ri.ty ≠ go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty⌝
```

- With this, go1.27.3/linux's `io.Copy(*os.File, r)` calls only `r.Read`. I traced every branch above: `WriteTo`,
  `ReadFrom` → `tryLimitedReader`, `copyFileRange`'s `*File`, `spliceToFile`'s `syscall.Conn`, `genericReadFrom`.
- `http.bodyStream`'s clause gets the same three conjuncts under `r ≠ []`. go1.27.3's server bodies meet all three,
  and the test above checks each. `NoBody` too, but for `WriteTo`.
- `bodyStream_noWriteTo` and the `ServeHTTP` step change only in the conjunct count.
- A docstring for the trusted fact should cite `os/zero_copy_linux.go:42-68,124-129` and
  `os/zero_copy_posix.go:26-36`. The method-set form is tied to go1.27.3's `os` on Linux; an `os` that inspects more
  interfaces would need the premise revisited on a toolchain bump. A narrower, more robust alternative: state the
  premise as "the dynamic type is one of the server's body types", though that names `net/http` internals in an
  etcd spec.

## F3 (target 3): other statements reached by `bodyStream`

- **`Serve_ok`**: produces `bodyStream rd Pre Φ []`; the clause is vacuous at `[]`. No change in what it claims.
- **`bodyStreamRead_ok`**: the one strengthened claim. True (F0).
- **`ReadFull_stream_spec`**: proved over `bodyStreamRead_ok`; its pre and post use `bodyStream` symmetrically.
- **`mux_handlerOk_ok`**: `reqBody` occurs in the registered handlers' `handlerOk` (hypothesis) and in the mux's
  (conclusion), with the same `rd`. Go's `ServeMux` does not touch `Request.Body`. No new claim.
- **Handler specs taking `reqBody`** (`etcdhttp/peerMembersHandler__ServeHTTP`, `peerMemberPromoteHandler__ServeHTTP(Raft)`,
  `restart(N)/raftSwap`): hypothesis side only; a stronger hypothesis weakens them.
- **Parts** (`RaftNoAx/`, `RaftTla/`, `RaftWitness/`, `WalTester/`, `PorcupineDag/`, `SpecPlan/`): no occurrence
  of `bodyStream` or `reqBody`.

**Related, outside the diff (not tested): `http.streamHas`, the client side.** It excludes only `WriteTo`, like this
fix. On the client, `transferWriter.writeBody` (`net/http/transfer.go:346-385`) copies a Content-Length body as
`io.LimitReader(body, CL)` into the connection's `*bufio.Writer`. The path from there:
- `bufio.Writer.ReadFrom` → `persistConnWriter.ReadFrom` (`transport.go:2147`) → `io.Copy(*net.TCPConn, …)` →
  `TCPConn.readFrom` → `sendFile` (`net/sendfile.go:28-45`).
- `sendFile` unwraps the `LimitedReader` and calls `body.SyscallConn()`, the same gap.
- A body of unknown type from `NewRequest` has `ContentLength == 0`, so it is sent chunked. The `chunkedWriter` has
  no `ReadFrom`, so that path is `Read`-only.

So this matters only if some spec lets a client set `ContentLength` on a streamed body. Worth a check by whoever owns
`NewRequest_spec`/`streamHas`; not a finding here.

## Nits

- `Spec/.../snap/Snapshotter__SaveDBFrom.lean` header still says "for a reader with a `WriteTo` method … this
  statement does not cover: false, F1, the fix pending". It now does cover it, but not the `SyscallConn` path (F2).
- `Proof/.../snap/Snapshotter__SaveDBFrom.lean:49-55`, "**Known false, fix pending** … The fix … is on branch
  `i88-savedb-f1`": stale on this branch itself.
- The `bodyStream` docstring and the ledger entry cite `notes/axiom-review/savedbfrom-writeto.md`, which does not
  exist on the branch. The F1 review is `notes/axiom-review/savedbfrom-tform.md`.
- The `bodyStream` docstring's list of server bodies omits HTTP/2's `*http2.requestBody`
  (`internal/http2/server.go:2443`), which is also `WriteTo`-free. Worth naming in case `Serve_spec`'s server ever
  speaks HTTP/2, for example over a TLS listener that negotiates `h2`. I did not check whether `http.Serve(l, h)`
  does so with etcd's listeners; my test used `httptest`'s TLS server and an h2c `Server`.
- The ledger entry's "Decision" defers to this review. Per F2, the `SaveDBFrom` change as committed does not make the
  axiom true.

## Disposition (2026-12-06, the #88 lead)

Applied on `i88-savedb-f1` (pending coordinator-E's OK of the widened text): F2's fix as proposed, as one
predicate `http.copyReadsOnly rd` (no `WriteTo`, no `SyscallConn`, not an `*io.LimitedReader`) in
`SaveDBFrom.spec`'s pre and in `bodyStream`'s clause under `r ≠ []`; `ServeHTTP` gets it from
`http.bodyStream_copyReadsOnly` at the read frame. The nits: the docstrings no longer say "fix pending",
cite this review, and list HTTP/2's `*http2.requestBody`. The client side's `streamHas` (a Content-Length
streamed body reaching `net/sendfile.go`'s `SyscallConn`) is reported to coordinator-E for `NewRequest_spec`'s
owner, not changed here.

## Appendix: a short fresh look at the final text (`902a133ec4`, 2026-12-06, a second non-author subagent)

Coordinator-E (#88 7454361458) accepted this review as the `bodyStream` clause's provided it covered the
final text; the text at `902a133ec4` was written after it, so its changed part got a fresh look.
**Verdict: nothing refutes it.**
- `copyReadsOnly` suffices for go1.27.3's Linux `io.Copy` into an `*os.File`: `io.go:410` (`WriteTo`),
  `:414` → `File.ReadFrom`: `copy_file_range` (unwraps `*io.LimitedReader`; only an `*os.File` or
  `fileWithoutWriteTo` source, both with `WriteTo`), splice (`SyscallConn`), then `genericReadFrom`, `Read`
  only. `io.LimitedReader.ty` is the type Perennial's `io.Copy` asserts on (`Code/io.lean:135,625`); a
  named pointer type has no methods; an embedded `LimitedReader` is not unwrapped; an `*os.File` source has
  `WriteTo` (`os/file.go:265`). `methodSet` is the dynamic type's, as Go's assertion checks.
- The `bodyStream` clause: `*http.body`, `*expectContinueReader`, `*http2.requestBody` have only `Read`,
  `Close` and unexported methods; `srvbodytypes` re-run on HTTP/1.0, 1.1, h2, h2c.
- Tests: `savedbcopyreads` reproduces; a positive test (a `Read`-only type, value type with pointer-receiver
  `WriteTo`/`SyscallConn`, a struct embedding a `LimitedReader`: saved through `Read` only) passes.
- Nits N1 ("whatever the destination" overclaims: a file destination only), N2 (the `copy_file_range`
  case), N3 (`bodyStreamRead_ok`'s docstring), N4 (Linux in the Spec docstring): applied, docstrings only.
