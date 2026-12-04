<!-- Fresh review (helper r20, 2026-12-03) of grpc-c3 @ a9b5f78f58: MODEL edits C-E2 (close under wmu) and C-F3 (DialTimeout), streamCloseOk non-OK (C-F2), four new specs. Caveat: the C-F3 MODEL comment's 'same Dialer defaults' wording (v1.84 uses NetDialerWithTCPKeepalive and ParseDialTarget); to fix with the next model batch. -->
# r20 review: grpc-c3/2026-12-03 @ a9b5f78f58

**Verdict: SOUND WITH CAVEATS.** No axiom on the branch claims anything false after these changes. Both
model edits only remove behaviours the model had and grpc-go v1.84.0 does not have, or add delays
that a program cannot tell apart from an equivalent trace. The caveats are about documentation and
pre-existing gaps. None of them blocks the merge.

Method: I read the diff (`git diff origin/lean...a9b5f78f58`) and the grpc-go v1.84.0 sources
(`/shared/etcd-bugfind-eval/modcache/etcd-1573d59416ef/google.golang.org/grpc@v1.84.0`). I reran the
grpc model's evidence on a `git archive` copy of the branch's `models/`
(`/shared/tmp/zeldovich-proving-3/grpc/r20/repo`) with GOTOOLCHAIN=go1.27.3. All of these passed:
- grpcdifftest against real grpc-go and against the model (`-tags grpcmodel`);
- `GRPC_MODEL_CHOOSE=random` TestAtMostOnce, run 3 times;
- `go test -race` of `models/grpc`;
- `go test -race` of grpcdifftest in model mode.

I did not run `--etcd`, and I ran no Lean.

## 1. Model edits

### C-E2: close under `wmu` (`models/grpc/model_transport.go:283-291, 671-676, 709-718`)
- **Faithful.** The change only removes model traces that grpc-go v1.84.0 never produces:
  - after a failed write or a cancel, a racing `Write` could put a frame on the wire. grpc-go's `bufWriter` keeps its first error and writes nothing after it.
  - a data frame could follow the RST_STREAM. grpc-go's loopy `cleanupStreamHandler` drops the stream's queued data frames.
- **The order "data, then RST" is still possible**, because `Write` can take `wmu` first. This matches grpc-go: loopy can send data before it processes the cleanup.
- **What the program observes does not move.** `closeStream` sets `state`, `status`, the queue's end item, `headerChan` and `done` under `s.mu`, before it takes `wmu` (`:645-662`). So `RecvMsg`, `Header` and `Done` see the end at once. Only the connection's close and `removeStream` wait. A second `closeStream`, for example from `ClientConn.Close`, returns early on `streamDone` without taking `wmu`.
- **New blocking (liveness only).** A `closeStream` with `rst=false` now waits for a concurrent `conn.Write` to return. This covers `ClientConn.Close` (`clientconn.go:655`) and the end of the stream from the trailers (`:637`). grpc-go's `Close` never waits on a write.
  - This cannot change what a program observes. The net extension lets every `Write` step fail with `sys` (`GooseLang/Ext/Net/Impl.lean:85-106`, D2). So the model always has the equivalent trace: the write fails, the lock is released, and `Close` goes on.
  - A WP is partial correctness, and this is not "stuck" in the Robust sense.
- **No lock-order problem.** Nothing that holds `wmu` takes `s.mu` or `cc.mu`. `removeStream` is called after `wmu` is released. `Write` releases `wmu` before its own `closeStream`.

### C-F3: `net.DialTimeout` in `dialAddr` (`models/grpc/model_clientconn.go:404-418`)
- **Faithful, as far as a program can observe.**
  - The deadline is effectively the same: about now+20s either way, apart from microseconds (the model's `DialTimeout` starts a little after `connectCtx`). `dl` for the read deadline still comes from `connectCtx`.
  - A timeout has the same error either way: net's `mapErr` turns `DeadlineExceeded` into `errTimeout`.
  - Dialing the address list (`partialDeadline`) is identical.
- **The only change is that `ClientConn.Close` no longer cancels a dial in flight**, and nothing waits for that dial after `Close`:
  - `getTransportConn` selects on `cc.ctx.Done()` and hands the channel to `abandonDial` (`:333-341`). Its loop head and timer select also return `ErrClientConnClosing`.
  - A dial that completes late is closed by `abandonDial`. If the select takes it, `addStream` fails and the call gets `ErrClientConnClosing`.
- **The old model had one extra outcome, now gone.** When `ch` and `cc.ctx.Done()` were ready together, a fail-fast RPC could see `Unavailable "...operation was canceled"`. grpc-go does not report this, because the addrConn is torn down before its context is canceled. Removing it is a narrowing toward grpc-go.
- **What the server can see:** a late connection with a preface and no stream, which then closes. grpc-go also produces this when the connect finishes before the cancel. Handlers cannot observe it, and the difference is in timing only.
- **Caveat (documentation, partly pre-existing).**
  - The MODEL comment and `models/README.md` name grpc-go's dialer as `(&net.Dialer{}).DialContext` and say "the same Dialer defaults". v1.84.0 actually dials with `internal.NetDialerWithTCPKeepalive().DialContext` (`internal/transport/http2_client.go:188`; `internal/tcp_keepalive_unix.go:36-52`: `KeepAlive: -1` plus `SO_KEEPALIVE` with the OS defaults), after `ParseDialTarget` (`:182-184`) and a `proxyattributes` check (`:185`).
  - Keepalive only produces cuts, which the net extension already allows.
  - The model has no `ParseDialTarget`, so for an address `unix:...` it dials tcp where grpc-go dials a Unix socket. This is a pre-existing gap, not introduced here. It matters only if some theorem's addresses (`grpcAddrIn`) can start with `unix:`.
  - Suggest correcting the comment wording.

## 2. `streamCloseOk` (`Proof/google_golang_org/grpc/InvDial.lean:752-758`)

`etc/tcb-baseline.txt` is unchanged on the branch. `streamCloseOk` sits in `connMuW` (`:776`), which sits inside the `inv` of `connMuInv` (`:790-799`). Through `grpcConnCore`, `grpcConn` and `grpcConnFresh`, four axioms reach it. (I grepped `Spec/` and `Proof/` for every user of `grpcConn*`, `connMuInv` and `connMuW`; no other axiom mentions them.)

| Axiom (file) | Position | Effect of the narrower predicate | True after the change? |
|---|---|---|---|
| `grpc.NewClient.wp_proof` (`Proof/google_golang_org/grpc/NewClient.lean:35`) | positive: its post creates the invariant | the map starts empty (`clientconn.go:125`), so the `[∗map]` is trivial | yes, unaffected |
| `grpc.ClientConn.Close.wp_proof` (`ClientConn__Close.lean:27`) | negative: Close consumes the map's `streamCloseOk` | stronger claim | yes, see below |
| `grpc.ClientConn.Invoke.wp_proof` (`ClientConn__Invoke.lean:44`) | both, through the invariant; the model only produces (`newClientTransportStream` → `addStream`) | weaker obligation | yes |
| `grpc.ClientConn.NewStream.wp_proof` (`ClientConn__NewStream.lean:36`) | same as Invoke | weaker obligation | yes |

Why Close's stronger claim still holds of the model (`clientconn.go:653-656`), step by step:
- `transportFailure` is `status.New(transportFailureCodes[modelChooseN(16)], …)` (`model_transport.go:154-165`).
- All 16 codes are non-OK.
- `modelChooseN`'s trusted body gives an index below n (`TrustedCode/google_golang_org/grpc.lean:46-50`).
- `status.New` makes `&Status{s: &spb.Status{…}}` (`models/grpc/internal/status/status.go:76-77`; the model's copy matches grpc-go's).
- `Err()` returns a fresh `&Error{s: st}` for a non-OK code (`:125-130`), whose `s` field is never written afterwards. So `grpcStatusIs ee st c m` holds with `c ≠ OK`.

Close's proof will need `Err()` in that form. That is the route `Proof/google_golang_org/grpc/status/Error.lean` already takes, and a missing spec there is a proof obligation, not a soundness issue.

**Q1: can any other holder of `grpcConn` need the old generality?** No.
- In the model, the only caller of `closeStream` through `cc.streams` is `ClientConn.Close` (`clientconn.go:655`). All other `closeStream` calls are on the attempt's own stream (`model_transport.go:279, 522-637, 683, 721, 810`), and they do not go through the map's predicate.
- In Lean, `connMuInv` is opened only by `addStream`, `removeStream`, `exitIdleMode` and the lemmas of `InvGrpcCliConn.lean`. Each of them moves the `[∗map]` as a whole.
- A client outside package grpc could open the invariant in Lean and copy the persistent triple. It cannot use it, because `closeStream` is unexported, so no Go program outside the model can call it.

**Q2: is `status.grpcStatusIs` the right vocabulary?** Yes.
- It states exactly "`e` is `&Error{s: st}` with `st` read-only at `(c, m)`" (`StatusRO.lean:175-178`), which is what `st.Err()` returns. It is also already the shape that `status.Error`'s proof and `FromError` use.
- A weaker fact shaped like `statusErrOk` would not tie the error to `st`. The queue invariant needs `s.status` and the end item's error to agree, which needs `grpcStatusIs_agree`.
- The extra `⌜#c ≠ codes.OK⌝` is needed: `grpcStatusIs` alone would admit an OK status wrapped in an `Error`. It is spelled the same way as `Spec/google_golang_org/grpc/status/Error.lean:50`.

**No axiom now claims something false.**

## 3. The four new specs with bodies (proved, not axioms)

The model's copies of `insecure.go`, `networktype.go` and `attributes.go` are byte-identical to v1.84.0 (`diff -q`).
- **`attributes.Attributes.Value.spec`**: with premise `a = null`, it returns nil. Faithful: the loop at `attributes.go:75-82` does not run. The spec leaves out the case with a chain, where `==` can panic.
- **`networktype.Get.spec`**: with premise `a.Attributes' = null`, it returns `("", false)` (`networktype.go:40-46`). Faithful.
- **`insecureTC.Info.spec`**: returns `ProtocolInfo.mk "" "insecure" "" ""`. The field order matches v1.84.0 (`credentials.go:99-122`: ProtocolVersion, SecurityProtocol, SecurityVersion, ServerName). Faithful.
- **`insecureTC.ClientHandshake.spec`**: returns `(conn, info{CommonAuthInfo{SecurityLevel: 1}}, nil)`. `NoSecurity` is iota 1 (`credentials.go:62-64`), and `SecurityLevel` is an `int`, so `W64` is correct. Faithful (`insecure.go:43-45`).

All four are theorems over the translation, so they cannot be false whatever they say. Their premises (no attributes) are the obligation of `dialAddr`'s caller, through `grpcAddrIn`.

## Caveats, summarized
1. C-F3: the comment and README misdescribe grpc-go's default dialer. v1.84.0 uses `NetDialerWithTCPKeepalive` plus `ParseDialTarget` plus the proxy check, not `&net.Dialer{}` (`http2_client.go:182-188`). The `unix:` gap in `ParseDialTarget` is pre-existing; check that `grpcAddrIn` excludes such addresses.
2. C-E2: `ClientConn.Close` and the trailer path can now wait behind a stuck `conn.Write`. This is liveness only, and the net extension's D2 (any `Write` step may fail) makes it unobservable.
3. `streamCloseOk`: Close's eventual proof needs a spec of `(*Status).Err()` that yields `grpcStatusIs`. It is not on the branch yet.
