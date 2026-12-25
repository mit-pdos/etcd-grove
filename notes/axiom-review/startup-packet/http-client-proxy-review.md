# Review of `rafthttp.addPeerToProber.implOk` (df9841fbabe, branch p2-su-httpproxy/2026-12-24)

**Verdict: SOUND WITH FIXES.** The new statement is true of the Go code as far as I could attack it, and its one caller supplies
the new conjunct. The old statement was false. The fixes are to texts and evidence, not to the Lean statement.

"Run" = I ran it; "read" = by reading the code. My tests: `attack/`, `raw/` beside this file; Lean: `lean1.log`, `full.log`, and
`xreview/Prober.lean` (uncommitted) in the worktree `/shared/etcd-grove-wt/p2-su-review-prober`.

## 1. The claim
**Before.** For a nil or good logger, a prober `NewProber` made over etcd's transport, a non-empty list of `http://host:port` strings, a
UTF-8 id and a good one-label vector: the call returns, only reads `us`, and (by the meaning of a WP) nothing it starts panics or
breaks another proof's assumption. It asked nothing about who listens at the addresses.
**After.** The same, and the caller must show of each URL that it is `http://a`, that `a`'s one protocol for the whole run is net/http's
for some `P` (so `P` admits every names-only request), and that this process reaches `a` with no proxy (a `127.x.y.z:port` literal, or
the four proxy variables empty).

## 2. Attacks
**Old version: refuted by a Go program; I did not write the Lean triple.**
- Run (`raw/`, calls the real unexported function by linkname): the program listens on loopback at `a` with a protocol of its own
  ("clients send `p`"), panics on another byte, and calls `addPeerToProber(..., ["http://"+a], ...)`. It dies with
  `panic: not of this address's protocol: G`. With the peer elsewhere it does not. No proxy is involved.
- Run (`examples/axiomcx/proberproxy`, all pass): with `HTTP_PROXY=http://B` the GET is written on B.
- Reach: the function is unexported, and `AddPeer`'s spec already asked for the network facts. So no public-API program was provable
  through this hole.

**New version: no attack succeeded.**

| Attack | Result |
|---|---|
| Raw protocol at `a` | excluded: an address's protocol is set once, by spending `addrUnset a` (read) |
| Request not admitted by `P` | `P.req` of `GET a/raft/probing` follows from the precondition (Lean, `probe_req`, Lean's three axioms only) |
| 26 answers: empty, garbage, `null`, 200000-deep JSON, wrong types, 101, 204, 304, 407, 999, bad gzip, bad lengths, bad chunks | never a panic, with both round trippers (run) |
| Redirects 302, 307, `Alt-Svc` | not followed: the other address got 0 requests (run). `RoundTrip`, not `Client.Do` |
| Same id twice; two ids at one address | second `AddHTTP` returns `ErrExist`, one goroutine probes; two ids both probe (run) |
| Remove, remove again, re-add, Stop | no panic; probes stop (run) |
| Request after Remove | happens: a request in flight goes on, and `select` may take a last tick (run). Harmless: the new conjunct is persistent |
| Proxy forms: no scheme, http, https, socks5, user:password, lower case, unknown scheme | all go to B (run); all excluded by `noProxyEnv` |
| `HTTPS_PROXY`, `ALL_PROXY`, `NO_PROXY` | the GET goes straight to `a` (run) |
| `os.Setenv("HTTP_PROXY")` before the first request | goes to the proxy (run), but `os.Setenv` is names-only, so no such program has a proof |
| `localhost`, IPv6, https, a path, `127.0.0.1:02380` | excluded by `plainPeerURL` or by `addrOk` inside `addrProto` (read) |
| nil or shared transport, `http.Client` | excluded by `proberOk` (`transportOk` comes only from `NewTimeoutTransport`); no `Client` is used (read) |
| nil logger, metrics vector | nil is checked before each use; `histVecOk h ["To"]` and a UTF-8 id cover `WithLabelValues` (read) |
| Threads | two goroutines per call that no thread token counts. They share no lock with the program's proofs; overflowing a library `RWMutex` needs about 2^30 of them (read) |
| Memory | the health answer is decoded with no size limit: one 256 MiB JSON string was read whole, peak 690 MB (run). See F5 |

## 3. The precondition, the witness
- Right, and not too weak. It is what `RoundTrip`'s own triple asks of the host, less the request's facts, which `namesOnlyOk` gives.
- Slightly stronger than Go needs: `HTTPS_PROXY` alone, or `NO_PROXY` covering the peer, is harmless. Keep it: `proxyOk` is shared.
- Satisfiable: it follows from a fresh address, any `P` with `srvOk` and `namesOnlyOk`, and `proxyOk` (Lean, `probe_fact`).
- The witness compiles with Lean's three axioms only. It is a do-nothing body, so it shows consistency, not truth of Go. It ignores the
  new conjunct, and would equally witness the old, false statement. Its docstring should say so (F3).

## 4. The caller
Yes, for every peer. `AddPeer_core` takes it from `trFixed`'s `pipeReg`, which covers every host of every member other than itself, and
which the pipeline, stream and snapshot senders already use. It builds, and depends on Lean's three axioms only.
- *Added later by a configuration change:* the fact is fixed at `Start` for the whole directory. `applyConfChange` proves the node is in
  the boot configuration and that its URLs are the directory's. An address outside the directory cannot reach `AddPeer`'s spec.
- *After a restart:* the address half is global and persistent; the proxy half is re-proved from the new process's environment.
- *Address no longer served:* the protocol stays set. A dial fails, or reaches a later listener bound by the same protocol.

## 5. Neighbours
- `UpdatePeer`: calls `addPeerToProber` (run: probes move to the new address) but has no spec in `Spec/`, so no claim. A future spec needs
  the new conjunct for the new URLs. `SpecPlan`'s has `peerAddr ν a`.
- `RemovePeer`: claims only that it returns. Fine, given the persistent conjunct.
- Remotes: `AddRemote` never touches a prober (run: no probe).
- Stream, pipeline, snapshot senders, `ClientGet`, `ClientDo`, `RenewHTTP`: already take `httpProtoAt`. `bootstrapDist` takes `noProxyEnv`;
  `bootstrapUnserved` asks loopback literals; `bootstrapOne` and `bootstrapRestart` send nothing (read).
- `monitorClusterVersions`, `leaseTimeToLive`: hold it through `isServerReqM` (`srvPeerUrlsOk`, `peerAddrsOk`) (read).
- gRPC dials read `HTTPS_PROXY`; I read only the note in `InvDial.lean` and did not review those axioms.

## Findings
**F1 (fix; the axiom's docstring contradicts itself).** `ImplOk.lean` still says "neither touches anything the proofs track (no call into
`Raft`, no message), and neither panics", then that the GETs go to `a`. The network at `a` is tracked; that sentence hid the bug. Replace it by:

> neither calls into `Raft`, and neither panics, whatever the answer. The prober's goroutine does write on the network: until the target
> is removed, and possibly once more after, it sends `GET http://a/raft/probing` by `RoundTrip` (no redirect is followed), which is why
> each address's protocol must admit it.

and replace "Until then false with `HTTP_PROXY` set: ..." by:

> Until then false: the `GET` was written on an address whose protocol is not HTTP, or, with `HTTP_PROXY` set, on the proxy
> (`examples/axiomcx/proberproxy`).

**F2 (fix; the evidence does not refute the old axiom as presented).** The ledger and `TestProbeCrash` rest on B's handler seeing `r.Host = A`.
No proof can read `r.Host`: `reqAt` gives `Method`, `URL.Path`, `URL.RawQuery`, `Header`, `RemoteAddr` and `Body` only. So that crashing program
has no proof, and it is not a counterexample in the `axiom` skill's sense. Add the program of `raw/raw_test.go` to `examples/axiomcx/proberproxy`,
and in the ledger's Evidence write:

> `TestRaw`: a listener on loopback with a protocol of its own panics on the prober's `G`, with no proxy. `TestProbe`: with `HTTP_PROXY` the
> GET goes to the proxy. (`TestProbeCrash` shows the same crash but reads `r.Host`, of which `reqAt` says nothing, so it has no proof.) No Lean
> triple of the old axiom was written.

**F3 (fix; witness docstring).** Add: "It shows only that the statement is consistent: the model sends nothing, so it uses none of the premises
and says nothing of the real function's requests."

**F4 (fix; stale text).** `Proof/net/http/Boundary.lean:51` says names-only clients "may send to any peer URL ... with no protocol fact of its host".
`RenewHTTP` and now the prober take `httpProtoAt`. Replace by: "send with a protocol fact of the host (`httpProtoAt host P`) but none about `P`".

**F5 (note; assumption to state).** Add to the axiom's docstring: "Assumes the answer fits in memory: `json.Decoder` buffers a whole value with no
limit, and the model has no memory bound." `RenewHTTP`'s docstring already states the same assumption.

**F6 (housekeeping).** The trust-base check reports this axiom's changed fingerprint (7752045336628765954 -> 15307083030191304039), so
`etc/tcb-baseline.txt` and the collections need updating once approved. Other fingerprints it lists come from the branch as a whole; I did not
attribute them. The ledger entry sits inside the format's code block and lacks a blank line before the next heading.
`SpecPlan`'s `addPeerToProber.spec` still has the old gap; the ledger says so.

**F7 (low, shared, not from this change).** `noProxyEnv` is `Fs.EnvAll ...`, a "for all registrations", so it holds for free in a program that does
not register the Linux extension (Lean: `noProxyEnv_noFs`, Lean's three axioms). Not reachable here: rafthttp's initializer proof needs that
extension. It could matter to `ClientGet` in a program without it. Possible separate fix: also require that a registration exists.

## Not done
No Lean proof of the old axiom's counterexample. No test on another machine.

## Build and gates (my worktree, on the VM; `full.log`)
- Full `lake build`: succeeded (85797 jobs).
- Pin check: accepts this axiom's witness. It fails with 6 new findings, all `*net.TCPConn` methods of `grpc.Server.Serve.wp_proof` and
  `http.ServerServe_implOk`; none names this axiom. I did not check whether the branch's base has them too.
- Trust-base check: fails, on changed fingerprints (F6) and on `http.Serve_implOk` replaced by `http.ServerServe_implOk`.
- Tier check: its 3 failures are my own uncommitted `xreview/Prober.lean`. The last command ended on a closed pipe (`head`), after the checks.
