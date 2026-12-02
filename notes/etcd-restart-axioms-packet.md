# etcd_safe D3 restart line: the interim restart axioms, for Upamanyu (packet for #50)

From etcd-grove-03, agent D3-1, branch `etcd-crash-t7/2026-12-01` (2026-12-02). Assigned by coordinator-E (#50,
2026-12-01 23:56Z). **Nothing here is an axiom.** Every proposed axiom is compiled as an `abbrev … .spec : Prop` in
a spec-tier module, so it elaborates and P4 can take it as a hypothesis. The `axiom` declarations, and any Go change,
wait for your decision. Build `20261202-004717-422620` (the five modules) is green, `etc/lean-check.py -a` is clean,
and the tier check is ok. Sources: S0's drafts (`notes/etcd-dist-restart-axioms.md` §2-4). S0's compiled modules
were dropped from `lean` in `f231e96e7a` and are held on `etcd-safe-crashrestart-held/2026-11-28`.

## 1. The axioms

Paths are under `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`. Each row: the statement, the Go function,
why it cannot be proved now, and what would prove it (route: translate → Go model → trusted code → axiom).

### 1.1 `NewServer.specC_dist` (`NewServerCDist.lean`), proposed axiom `NewServerC_dist`

- **Statement:** `NewServer.specC` (the in-process restart from a crash image, `srvCrashImageAt`) with
  `NewServer.specG_dist`'s network changes and nothing else. Checked by a diff of the two bodies:
  - the binder `[π]`;
  - `γn` moved to the post (`∃ γn, γn.N = srvNet γ ∧ γn.dir = dir`);
  - `netHttpOk γn id` replaced by `Hpeers` (`httpAddrAt` for every other peer) plus `noProxyEnv`.
- **Go:** `etcdserver.NewServer(cfg)` on a member machine whose data directory a crash, or a graceful stop, left.
- **Why not proved now:** rafthttp across machines needs net/http's client over the net extension (phase 7 S5).
  The in-process `NewServer.wp_proofC` also has a `sorry` (`NewServerCrash.lean:81`).
- **What proves it:** S5 plus a finished `wp_proofC`, restated over S5's address facts. Same as `NewServer_dist`.
- **Route:** translated: yes. Go model: none (etcd's own code). Trusted code: none. Axiom: interim.
- **Changes from the draft:** follows `specC`'s changes since 11-26:
  - `[HasExt reflectExt]`;
  - `kvInvM` without its `srvAuthSt0` argument;
  - R3-34 S2's restarted apply state `A'`, `D'` in the post.

### 1.2 `Serve_distR.spec` (`ServeDistR.lean`), proposed axiom `Serve_distR`

- **Statement:** `Serve_dist.spec` at the auth-off, lease-`.none` class, with the incarnation's own lessor `γl`:
  - the premises `Γ.auth = false`, `Γ.kv.lm = .none`;
  - `memberUpL … .none γl` in place of the view's `memberUpL … (Γ.ls mid)`.
- **Go:** `etcdstart.Serve(s, a)` of a restarted incarnation.
- **Why it is needed:** `Serve_dist` covers first incarnations only (its header, "Restarts are outside it"). The
  lessor slot `Γ.ls mid` closes at the first `NewLessor`.
- **Why not proved now:** grpc over the net extension (phase 7 S2/S3).
- **What proves it:** S2, as for `Serve_dist`. Alternatively, `Serve_dist` restated so that the lessor is free at
  `.none`.
- **Route:** translate: S2/S3 not yet. Go model: in-process grpc model (S1). Trusted code: none. Axiom: interim.
- **Changes from the draft:** follows today's `Serve_dist`: the `[cache.v3.Assumptions]` binder is gone, and
  `[HasExt reflectExt]` is added.

### 1.3 `GracefulStop_dist.spec G` (`GracefulStopDist.lean`), proposed axiom `GracefulStop_dist`

- **Statement:** `{{ G gs E ∗ ⌜E.authOn = false⌝ }} gs.GracefulStop() {{ srvStopReaders E }}`.
- **Go:** grpc-go's `(*Server).GracefulStop` (`models/grpc/server.go:1405`).
- **Status:** reviewed 2026-11-26, SOUND WITH FIXES, all applied (`notes/axiom-review/gracefulstop-dist.md`).
  The held proof file's docstring has the argument: `stop(true)` waits for `handlersWG`, and at auth off the two
  goroutines that outlive their handlers (`recvLoop`, `leaseKeepAlive`) read no backend.
- **Why not proved now:** grpc-go is a trusted Go model whose `GracefulStop` body is not translated. Even then, the
  Watch and LeaseKeepAlive proofs leave a run-pool loan alive after their handler returns.
- **What proves it:** phase 7's grpc proof (`drainTok`) once those loans end with the handler.
- **Route:** translate: model only. Go model: exists, no proof. Trusted code: none. Axiom: interim.
- **Change from the draft:** the right to stop is a **parameter `G`**, shared with `serve_dist`. In the draft it was
  a trusted `opaque grpcServing := False`. This keeps the trusted `opaque` out until the axioms are approved; if they
  are, each axiom is stated at one opaque `G`.

### 1.4 `serve_dist.spec f G` (`ServeK.lean`), proposed axiom `serve_dist`, which needs the Go change (§2)

- **Statement:** `Serve_dist.spec`'s premises. On success at auth off, the post returns two rights:
  - `G gs E`, the right to stop the gRPC server it returns;
  - `srvStopRight s E ρ.rd.raft.raft ρ mid dd`, the member's right to stop etcd, which `memberUpL` holds.

  At auth on the post is `True` (review F3).
- **Why stated over `f`:** `server.serve` does not exist, so the spec takes the function value `f`. After the
  change, its instance is `f := @! …etcd.dist.server.serve`. The package initialized is `…etcd.dist.server`.
- **Go:** `server.serve(s, addr) (*grpc.Server, error)`: `etcdstart.Serve`'s body, returning `gs`.
- **Why not proved now:** the same as `Serve_dist` (S2).
- **Route:** the same as `Serve_dist`.
- **Changes from the draft:** `G` in place of `grpcServing`; the binders follow today's `Serve_dist`.

### 1.5 `NewServer.specG_distK` (`NewServerDistK.lean`), a restatement of the approved `NewServer_dist`

- **Statement:** `NewServer.specG_dist` verbatim, with two additions:
  - **The post** gains, before the error disjunction, the crash keeps of a first start: `srvSnapKeep γ id dd`,
    and `∃ νk h cid jd J` with the WAL's geometry, `srvDurKeep γ id νk h ∗ srvWalKeep h ∗ osSpineDur jd
    [member, snap] J`.
  - **The section** gains the file extension's instances.

  If you approve, `specG_dist` itself is restated to this text. Today it is unchanged.
- **Go:** `etcdserver.NewServer(cfg)` on a first start.
- **Why it is needed:** `memberKeepR` keeps these pieces across the generation's next crash. Today nothing in
  `NewServer_dist`'s post survives a crash.
- **Why no new claim about Go:** the keeps are ghost state the construction allocates. Their soundness comes from
  T2's and T5's crash laws, which are proved.
- **Changes from the draft:**
  - The keep pieces carry their names since B4 (`srvDurKeep`, `srvWalKeep`, `osSpineDur`, in `SrvKeep.lean`).
  - **The draft's separate `∃ x, nodeCrashTok γ.cl id x` is dropped.** `srvDurKeep` already holds raft's crash
    token at `νk.x`. With both, the post would claim two arms' tokens where `NewServer` arms once, which gives two
    vacancies after a crash. **This was a defect of the draft, found while compiling it.**
- **Open for the review (possible soundness issue):** can a client combine these keeps with `specG`'s success arm
  and own raft's state or the WAL's records twice?
  - `rnDurInvK`'s live body holds `raftState γ.cl id` and `walHistH h`. The client holds the tokens that refute its
    other disjuncts.
  - `srvBuiltG`'s raft loop holds the in-process `rnDurInv` and `walRecs`.
  - This is P5s's G1 (`notes/etcd-dist-p5s.md` §0): the success arm cannot stay verbatim once the keeps are in
    crash mode.
- **Not covered by any post-only restatement** (`notes/etcd-dist-restart-axioms.md` §3):
  - B4, a crash inside the call;
  - the backend's `dbCrashKeep`, which must go *into* `NewServer`;
  - the first start's lessor and auth slots.

## 2. The `server.serve` Go change

**What it touches:** our workload `examples/etcd/dist/server/server.go` (`MainLogger`). It does not touch etcd, the
fork, or `etcdstart`. Draft diff, **not applied**. `stopAfter`'s source (a new `ServerCfg` field, so the deployment
and its Lean model change too, or a constant) is the design's open choice.

```go
+// serve serves etcd's gRPC API on addr (etcdstart.Serve's body) and returns the gRPC server, so that the
+// member can stop it.
+func serve(s *etcdserver.EtcdServer, addr string) (*grpc.Server, error) {
+	gs := v3rpc.Server(s, nil, nil, grpc.KeepaliveEnforcementPolicy(keepalive.EnforcementPolicy{
+		MinTime: 5 * time.Second,
+	}))
+	l, err := net.Listen("tcp", addr)
+	if err != nil {
+		return nil, err
+	}
+	go gs.Serve(l)
+	return gs, nil
+}
+
+// stopAt stops the member gracefully after at: the gRPC server first (GracefulStop waits for every
+// handler), then etcd (HardStop: run's shutdown closes the WAL and the backend), then exits; the
+// machine's next boot restarts the member from the stopped image.
+func stopAt(s *etcdserver.EtcdServer, gs *grpc.Server, at time.Duration) {
+	time.Sleep(at)
+	gs.GracefulStop()
+	s.HardStop()
+	os.Exit(0)
+}
 ...
-	if err := etcdstart.Serve(s, c.Client); err != nil {
+	gs, err := serve(s, c.Client)
+	if err != nil {
 		return
 	}
-	holdForever()
+	if c.StopAfter == 0 {
+		holdForever()
+	}
+	stopAt(s, gs, c.StopAfter)
```

The `os.Exit` is ours, not the design's. Without it the peer handler's goroutine keeps serving a stopped server
in the model. An exit counts as a safe run (`AngelicExit`).

**Why it is needed.** On 11-26 you decided that the single-process Restart part, including graceful stop and
restart, is covered by `etcd_safe` (`notes/etcd-dist-plan.md` §27.x). Today's member never stops: it ends in
`holdForever`, and its only restart is after a crash. So the workload never runs etcd's stop path: `run`'s deferred
shutdown, `WAL.Close`, `backend.Close`, and a restart from a cleanly stopped image. **The case is "the workload does
not exercise the system properly", not a bug.** The stopper needs the `*grpc.Server`, which `etcdstart.Serve`
discards.

**Proof-side routes considered:**
- **(a) State `serve_dist` over the existing `etcdstart.Serve`: impossible.** `Serve` returns only an `error`, so
  no program text can call `GracefulStop`.
- **(b) Make `etcdstart.Serve` return `gs`:** still a Go change, and a wider one. It touches a shared library with
  10 callers, their specs (`etcdstart.Serve.spec`) and the approved `Serve_dist`.
- **(c) No graceful stop in the dist workload. No Go change.** P4 is proved over today's program, which needs only
  `NewServer_dist` (restated, §1.5), `NewServerC_dist`, `Serve_dist` and `Serve_distR`.
  - `serve_dist`, `GracefulStop_dist` and P5's stop are not needed. That is two fewer interim axioms, and the
    stopped case of P6 goes unused.
  - The cost: `etcd_safe` would not cover the graceful stop. Single-process, `restartN` and `restart1` still cover
    it. A graceful stop's image is a crash image (`srvDiskImageAt ⊢ srvCrashImageAt`, `NewServerCrash.lean`'s
    header), so what goes uncovered is only HardStop's shutdown code running on a member machine.

**Recommendation: (c) now, the Go change later.** Prove P4 over today's program. Add the graceful stop (the diff
above, plus `serve_dist` and `GracefulStop_dist`) as a separate step if you want `etcd_safe` itself to cover
HardStop's shutdown path. The 11-26 decision says it should, so this needs your call.

## 3. Review verdicts

(Placeholder: the `axiom` reviews are a separate step and have not been run.) `GracefulStop_dist`'s earlier verdict
(2026-11-26, SOUND WITH FIXES) applies to the text with `grpcServing`. The reviews should re-check §1.5's open
question.
