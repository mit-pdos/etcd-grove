# etcd_safe D3 restart line: the interim restart axioms, for Upamanyu (packet for #50)

From etcd-grove-03, branch `etcd-crash-t7/2026-12-01` (agents D3-1, D3-2; 2026-12-02). **Nothing here is an
axiom.** Each proposed axiom is an `abbrev … .spec : Prop` in a spec-tier module, so P4 can take it as a hypothesis.
The `axiom` declarations, and any Go change, wait for your decision. Paths are under
`Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`. Sources: S0's drafts (`notes/etcd-dist-restart-axioms.md`
§2-4; S0's modules are held on `etcd-safe-crashrestart-held/2026-11-28`). Both reviews (§3) were run on D3-1's text;
D3-2 then fixed the refuted `specG_distK` and applied every caveat (docstrings).

## 1. The axioms

| Spec (module) | Proposed axiom | Go | Why not proved now / what proves it |
|---|---|---|---|
| `NewServer.specC_dist` (`NewServerCDist`) | `NewServerC_dist` | `etcdserver.NewServer` on a crashed or stopped data dir | rafthttp over the net extension (phase 7 S5); `wp_proofC`'s `sorry` |
| `Serve_distR.spec` (`ServeDistR`) | `Serve_distR` | `etcdstart.Serve` of a restarted incarnation | grpc over the net extension (S2/S3) |
| `NewServer.specG_distK` (`NewServerDistK`) | restates the approved `NewServer_dist` | `etcdserver.NewServer` on a first start | as `NewServer_dist` (S5) |
| `serve_dist.spec f G` (`ServeK`) | `serve_dist` (Go change only) | `server.serve` (new, §2) | as `Serve_dist` |
| `GracefulStop_dist.spec G` (`GracefulStopDist`) | `GracefulStop_dist` (Go change only) | grpc-go `GracefulStop` | grpc model untranslated; Watch/LeaseKeepAlive loans outlive handlers |

- **`specC_dist`** = `NewServer.specC` with `specG_dist`'s network changes and nothing else (a diff of the bodies:
  binder `[π]`; `γn` into the post; `netHttpOk` → `Hpeers` + `noProxyEnv`).
- **`Serve_distR`** = `Serve_dist` at auth off and lease `.none`, with the incarnation's own lessor `γl`
  (`memberUpL … .none γl`); `Serve_dist` covers first incarnations only (the slot `Γ.ls mid` closes at the first
  `NewLessor`).
- **`specG_distK`** = `specG_dist` whose success arm gains the crash keeps of a first start (`srvSnapKeep`,
  `srvDurKeep γ id νk h`, `srvWalKeep h`, `osSpineDur jd [member, snap] J`) at the run's own WAL names, with the raft
  loop in keep mode (`srvBuiltGK`). Why it is needed: `memberKeepR` keeps these across the generation's next crash;
  today nothing in `NewServer_dist`'s post survives a crash. No new claim about Go: the keeps are ghost state the
  construction allocates, sound by T2's/T5's proved crash laws.
- **`G`** is a parameter shared by `serve_dist` and `GracefulStop_dist` (S0's draft had a trusted
  `opaque grpcServing`).

## 2. The `server.serve` Go change (only for the graceful-stop route)

It touches only our workload `examples/etcd/dist/server/server.go`, not etcd, the fork or `etcdstart`: a `serve`
that is `etcdstart.Serve`'s body returning the `*grpc.Server`, and a `stopAt` that runs `gs.GracefulStop()`,
`s.HardStop()`, `os.Exit(0)` after a configured delay (draft diff in this file's history, D3-1's commit
`75f969d24f`). Today's member ends in `holdForever`: the workload never runs etcd's stop path (`run`'s shutdown,
`WAL.Close`, `backend.Close`, a restart from a cleanly stopped image). That is "the workload does not exercise the
system", not a bug. Routes: (a) a spec over today's `etcdstart.Serve` cannot stop it (it returns only `error`);
(b) changing `etcdstart.Serve` touches a shared library with 10 callers and the approved `Serve_dist`; (c) no
graceful stop in the dist workload, no Go change.

## 3. Review verdicts (`axiom` skill, 2026-12-02; AR-1 `/shared/tmp/ar1/verdict.md`, AR-2 `/shared/tmp/ar2/verdict.md`)

| Spec | Verdict |
|---|---|
| `NewServer.specC_dist` (AR-1) | SOUND WITH CAVEATS (adds nothing to `specC`) |
| `NewServer.specG_distK` (AR-1) | **REFUTED as stated** (D3-1's text); fixed by D3-2, **re-review needed** |
| `Serve_distR.spec` (AR-2) | SOUND WITH CAVEATS (Condition L) |
| `serve_dist.spec f G` (AR-2) | SOUND WITH CAVEATS (concrete `f`; needs `serve_distR` under the Go route) |
| `GracefulStop_dist.spec G` (AR-2) | SOUND WITH CAVEATS (one opaque `G`, never `∀ G`) |
| lessor-name option (3) (AR-2) | no refutation, under Condition L |

**`specC_dist`.** Attempts: a second use of the network names (fresh `γn`, as `specG_dist`); a duplicated crash
token (none: one `nodeCrashTok`, no `srvDurKeep`); a post differing from `specC`'s (no). Caveats, applied to the
docstring: (a) `NewServer.wp_proofC` still has a `sorry` (`NewServerCrash.lean:81`); (b) the restarted incarnation's
own peer listener is the same open S5 item as `specG_dist`'s; (c) as an axiom, its `pair` line with `specC` goes
into `etc/dist-axiom-diff-allow.txt`.

**`specG_distK` (D3-1's text): refuted.** Only honest names satisfy the post (`raftState γ.cl id` is exclusive and
both invariants need it), forcing `νk = γrn.walK`; then `token γrn.wal.stop` is held twice, in `srvDurKeep` and in
the success arm's `rnWalTokL`. So the success arm is unsatisfiable for the real construction (a route to `False` in
the logic was sketched, not finished). Also: (C2) the keeps were claimed on the error arm, though `bootstrap` can
fail before `wal.Create`; (C3) nothing tied the keeps to the run's WAL names.

**The fix (D3-2, `NewServerDistK.lean`, `ServerOnK.lean`; needs a re-review):**
- **Fix (A), the loop in keep mode.** The success arm states `srvBuiltGK` (`srvBuiltG` with `rnWalTokLK`, the loop's
  WAL share without the stop's token); `srvDurKeep` keeps the token. `srvBuiltG_keep` (proved) shows `srvBuiltGK` is a
  weakening of `srvBuiltG`, so today's construction meets the arm with the token set aside. Fix (B) (the arm verbatim,
  the keep without the token, a "live or taken" crash law) was rejected: in the taken state raft's state and the
  records are the stopper's and die with the process, so the crash law needs the stop to leave them inside
  `rnDurInvK`, which is keep mode anyway, and (B) would restate T2's proved laws and re-prove P6's
  `memberDur_crash`. (A) leaves `memberKeepR`, P6 and P5's `memberStop.law` unchanged. Its cost is P5s's G2: the keep
  mode of `newRaftNode`/`raftNode.start`/`run`/`Start` over `srvBuiltGK` (`rnDoneEscK`, `onStop` leaving the records;
  `notes/etcd-dist-p5s.md` §6, about 0.7-1.4k lines), which P4 now needs before it can use the arm.
- **C3:** the success arm states `νk = γrn.walK ∧ h = γrn.wal.h`.
- **C2:** the keeps are in the success arm only. "Keeps, or the fresh areas given back" needs `bootstrapContract`'s
  error post (a bare `⌜err ≠ nil⌝`) to return the fresh areas, the same mechanism as B4 (§5), so it goes with B4.

**`Serve_distR`.** Attempts: a forged `Γ` with a program-owned lessor name used against a lease axiom (none applies
at `.none`; `kvCongr` pins `lm`); a stale lessor fact at `Γ.ls mid` (no axiom mints one at `.none`); two servers on
one name (post `True`, nothing reads `γl`); two `Serve`s for one member (each consumes an exclusive `memberUpL`);
re-listen after a crash (an error at worst, no panic); cross-world entailment (none). Caveat C1, **Condition L**, now
in the docstring: sound only while no axiom reads `Γ.ls`/`Γ.au` at auth off and `.none`; any change that would
(a lease axiom at `.none`, mode-agnostic lease axioms, `kvCongr` dropping `lm`) restores `γl = Γ.ls mid` or
re-reviews it. C2 (a redundant conjunct) and C3 (also covers first incarnations) are harmless.

**`serve_dist`.** Attempts: a stop right on the auth-on arm (it is `True`); `GracefulStop` before `gs.Serve` runs
(grpc returns `ErrServerStopped`; 200 raced runs, no panic); an error after `Listen` (weaker post); the existential
`E` (pinned by the server's facts). Caveats, in the docstring: C4, an axiom only at the concrete translated
`f := @! …dist.server.serve`, never `∀ f` (an `f` returning `(nil, nil)` mints `G`); C5, the Go-change route also
needs a **`serve_distR`** (restarts serve too), or only first incarnations stop.

**`GracefulStop_dist`.** The 11-26 text with `G` for `grpcServing`. New attack: at `G := True` the spec is false
(readers from nothing, a doubled backend close), so: C6, each axiom at **one exclusive trusted `opaque G`** with no
law, never `axiom … : ∀ G, …` (the opaque enters `etc/tcb-baseline.txt`); C7, the axiom's docstring carries the
11-26 fixes F1, F4, F5.

## 4. Recommendation

**Route (c): no Go change now.** P4 (`member_crash_boot`) is proved over today's program from `specG_distK` (fixed, at
`on = false`), `specC_dist`, `Serve_dist` and `Serve_distR`, plus what it has (`hboot`, `hstop`, `hcrash`); it needs
neither `serve_dist` nor `GracefulStop_dist`. The cost: `etcd_safe` does not cover HardStop's shutdown on a member
machine (single-process, `restartN` and `restart1` do; a graceful stop's image is a crash image). The 11-26 decision
says `etcd_safe` should cover it, so the graceful stop (§2's diff, `serve_dist`, `serve_distR`, `GracefulStop_dist`)
is a later step if you want it there. Prerequisites of P4: the re-review of `specG_distK`, and G2's keep-mode specs.

**Lessor names: option (3).** At auth off and `.none`, each first start other than the very first allocates a
fresh lessor name (`lease.lessorSlot_alloc`; `Hγa` is `True` at auth off) and serves with `Serve_distR`, which takes
any `γl`. The keep slot needs no names, and no approved axiom changes. AR-2 found no refutation; it rests on
Condition L and does not extend to `.mono`/`.revocable` or auth on. (MG-4's option (2), the names in the keep slot,
fails on B4: `NewServer_dist` consumes `Hlslot`.)

## 5. Open: a crash inside the first `NewServer` (B4), and its error arm

`specG_distK` is a triple, so its exclusive precondition (`raftState … init`, `nodeVacant`, the fresh areas,
`Hlslot`) is the callee's until it returns: a crash during the call, or an error return, leaves the generation's
keep slot with neither `memberFirst` nor the keeps. Options:
- **(i) Crash-aware precondition:** `NewServer`'s spec gives `memberFirst` back on a crash inside it (a Perennial
  crash-aware triple, or a keep slot invariant `NewServer` updates atomically at `wal.Create`). Most faithful, most
  work (B4's design).
- **(ii) Error arm gives the areas back:** `bootstrapContract`'s error post returns the fresh areas when no WAL was
  created, and `specG_distK`'s error arm returns them; covers the error path, not a crash mid-call.
- **(iii) Scope the class:** the closed theorem's crash premise excludes a crash during a member's first
  `NewServer` (a trace-level premise to state and justify).
Recommendation: (ii) now (an internal contract change, no trust), with (i) as B4's design; (iii) only if (i) is
judged too costly. This is a coordinator decision.
