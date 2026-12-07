# h10d: closing the backend at the stop with the auth store at `.on γa` (read-only survey)

Worktree read: /shared/etcd-grove-wt/nomode-n3-5a-req at a90655e1c6 (h9b's head). No Lean was run and nothing was edited.
Go: fork `upamanyus/etcd` at the pin `a86c6b486` (etc/goose.py:372ff), fetched read-only to
(a session scratchpad, not kept)/etcdsrc.
Paths below are relative to the worktree. `D` = Proof/go_etcd_io/etcd/server/v3/etcdserver, `A` = Proof/go_etcd_io/etcd/server/v3/auth.

## Recommendation (short)
Use design **(c), "never enabled ⇒ no auth reader"**: a new ghost lemma in the auth package, proved, plus a small
change to the currency invariant. At `ρ.rd.kv.au = false`, which is the only scope the stop has (`srvStop.scope`), it releases
`authOpenQ` without collecting any reader ticket. It matches what Go guarantees exactly: with auth never enabled,
every non-apply path returns before `lockedReadTx`. No axiom text or meaning changes, and no `TopLevel*` changes. The
work stays in the auth package and the stop's proof (about 10 files, about 300 lines). The census, design (a), is
needed only for a future au = true stop. It is much larger, it changes what `Serve_dist` means (through
`memberUpL*`), and its Go footing is weak (Q5).

## Q1. How mvcc does it: a full census, not "release with readers outstanding"
mvcc does **not** release its share while readers are outstanding. The stop collects **every** store reader token:
- `srvKeepRdN_total` (D/StopShutdown.lean:381-387): `srvKeepRdN + 1 + srvRevokePoolN + 1 = mvccReaderN`. The parts are:
  - the tokens `NewServer` kept for the stop: `srvStop.censusPart` (D/StopApi.lean:56-70), `srvKeepRdN` (D/InvRestart.lean:689);
  - the compactor's token at retention 0: `srvStop.census_readers` (D/StopApi.lean:176-193);
  - the serving stock's tokens, which the stop request returns: `srvStopReaders = mvccReaders E.γ srvRevokePoolN`
    (D/InvRestart.lean:546);
  - the apply thread's token (`Hrdk`, StopShutdown:567).
- The API's "64 request readers" were not dropped. Since per-type stage B3 the gRPC runs **borrow** from the run pool,
  which is built from the raw stock `srvServeStock` (D/InvServe.lean:151-154). The run pool is built only at the serve step
  (`srvRunPool_init`). The proved stops are those of members that never served through gRPC: restart, restart1 and
  restartN. These return the raw stock through `srvStopReaders_intro` (D/StopReaders.lean:53;
  restart1/Defs.lean:88-108). A served member's stop exists only as the draft hypothesis `GracefulStop_dist.spec`
  (Spec/.../dist/GracefulStopDist.lean:57-62, at auth off, "A definition only: no axiom asserts it").
- `mvccClosed_rest.law` (Spec/.../mvcc/Api.lean:1155-1158) needs `mvccReaders γ mvccReaderN`, which is all of them. It is a
  **law proved** (`mvccClosed_rest.law_holds`, Proof/.../mvcc/Api/ClosedLaw.lean:63), re-exported as
  `mvccApi_mvccClosed_rest_law_holds` (mvcc/ApiResults.lean:253) and passed by the Links as `hCR`. It is not an axiom
  and not a premise of any top-level result.
- `stop_census_open` (D/StopCensus.lean:45-84) joins these into `bOpen 1`: the closed store's rest, the two counted
  slots, `bOpen half` (the constructors' half, `srvSnapRes`) and the pool of `rdPoolN + authRdN` rdOpen shares.
  The auth store's *slot* shares (`authRdN`) are already in this pool (`bkRPool_shares`). The missing piece at `.on γa` is
  only the open-token quarter `authOpenQ` (D/AuthBkHook.lean:32). `srvSnapRes` holds only `srvOpenQ (.on _) = 1/4`
  (D/InvRest.lean:216-219), and StopShutdown:508 `hq` assumes `.off`.

## Q2. Who holds the auth reader tickets at `.on γa` (NewServer.lean; NewServerR.lean mirrors it)
The source is `authRdSupply RD = authRdN - 1` copies of `RD` (D/AuthSnapKit.lean:55), with `authRdN = rdPoolN + 2^7 = 2^28 + 128`
(Proof/.../backend/RdPool.lean:48,58). Each `RD` is `auth.authRd` = enabledMu slot ∗ cache slot ∗ `beRd` (beMu slot ∗
`rdTicketM` = 2 tokens of `γa.rdt`) ∗ R (A/InvAuth.lean:3077-3089).

| holder | count | where | kind | reads the auth backend at run time? |
|---|---|---|---|---|
| apply thread's auth row (`authApplyResB`; Recover's reads) | 1 (`HRD`) | NewServer:1251, NewServerR:1336, used at NewServerR:2229 | owned, back at `sched.Stop` (`applyResStopR`) | yes (Recover, apply's checks via `lockedReadTx.specL`) |
| apply thread's KV (`apply.kvOwn`) | 1 (`HRD2`) | NewServer:1252/3028, NewServerR:1337/2693,2836 | owned, back at `sched.Stop` | yes (apply's permission checks) |
| compactor (`srvCompactR`) | 1 (`HRDC`) | NewServer:1255/2479-2512, CompactEnv:74 | owned by the compactor's run. With no compactor (retention 0) it is **dropped** (NewServer:2484 `ileft`) | via `Compact` → `raftRequest` → `AuthInfoFromCtx`, which checks enabled first |
| revocation inner pool `srvRevokeInnerPool` (in `srvRevokeBuilt`) | `srvRevokePoolN = 2^28 - 1` | NewServer:2316-2347 (`threadPool.initL`), NewServerR:2372-2398 | **persistent** thread pool (RevokeCtx:121-124,161-164), never returned | borrowers at level 2: the revoker's inner goroutines (`WithRoot`, `LeaseRevoke`), the gRPC runs (`srvRevokeBuilt_innerBorrow`), and the in-process example requests (restart*/put.lean:151, check.lean:219) |
| `publishV3` (`srvReadyCloser`, InvMonitors:166) | 1 (`HRDP`) | NewServer:2356-2361, NewServerR:2407 | consumed by a `GoAttach` goroutine | `raftRequest` → `AuthInfoFromCtx` (enabled check first) |
| dropped | 124 | NewServer:2356 `⟨HRDP, -⟩`, NewServerR:2407 | gone | — |

(`authRdN - 1 = 2^28 + 127` = 3 + (2^28 - 1) + 1 + 124.) The error path collects all of them before anything is handed out:
`authAbandonM` (D/AuthSrv.lean:114; NewServer:1505-1513).
Go readers of the auth store's backend (`lockedReadTx`, store.go:947) are only `CheckPassword` (store.go:374),
`isOpPermitted` (store.go:888) and `IsAdminPermitted` (store.go:929). **Each of them is guarded by `IsAuthEnabled()`
first** (store.go:366, 870, 922). `Recover` (store.go:403) and the admin writes (`BatchTx`, including `HasRole`, which is called from
apply/auth.go:235) are the apply thread's. `WithRoot` (store.go:1181) and `AuthInfoFromCtx` (store.go:1078) read no
backend.

## Q3. Is there an auth-side analogue that avoids collecting every ticket?
mvcc has no "closed" mechanism of that kind (Q1): it uses the census. The auth store's currency invariant `curInv` (A/InvAuth.lean:1122-1126)
releases the currency whole only when no deposit is in (`n = 0`). Today the only ways to prove `n = 0` are `Recover`, which holds beMu's
write lock, and `authRd_abandon` (A/InvAuth.lean:3250), which holds all `2N` tokens.
There **is** a sound analogue for exactly the m5a scope (`au = false`): a reader deposits only after `IsAuthEnabled()`
answered true. In the proof, the callers already hold `enabledVerdict (.on γa) true` at that point
(authStore__isOpPermitted.lean:76,128; `IsAuthEnabled.spec`'s post, Spec/.../auth/authStore__IsAuthEnabled.lean:32).
`enabledVerdict (.on γa) true` = ∃ i st, `authStateAt γa i st` ∧ `st.enabled` (A/Model.lean:989-993). At au = false no
recorded state is enabled. The facts behind that:
- `authHistTie` (D/KVApplyOn.lean:466-471) is persistent: `inv authTieN (∃ A, srvRLogLb A ∗ capAuth γa (bootState :: admStates γr.kv A))`;
- kvInv's `au = false → noAdminAbove` holds (h7a). With it, `admStates γk A = [srvAuthSt0]`. This needs an
  `admStates_noAdmin` lemma, analogous to `admStates_conf` (D/KVAuthModel.lean:80);
- `srvAuthSt0 = bump bootState` (D/KVAuthModelDefs.lean:30) and `bootState = ⟨false, 0, ∅, ∅, ∅⟩` (A/Steps.lean:103), so both are disabled.
So a persistent `authNeverOn γa := □ ∀ i st, authStateAt γa i st -∗ |={…}=> ⌜st.enabled = false⌝` is derivable on the
server side at au = false (same ingredients as h9b's `kvAuth_st0_of_lb`).
What it takes: a **new proved ghost lemma** in the auth package and a change to the currency invariant. **No change to
`authStore.Close.spec`** (Go's `Close`, store.go:327-335, returns early when disabled and blocks nothing, so it is the wrong place).
Nothing that the serving side's axioms mention changes (Q4).

## Q4. Candidate designs

### (a) Auth-ticket census through the stop request (h9b's option a)
Text changes:
- `srvRevokeInnerPool`/`srvRevokeBuilt` (D/RevokeCtx.lean:121-167, h9a's area) become cancelable
  (`threadPool.isThreadPoolCL`, `cancelL`, `reclaimL`, which already exist: .lake/packages/perennial/Perennial/Proof/ThreadPool.lean:419-553).
  Borrowers then need a `poolOpen` share. The share cannot live in the persistent `srvRevokeBuilt`, `srvRevokeCtx` or `isServerRunC`, so it has to be
  threaded to the revoker (from `run`), to `memberUp*`/`memberUpL*` and to the in-process examples.
- `cancelL` returns only the `m` copies left plus `b` loans with their level tokens. The copies lent out stay with the borrowers.
  So the stop also needs **b = 0**. It must therefore run after `s.wg.Wait()`, and needs a receipt protocol that returns the revoker
  goroutines' loans and shares, as `stop_monitorRT` does for the monitor with `goWaited`.
- `srvStopReaders`/`srvStopReq` (D/InvRestart.lean:546-562) carry the shares or tickets. `srvStop.keep`/`censusPart` (StopApi:56) keep the
  124 dropped tickets and, at retention 0, the compactor's. `srvReadyCloser` (publishV3) has to borrow instead of owning.
- NewServer/NewServerR distribution; StopApi/StopShutdown; HardStop.spec; restart/restart1/restartN Defs, stop and put/check;
  etcdstart Served/Start (`kvServeStocks_pools`); MemberLessor; revokeExpiredLeases/LeaseRun.
Axioms: no axiom *text* names any of these. My script over all `axiom` declarations found only `etcd_noOtherRefusal`
(v3rpc/NoRefusal.lean:102), which names `isServerReqM` and is unaffected. But `Serve_dist.wp_proof` (ServeDist.lean:118) takes
`memberUpL`/`memberUpOnL` (Spec/.../dist/ServeDist.lean:90-91), and these hold `srvRevokeBuilt` and `srvStopRight … (srvStopReq …)`
(MemberLessor.lean:103-121). Polarity:
- giving Serve a `poolOpen` share is more resource in a precondition: the axiom claims less;
- a bigger `srvStopReq` inside `srvStopRight` is sound only by the docstring's argument "Serve never sends on `s.stop`" (ServeDist.lean:96-100).
The meaning changes either way, so it needs an axiom review. The draft `GracefulStop_dist.spec` would have to return the shares (it claims more).
`bootstrap.wp_proofRestart` (D/bootstrapRestart.lean:104): none of these names appear in its spec file. `PeerServe_dist` and
`NewServer_dist` are theorems, not axioms (PeerServeDist.lean:35, NewServerDist.lean:36).
Size: about 20 files and 600-1000 lines, including a new receipt protocol, across h9a's area and the dist line.

### (b) A stronger `authStore.Close` spec that returns the currency (h9b's option b)
At au = true it is unsound against Go: `Close` neither waits for readers nor stops them, and `as.enabled` stays true, so
`isOpPermitted` still reaches `lockedReadTx` (store.go:327-335). At au = false it is (c) attached to a Go call for no reason.
`authCloseOk` is also where the trusted auth-close review sits (InvRestart.lean:663-668, `notes/axiom-review/auth-close.md`), so touching it costs a review. Not recommended.

### (c) "Never enabled ⇒ no auth reader" (recommended)
Text changes, all proved and none in an axiom (my script over every `axiom` found none of `authCur`, `curInv`, `authCurInv`,
`authRdTotal`, `beRd`, `authRd`, `rdTicketM`, `beCurM`, `authBkLife`, `authAbandonM`, `authRdSupply`, `authOpenQ`,
`authOpenM`, `authInv`, `authApplyResPre`, `srvAuthApplyResB`; `authSchemaSrv` is a proved def, AuthRealSrv.lean:198):
1. A/InvAuth.lean `curInv` (1122): each deposit also carries the depositor's `enabledVerdict (.on γa) true`, and there is a
   third branch, "closed off": `authBkCur γa ½ γc ∗ authNeverOn γa ∗ ⌜n = 0⌝`. `beCurM_lend` (3107) takes the witness in
   `.on γa`. In the closed-off branch the witness contradicts `authNeverOn`, so no reader enters after the close. On return,
   a reader still finds the live branch, because closing with `n > 0` is refuted.
2. New `authRd_abandon_off`: `authNeverOn γa -∗ authRdTotal γa N -∗ authWHeld γa T -∗ authPubTok γa -∗
   authBkLife γa T K ={⊤}=∗ K`, with no reader tickets. It is `authRd_abandon`'s proof (3250-3290) with `n = 0` coming from the
   deposits' witnesses. `authRd_abandon` gains the third case (refuted like the abandoned one).
   Mask detail: `authNeverOn` opens `authTieN` and kvInv, which must be disjoint from `curN`, or derive the contradiction before opening `curInv`.
3. Spec/.../auth/authStore__lockedReadTx.lean: the spec takes `enabledVerdict M true` (it already requires `M.isOn`). The same
   for `specLb` (A/ReadLb.lean:56) and `specL` (A/LatestAdmin.lean:186). Their callers already hold the verdict:
   isOpPermitted (76/128), IsAdminPermitted, CheckPassword, and the Fresh/FreshCheck/FreshAdmin/Latest variants.
   This is a Spec/ change, so it needs a `notes/specs-only/ledger.md` entry first and `interface/` regenerated for the auth API.
4. Server side:
   - `authNeverOn_of_noAdmin`, from `authHistTie` + kvInv(au = false) + `admStates_noAdmin`, plus `srvAuthSt0.enabled = false` (holds by `rfl`);
   - in AuthSrv, the closed-off counterpart of `authAbandonM` (`authOpenM` from `authApplyResPre`/`srvAuthApplyResB` + `authNeverOn`);
   - `stop_cleanup_image` (D/StopShutdown.lean:399ff): `bOpen authOpenQ` joined with the `1/4` through `authOpenM_join`
     (AuthSrv:121) gives the `½` that `stop_census_open` takes. Lend and observe the auth buckets for the image before releasing.
   No change to `srvStopReq`/`srvStopReaders`/`srvServeStock`/`srvRevokeBuilt`/`memberUp*`. h9b's `srvStop.scope` → `⌜ρ.rd.kv.au = false⌝` is what supplies au = false.
Axiom polarity: none affected. `Serve_dist`, `etcd_noOtherRefusal` and `bootstrap.wp_proofRestart` unfold to none of the changed defs.
Size: about 8-12 files, about 250-350 lines. Auth package about 150, server side about 120. It also serves NewServerR's `srvStop.keep` (h9b item 3), so
the keep needs no auth tickets.
Limits: it proves the stop only at au = false, which is the stop's scope today. An au = true stop still needs (a), and per Q5 Go
itself does not guarantee one.

## Q5. Does Go's stop path guarantee no auth-backend read after `be.Close()`?
**Not in general. Yes when auth was never enabled.**
- `run`'s defer (server/etcdserver/server.go:819-836): `close(stopping)`, `cancel()`, `sched.Stop()` (apply done), `s.wg.Wait()`
  (GoAttach goroutines: the revoker, publishV3, monitors), `s.r.stop()`, `s.Cleanup()`, `close(done)`.
- `Cleanup` (server.go:948-968): `lessor.Stop`, `kv.Close`, `authStore.Close`, then under `bemu` `be.Close`, then `compactor.Stop`.
- `authStore.Close` (server/auth/store.go:327-335) only calls `tokenProvider.disable()` when enabled. It neither sets
  `enabled = false` nor blocks readers.
- `backend.Close` (server/storage/backend/backend.go:484-490) → the final `CommitAndStop` takes `readTx.Lock()`
  (batch_tx.go:368-379). It waits for read transactions already in progress but does not prevent new ones (the nil read tx after the last
  commit: `issues/etcd-read-after-backend-close-panic.md`).
- gRPC handlers are not `s.wg` goroutines. `embed.Etcd.Close` stops them first (`stopServers`, embed/etcd.go:441-447, 487-522), but on timeout
  it falls back to `grpc.Stop()`, and a self-stop (member removal) leaves gRPC serving (the existing issue).
- So with auth enabled, a request in flight or still arriving can reach `isOpPermitted`/`IsAdminPermitted`/`CheckPassword` →
  `lockedReadTx` (store.go:888/929/374) after `be.Close`. This is the auth-store variant of the same root cause as
  `issues/etcd-read-after-backend-close-panic.md` and is not recorded separately. The lead may want to add a line to that issue or a `nonissues/` note.
- With auth never enabled, all three return at the `IsAuthEnabled()` check (store.go:366, 870, 922). The only other readers,
  `Recover` and the admin writes, belong to the apply thread, which `sched.Stop()` ends before `Cleanup`. Design (c) is exactly this argument.
