# Non-author review: kvscw-r1a (the uber-applier's full wrapper; `txn.Warn*` narrowed)

2026-12-06. Reviewer: fresh, non-author (axiom skill). Branch `origin/kvscw-r1aprime/2026-12-06`, head `15bb96cc50`,
against `origin/lean`. Read-only worktree, now removed. No Lean runs. Go: go1.27.3, etcd fork `a86c6b48653c` (module
cache `github.com/upamanyus/etcd/{server,api,pkg}/v3@v3.0.0-20261205215301-a86c6b48653c`), protobuf-go v1.36.12.

## Verdict

**Survives.** I found no Go path at the pin where the uber-applier's `Apply` (or `dispatch`) runs on a request that
was not just decoded into a fresh struct. I also found no goroutine that could write `CompactionRequest.Physical`,
`DowngradeVersionTestRequest.Ver` or the presence-only requests' `unknownFields` of an applied request. The four
axioms whose claim grows have Go bodies that never construct a wrapper or reach `uberApplier.Apply`, so for them the
weaker `srvUberOn` contract is vacuous. The `Warn*` narrowing removes the failure: I re-ran the author's tests and
got 10/10 dying before the fix and 10/10 clean after it under `-race`. The nomention list of 7 matches the semantic
check. I could not recompute it here (no Lean), and my textual cross-check was inconclusive (F3).

## What changed in the trusted statements (checked against `git diff origin/lean...HEAD`)

- `apply.uberKVC` (`ApplyFnKVL.lean:74`) and `apply.uberAdmC` (`ApplyFnAdminL.lean:69`): inside the `□ ∀ …` method
  triple, the pre `apply.irrWrapperIs r rq skip` became `apply.irrWrapperFullIs r rq skip`. Nothing else changed.
  Both sit in `srvUberOn` (`ServerOnDefs.lean:254`, body unchanged), and `srvUberOn` sits in `srvKVInvsM`/`acInv`.
- `irrWrapperFullIs` (new, `InvRequest.lean:693`) is `irrWrapperIs` with `internalRaftRequestFullIs` in place of
  `internalRaftRequestIs`. `internalRaftRequestFullIs`, `irrMarshalExtraIs` and the predicates under them have
  unchanged bodies (only docstrings changed), so `proto.MarshalIRR.wp_proof`'s statement is unchanged.
- `txn.WarnOfExpensiveRequest.spec` and `WarnOfFailedRequest.spec`: in the pre,
  `apply.internalRaftRequestIs p rq` became `apply.internalRaftRequestFullIs p rq`. This strengthens the pre, so the
  axioms claim less.
- The proved specs changed in step: `pbutil.MustUnmarshalMessage.specIRR` (post, proved by `wp_proofIRR`), plus
  `apply.Apply.spec`, `uberApplier.Apply.spec` and `uberApplier.dispatch.spec`.
- The two notes commits after the Lean commit `9929219107` (10:58) touch no `.lean` file. The nomention log
  (11:15) is therefore of the reviewed statements.

Variance: in all four axioms `srvUberOn` sits in the precondition (a persistent server invariant). A stronger pre
inside the packaged triple makes the packaged triple weaker, so each axiom's pre is easier to meet and the axiom
claims more. The extra claim is exactly this: "the body is safe even if the uber-applier's `Apply` is only known to
work on a full wrapper". That claim is only at risk if the body itself calls `Apply` through that contract with
something else.

## Attacks tried

1. **Every call site of the uber-applier.** I grepped the fork's non-test server module for `uberApply`,
   `UberApplier`, `.Apply(`, `.dispatch(` and `InternalRaftRequestWrapper{`:
   - `apply/apply.go:46`: the only call of `UberApplier.Apply`. The wrapper is built at `:41` around
     `&raftReq`, where `raftReq` is a fresh local (`:28`) filled by `pbutil.MustUnmarshalMessage` (`:29`), which is
     `proto.Unmarshal` with default options and no aliasing.
   - `uber_applier.go:88` and `auth.go:59`: the chain, passing `r` on unchanged.
   - `server.go:392, 1191`: construction only.

   `apply.Apply`'s only caller is `applyEntryNormal` (`server.go:2008`). Its only caller is `EtcdServer.apply`, for
   `EntryNormal`, in both `ApplyBoth` and `ApplyV2storeOnly`. This fork has no separate v2 apply and no
   `applyV2`/v2-store request path. Matches the author's table.
2. **The request shared with the proposer or the wait registry.** The proposer marshals its own request to bytes
   (`processInternalRaftRequestOnce`). The wait registry holds a channel keyed by id, never the request. The applied
   object is the decoder's fresh struct and is distinct even on a one-node leader.
   - What leaves `Apply` is `ar` (fresh `Result`, fresh responses), sent with `s.w.Trigger`.
   - The NOSPACE goroutine in `applyEntryNormal` proposes a fresh `&pb.InternalRaftRequest{Alarm: a}`.
3. **Raft applying the same entry twice (WAL replay, `shouldApplyV3 = false`).** Each pass decodes again into a new
   local, so no request object is ever reused.
4. **Snapshot/restore.** `applySnapshot` builds a new uber-applier (`server.go:1191`) and applies nothing through it.
5. **Writers inside the chain and goroutines.**
   - `apply/` and `txn/` contain no `go` statement.
   - No `Reset`/`Merge`/`SetUnknown`, and no write to `.Physical` or `.Ver` (`backend.go:272, 301` only read
     `r.Ver`, and those are `DowngradeInfoSet`'s).
   - The Debug `zap.Stringer` at `apply.go:30` formats synchronously and only reads.
   - The api module has no lazy-decoded fields (no `lazy` in `etcdserverpb`/`membershippb`/`authpb`), so `String()`
     triggers no lazy-unmarshal writes.
   - Decoding copies strings, bytes and unknown fields out of `e.Data`.
6. **Do the four axioms' bodies reach the uber-applier?**
   - `EtcdServer.leaseTimeToLive` (`v3_server.go:637`) and `rangeStream` (`:198`) contain no
     `apply`/`uber`/`raftRequest` call: a lessor lookup or forward, and an mvcc range.
   - `NewPeerHandler` (`etcdhttp/peer.go:44`) builds a mux over raft, members, promote, lease, downgrade and hashKV
     handlers. They step raft or propose; none applies synchronously.
   - `etcdstart.Serve` (`examples/lib/etcdstart/common.go:217`) builds `v3rpc.Server` and runs `go gs.Serve(l)`. Its
     handlers propose and wait, and applying happens on the apply job started earlier by `Start`, which is proved.

   No body constructs a wrapper.
7. **Does the full predicate cover what `String()` formats?** I listed by reflection every field of every struct
   reachable from `pb.InternalRaftRequest`, including oneof wrappers (160 fields). Each exported sub-message field
   appears in some `structFieldRef` predicate of the tree, and the top-level fields through `irrField`.
   `irrUfRo` (`PbIrrUf.lean:198`) covers every one of the 30 sub-messages' `unknownFields`, including
   `DowngradeVersionTest` and the five presence-only requests, so `presentUfIs` is redundant beside `irrUfIs` for
   the `Warn*` pre (harmless). This is a textual check, not a proof of exact correspondence (F4).
8. **Re-ran the author's Go test** (`notes/axiom-review/warn-fix-gotest/`), in a scratch copy:
   - `TestWarnBefore`: 10/10 children `panic: runtime error: unsafe.String: ptr is nil and len is not zero`
     (5.3 s).
   - `TestWarnAfterRace` under `-race`: 10/10 `WARN-RESULT returned`, no race report (11.3 s).
   - I did not re-run `TestWarnAfter` (287 s on the author's run).
   - The warnings format eagerly: `zap.String("request", reqStringer.String())` at `txn/util.go:47` and `:97`, so the
     `zap.NewNop()` logger does not hide the read.

## Findings, ranked

- **F1 (informational, no action): the claim-more is vacuous for the four axioms.** None of their bodies calls
  `uberApplier.Apply`, and the only real call is the proved `apply.Apply` on a fresh decode. The note's sentence
  "`Serve_dist` runs the server whose apply job is the chain above" overstates it slightly: `etcdstart.Serve` only
  serves gRPC on an already started member, whose apply job `Start` launched. Suggested wording: "serves a started
  member; its apply job (started by `Start`, proved) is the chain above".
- **F2 (minor, docstring): the coordinator's brief says `NewPeerHandler_dist` mentions the contracts through
  `isServerReqM`.** `isServerReqM` (`ReqOn.lean:642`, via `srvReqFieldsAtM`) does not reach `srvUberOn`.
  `monitorStorageVersion`, which takes `isServerReqM`, is correctly not on the list. The reach is presumably through
  `srvPeerServeOk`. This only matters for where the README row points.
- **F3 (process): nomention completeness.** The tool walks definitions semantically (`opaqueClosure`), and its run
  postdates the Lean commit. It lists exactly 7 axioms, all reviewed here: the four above, `proto.MarshalIRR`
  (statement unchanged) and the two `Warn*`. Spot checks agree:
  - `monitorStorageVersion`, `monitorClusterVersions`, the `etcd_dist.authd.*On_dist` client axioms, `Watch_dist`,
    `etcd_noRefusal` and `etcd_noOtherRefusal` do not reach the five names.
  - No other `NewServer*` axiom exists (`srvUberOn` is established by the proved `srvUberOn_of_kit`).

  A textual reachability script over `def`/`abbrev` bodies was too noisy to confirm this independently (generic short
  names). Two limits: the list covers axioms in some root's trust base only, and it depends on `importModules` seeing
  `@[no_expose]` bodies such as `acInv`. It must see them, since the four are found through `acInv`/`srvKVInvsM`.
- **F4 (pre-existing, outside this change):** the `Warn*` pre is now as complete as `MarshalIRR`'s, field for field,
  so any remaining gap is shared with `MarshalIRR`'s earlier reviews. The atomic `state` (message-info) stores of
  `ProtoReflect` remain as recorded in `warn-request-size-frame.md` ("known not covered").

Not tried: a Lean counterexample (none was found to build); the full `TestWarnAfter` (64 MiB); a whole-server Go run
hunting for concurrent writers (reading shows none can exist: one call site, a fresh local, no goroutines in the
chain).

## Row for `notes/axiom-review/README.md`

```
| [warn-fix-full-wrapper](warn-fix-full-wrapper.md) | kvscw-r1a (`15bb96cc50`): `apply.uberKVC`/`uberAdmC` (in `srvUberOn`) take `apply.irrWrapperFullIs`, so `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`, `etcd_dist.NewPeerHandler_dist`, `etcd_dist.Serve_dist` claim more; `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` take `internalRaftRequestFullIs` (claim less) | **survives** (2026-12-06, fresh non-author review; Go at `a86c6b48653c`, go1.27.3; no Lean run): `uberApplier.Apply`'s only call is `apply/apply.go:46` on a fresh local decoded by `proto.Unmarshal` (no alias, no lazy fields), reached only from `applyEntryNormal` (both `ApplyBoth` and the `ApplyV2storeOnly` replay re-decode; no v2 apply, `applySnapshot` builds but applies nothing); no goroutine in `apply/`/`txn/`, no writer of `Physical`/`Ver`/`unknownFields`, the proposer's request is a separate object; none of the four axioms' bodies (`v3_server.go:198, 637`, `etcdhttp/peer.go:44`, `etcdstart/common.go:217`) builds a wrapper or applies, so their extra claim is vacuous. `Warn*`: re-run, before 10/10 `unsafe.String` panic, after `-race` 10/10 clean. nomention's 7 consistent with spot checks. Wording: `Serve` serves a started member (the apply job is `Start`'s) |
```
