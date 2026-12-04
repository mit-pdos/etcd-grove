# r24: axiom review of `grpc.Server.Serve` and `Serve_dist` after F4 (design C)

Reviewer r24 (grpc lead 5), 2026-12-04. Read-only review of branch `grpc-f4i/2026-12-04` @ `1791cf90af`
(worktree `/shared/etcd-grove-wt/grpc-f4i`), against its merge base with `origin/lean` `3ad3301c28`.
Method: the `axiom` skill (claims, then the Go code, then attacks). The change's docstrings, ledger text and
BEFORE-AFTER.md were not taken as evidence. Every judgment below comes from the statements and the code
cited. No Lean was run on this host. One Go test was run (below).

## Verdicts

| Target | Verdict |
|---|---|
| `grpc.Server.Serve.wp_proof` (`Spec/google_golang_org/grpc/Server__Serve.lean`, axiom `Proof/google_golang_org/grpc/Server__Serve.lean:60`) | **SOUND WITH CAVEATS**: for every table `Svc` the new statement follows from the pre-F4 one. Go's real `handlersWG` counter stays below `T` (`2^30`), and Go panics only at `2^31`. |
| `Serve_dist.wp_proof` (`Spec/.../etcd/dist/ServeDist.lean:76-94`, axiom `Proof/.../etcd/dist/ServeDist.lean:96`) | **SOUND**: its text is unchanged. The only change in meaning is that the `srvLevels` premise is stronger (`6 ≤ T`, was `5 ≤ T`), so the axiom is weaker. Its statement mentions no run contract. |
| `etc/axiom-tok-allow.txt` entry for `Serve` + `finding_key` change in `etc/axiom-tok-check.py:134-142` | **SOUND**: the new keys name the same two findings with the same counts, now at the point `LS:0:threadBound GF - 1`. The key is still the finding's whole text with spaces and `, ` normalised, so it accepts nothing new. |
| Top-level statements | **No change.** No `Spec/**/TopLevelRobustness.lean`, `TopLevelDefs.lean` body, `Net/Statement` or `Robustness` text changed. `srvLevelK` appears there only in docstrings. |

No counterexample was found.

## 1. Can a Go program panic while the new statements give a no-panic triple?

**The claims, as the statement has them.** `Serve.spec` (`Spec/google_golang_org/grpc/Server__Serve.lean:41-45`)
takes `[ThreadBoundLe GF (2^30)]` and `grpcServeTok gs lis a Svc` and returns `True`. The run contracts are reached
only through `grpcServeTok` → `grpcServeTokAt`/`grpcServeTokOn` → `grpcServes Svc …`
(`Proof/google_golang_org/grpc/InvGrpcRun.lean:223-247`, `:178-181`) → `grpcServesEnt` (`:155-174`), and always
positively: under `∀`, on the right of `-∗`, under `∃`/`∗`/`if`. The table `Svc` is a universally quantified
parameter. The other conjuncts that mention `Svc` (`grpcAddrAt`/`grpcLisAt`, `grpcRepliesBounded`) contain no run
contract and no `threadTok` (grep of `InvGrpcWire.lean`, `InvGrpcServer.lean`).

**The new statement is implied by the old one, for each `Svc`.** Fix `Svc`. The new contracts entail the old texts
for the same `Spec`:
- `grpcRunOkMdC_old` (`InvGrpcRun.lean:812`) and `grpcStreamRunOkC_old` (`:846`) prove it by `threadTok_top`
  (`ThreadTokTop.lean:51`): `threadTok ⊣⊢ levelsToks 0 (T-1) 1 ∗ levelTok (T-1)`. I checked this against
  Perennial's definitions: `threadTok = threadToksFrom 0 1 = levelsToks 0 T 1`, so this is
  `.lake/packages/perennial/Perennial/GooseLang/Threads.lean:118-134`, peeling off the last level.
- For `grpcRunNRMd` no such lemma is proved (caveat C1). Its token clauses are identical to `grpcRunOkMd`'s
  (`InvGrpcBase.lean:1148-1159`); it only has extra post conjuncts, so the same framing proof applies word for word.

So new-pre(`Svc`) ⊢ old-pre(`Svc`), and the old axiom at `Svc` gives the new one at `Svc`.

This is a per-instance argument. It is needed because the single-process table `grpcGoSvc` builds its entries'
specs from `grpcRunOkMd` itself (`grpcGoEntry`, `Proof/google_golang_org/grpc/InvGrpc.lean:264-268`), in a negative
position inside the contract. Pointwise implication of the definitions alone would not cover that case, but `Svc`
being a parameter does: the old axiom quantified over that very table value too.

Of the other trusted statements, none gives a run contract to a user, so none is made stronger by the change. In
`Spec/`, only `Server__Serve.lean` mentions the contracts or `threadTokBelowTop`, and only in a docstring. The other
axioms in the files that mention the contracts do not state them: `etcdSvcRest`, `grpcSrvAtLis`, `grpcProtoCodec`,
the opaques `grpcCliPI`/`grpcSrvPI`, `noRefusalAt`, `Watch_dist`, `RequestProgress_dist`. In the client axioms the
contract appears only inside deposits that a client supplies.

**Directly against Go (the model and grpc-go v1.84.0).**
- The model, `models/grpc/server.go:1007-1012`: `serveStreams`' `HandleStreams` callback does `s.handlersWG.Add(1)`,
  then `go func(){ defer s.handlersWG.Done(); s.handleStream(st, stream) }()`.
- Real grpc-go v1.84.0, `server.go:1090-1107`: `Add(1)`, `streamQuota.acquire()`, then `go f()`, or a stream worker
  when `NumStreamWorkers > 0`. etcd sets neither `NumStreamWorkers` nor `WaitForHandlers` (grep of
  `.lake/go-src/etcd`).

In both, the counter counts the live handler goroutines plus at most one pending `Add` per connection-reader
goroutine. The callback runs synchronously on that goroutine. So the counter is below the number of live threads,
which is below `T ≤ 2^30`.

`WaitGroup.Add` panics exactly when the counter reaches `2^31`. I tested this on go1.27.3 (the pinned
`GO_TOOLCHAIN`), in `notes/axiom-review/grpc-serve-f4-review-gotest/` (output in `out.txt`):

```
Add(2^31-1): panic=<nil>
Add(2^31):   panic=sync: negative WaitGroup counter
counter 2^31-1, Add(1): panic=sync: negative WaitGroup counter
```

So no execution within the thread bound overflows `handlersWG`. The rest of `Serve`'s claims are textually
unchanged.

**Is giving the run only levels `0..T-2` consistent with the real handler goroutine?** Yes. The goroutine is a fresh
fork and has a whole token (`wp_fork_tok_upd`). The design keeps its top level in `handlersWG`'s invariant and lends
the rest to the run. `hwg.wp_fork` (`InvGrpcHandlersWG.lean:176-193`) composes this exactly:
- `R := threadTokBelowTop`, `Hsplit := threadTok_top`, `s = T-1`;
- the fork's post `threadTok` is rebuilt from `R` and the `levelTok s` that `Done` returns
  (`WaitGroup.wp_Done_of`, `:253`).

The run's interceptors and handler run synchronously on that goroutine and only ever get `threadTokBelowTop`.

**Can a proof get a level-`T-1` token twice, or forge one?**
- The change adds no axiom, `sorry` or opaque.
- `threadTokBelowTop` is an `abbrev` of Perennial's `levelsToks`, and `ThreadTokTop.lean` proves only an
  equivalence.
- `InvGrpcHandlersWG.lean` is made of theorems:
  - `init` allocates its invariant empty;
  - `start` and `wp_fork` swap one level-`s` token for one level-`p` token;
  - `wp_Add_of` and `wp_Done_of` move one token in or out against the counter.
- Its bound uses `levelToks_lt` and `levelToks_add_one_lt` (Perennial, `Threads.lean:300`, `:316`), per level. With
  `s = p = T-1`, the started and pending tokens are disjoint slots of one level, so `d + q < T` even holds.
- A handler holding `threadTokBelowTop` cannot rebuild `threadTok`: no law gives `levelTok (T-1)` from nothing, and a
  goroutine it forks gets its own fresh token.

## 2. Does the weakened `Serve` still justify `Serve_dist`?

`Serve_dist.spec`'s text is unchanged. It mentions `grpcRunNRMd` only in its docstring (`ServeDist.lean:57`), not in
the statement. Its one change in meaning is `srvLevels := srvLevelK ≤ threadBound GF`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/RevokeCtx.lean:76`), with
`srvLevelK = srvRevokeK + 2 = 6` (`RevokeLevels.lean:29`). That premise is stronger, so the axiom claims less.

The retirement argument needs the in-process path to hold at the new contracts. It does not need
`grpcRunOkMdC_old`, which only shows the direction new ⊢ old. The path:
- etcd's handlers meet the new contracts directly, through the adapters `grpcRunOkMd_of_pools` (`5 ≤ T`,
  `InvGrpcRun.lean:652`) and `grpcStreamRunOk_of_pools` (`6 ≤ T`, `:744`);
- both split `threadTokBelowTop` into levels 0-3 and 0-4 (`:618-634`), so all of etcd's levels lie below `T-1`;
- `srvLevels` at 6 supplies both bounds.

The dist statements fix `etcdThreads = 2^28` (`TopLevelDefs.lean:305`), which is at least 6. The other dist axioms
(`Watch_dist`, the auth and lease ones) do not mention the run contracts.

## 3. The axiom-tok entry and the checker

- **The walk.** `etc/AxiomTokCheck.lean:1036` turns `levelsToks l c n` into a token at `LS:l:c` (with `c`
  pretty-printed, here `threadBound GF - 1`). At `:1181-1188`, the point `*` counts only `T` and `F`, while `T` counts
  at every `LS` point. So the old `*` findings move to the point `LS:0:threadBound GF - 1`, with the same counts.
  f4i's VM log `/shared/tmp/zeldovich-proving-3/grpc/f4i/vm5.log` shows exactly these two findings for `Serve` and
  the two stale `*` keys; I take it as data, not as the change's argument.
- **The key.** Old: `level (\S+): (.*)$`. New: `level (.+?): (.*)$` with spaces removed from the level.
  - For a level without spaces, the old and new regexes split at the same `: ` (`\S+` cannot contain `: `), so those
    keys are unchanged.
  - A level with spaces used to fall back to `2:<whole why without spaces>`. No existing entry uses that form
    (`grep -c 2:level` = 0), so no key changed meaning silently.
  - In both forms the key is a deterministic function of the whole finding text, up to whitespace and `, `→`/`. The
    counts stay in the key, so a changed count or a new finding still fails the check.
  - The new key accepts nothing the old scheme would have refused, apart from spelling variants of the same pretty
    print.
- **The entry.** `etc/axiom-tok-allow.txt:40`: the same two findings (handed to a callback 1, supplied directly 0;
  produced 1, consumed 0), now at the LS level. The rest of the entry is unchanged. f4i's `vm6.log` reports
  `axiom-tok: ok`; I did not re-run it.

## 4. Top-level statements

`git diff 3ad3301c28 1791cf90af` touches, among statement-level files, only `Spec/google_golang_org/grpc/Server__Serve.lean`
and `Proof/.../etcd/dist/TopLevelDefs.lean`, and only their docstrings. `srvLevelK`/`srvLevels` appear in no
`Spec/**/TopLevelRobustness.lean`, nor in any definition body in `Net/Statement/` or `Robustness/`. The single-process
adequacy lemmas (`AdequacyMembers.lean`, `threadBound GF = max TB srvLevelK`) are proof-internal. Their bound now
rises to at least 6, which a closed theorem's own thread bound absorbs. f4i's `vm2.log` shows those targets built;
not re-checked here.

## Caveats

- **C1.** No `grpcRunNRMd` analogue of `grpcRunOkMdC_old` is proved, so the ledger's "the new contracts imply the old"
  is mechanized for two of the three contracts. The missing lemma is a verbatim copy of `grpcRunOkMdC_old`'s proof;
  adding it would make the argument in §1 fully mechanical.
- **C2.** `Serve` stays a trusted axiom. The `handlersWG` protocol (`InvGrpcHandlersWG.lean`) is so far a design
  that no proof uses. The later model proof (S2) must also:
  - run the pre-run code of the handler goroutine (`handleStream`, the stats handler's `TagRPC`/`HandleRPC`) at
    `threadTokBelowTop`, which today's specs allow: none of the stats specs takes a level token;
  - give the pending `Add` a level-`T-1` token from the connection-reader goroutine.

  That goroutine is forked by `handleRawConn` and not tracked by `serveWG`, so its top level is free in the design.
  This is about completeness, not soundness.
- **C3.** Build and gate results come from f4i's VM logs (`vm2`, `vm6`), not from my own runs (Lean is forbidden
  on this host).

## Rule slips

None. No repository edit, no push, no Lean, no subagent. The only scratch is under
`/shared/tmp/zeldovich-proving-3/grpc/r24/`: `wgtest/`, plus the Go toolchain and caches under `gopath/` and
`gocache/`, and `mb.txt`, `users.txt`, `ls.txt`, `find.err`.
