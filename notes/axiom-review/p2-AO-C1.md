# C1 draft: `New_user_dist`'s strengthened post and the auth-on client predicates (#84 part 2)

**Under review:** the draft text of `notes/p2-AO-C1.md` as of `32ea12423b` (not in Lean). It covers:
* `New_user_dist.wp_proof`'s post, which gains `userTokAt cl eps Γ cfg` (`clientTokAt` at
  `tokLogD Γ.kv.rlog · cfg.Username'`: every token the client sends was issued to `cfg`'s user by an
  `Authenticate` entry of the requested log);
* the new vocabulary `tokLogD`, `tokIdxOf`, `authnEntry`, `idxStrict`;
* the client predicates `userClientAt`, `authClientAt`, `leaseUserAt` and the new `watchUserAt`, which
  only weaken the 14 reading axioms (they add a premise);
* the member fact R1 the readers' proofs will use.

**Verdict: SURVIVES, with five fixes, all applied to the draft** (2026-12-05).
* The review was independent and fresh: its author did not write the draft. Coordinator-E commissioned
  it for C1 (#84 7439488860).
* It worked by code reading and a Go test against the pinned fork (`upamanyus/etcd` `d60ae05`, go1.27.3).
* No Lean was run, and no etcd bug was found.
* This write-up is by the draft's author. It is assembled from the review's findings as relayed to
  the author, and every file:line was re-checked at the pin.
* The review reported nine attacks; their full list was not relayed. The attacks below are those its
  findings and fixes cover.

## The attacks

1. **A token not from `getToken`.**
   * `getToken` (`client/v3/client.go:285-307`) authenticates `c.Username`/`c.Password` and installs
     `resp.Token`.
   * A preset `c.Token` is installed as is (`:288-291`). That is excluded: `clientCfgOk` gives
     `cfg.Token = []`.
   * An empty user name or password installs no token (`:293-295`), and `ErrAuthNotEnabled` installs
     `""` (`:299-302`). Neither is an issued token.
   * Survives.
2. **A refresh path that bypasses `getToken`.** The client refreshes in three places:
   * at every stream's start (`retry_interceptor.go:123`);
   * on a unary retry after `ErrInvalidAuthToken` or `ErrAuthOldRevision`;
   * and after `ErrUserEmpty` (`:162-166`, `shouldRefreshToken`; the draft had missed this one).

   Each goes through `getToken` with `c.Username`, and later tokens get the same argument as the first.
   Survives. **Fix 1:** the docstring names all the triggers.
3. **A non-simple provider.** A JWT token is not `<prefix>.<index>`, so `tokShape`/`tokLogD` cannot hold
   of it. But:
   * every server configuration under `examples/` sets `AuthToken: "simple"`
     (`examples/lib/etcdstart/common.go:115`, `examples/lib/etcdstart/auth.go:39`,
     `examples/etcd/dist/server/server.go:133`);
   * the view's addresses (`etcdAddrAt`, `membersAt`) come only from the `Serve` axioms, whose members
     are those servers.

   No program can make a view member serve JWTs, so no premise is needed. Survives. **Fix 2:** the tie is
   stated in the docstring.
4. **The token index is not the entry's index minus one** (`tokIdxOf`, M1).
   * The consistent index `Authenticate` reads is the previous entry's: `applyEntryNormal`'s deferred
     `SetConsistentIndex` (`server.go:1975-1983`), the hook at `:2483-2489`, and
     `apply/backend.go:158`.
   * Measured: index = applied index − 1, after plain entries, after a conf change
     (`MemberAddAsLearner`), and after `AuthDisable`/`AuthEnable`. Go test below.
   * Survives. Snapshot restore and v2-only entries remain M1's proof obligations.
5. **An `Authenticate` at entry index 1, or 0.** `tokIdxOf m = W64 (index − 1)` is `0` at index 1 (and
   would wrap at 0), which is `WithRoot`'s index. Index 1 is always a bootstrap conf change, so etcd never
   reaches it. But the draft's `tokLogD` did not exclude it. **Fix 3:** `tokLogD` gains
   `1 ≤ uint.Z (tokIdxOf m)`; the alternative is entry indices `≥ 2` in `idxStrict`.
6. **A token in the provider's table with no log entry.**
   * `authStore.WithRoot` (`server/auth/store.go:1181-1210`) assigns `<prefix>.0` to `root`, with the
     context's `AuthenticateParamIndex` set to `0`, without proposing anything.
   * It is used for lease revocation (`etcdserver/server.go:886`) and the health checks
     (`etcdhttp/health.go:222`, `:434`).
   * So R1 as stated in `notes/p2-AO.md` (`tokIssued (Γ.au mid) t u ⊢ tokLogD Γ.kv.rlog t u`) is
     **false at a member**.
   * The token never reaches a client (it lives only in the server's own contexts), so
     `New_user_dist`'s post is unaffected.
   * **Fix 4:**
     * R1 restated as `tokIssued (Γ.au mid) t u ∗ ⌜tokIdxPos t⌝ ⊢ tokLogD Γ.kv.rlog t u` (`tokIdxPos`:
       the simple shape at index `≥ 1`);
     * the readers take the premise from the client's own `tokLogD` (fix 3, `tokIdxPos_of_tokLogD`);
     * M2 must model `WithRoot`'s index-0 tokens as not issued by the log.
7. **A failed `Authenticate`** (a duplicate prefix, a proposal timeout, a wrong password): no token is
   returned, so there is nothing to bind. Survives.

## The Go test

`examples/axiomcx/tokidx/tokidx_test.go`, built with the examples module (`examples/go.mod`, the pinned
fork).
* It starts one embedded member with simple tokens and enables auth.
* After each step it compares the token `Authenticate` returns with `AppliedIndex()`.
* Run 2026-12-05 (`go test -count=1 -v ./axiomcx/tokidx`, from `examples/`): PASS, every token index
  equal to the applied index − 1:

```
plain: token fIDGXKMUnltcVYIt.8 idx 8 applied 9 ci 9
plain2: token BurGLpvLtqJGByXk.9 idx 9 applied 10 ci 10
after-confchange: token hHDEUGxCWqTtWbWw.12 idx 12 applied 13 ci 13
after-reenable: token OQQvRrYqBZCGCQhd.15 idx 15 applied 16 ci 16
```

## The fixes (applied to `notes/p2-AO-C1.md` and `notes/p2-AO.md`, 2026-12-05)

1. The docstring names every refresh trigger (`ErrInvalidAuthToken`, `ErrAuthOldRevision`,
   `ErrUserEmpty`, the per-stream `getToken`), all through `getToken` with `c.Username`.
2. The docstring states the simple-token tie (the three configurations, and the `Serve` axioms as the
   only source of view addresses). No premise.
3. `tokLogD` requires `1 ≤ uint.Z (tokIdxOf m)`.
4. R1 is restated with `⌜tokIdxPos t⌝`, and M2's note records `WithRoot`'s index-0 tokens
   (`notes/p2-AO.md`, "R1 restated").
5. This write-up, its index entry, and the test in the repository.

## Not tried

* **A per-call `PerRPCCredentials` on a raw stub**: a program that builds its own stub over the
  client's connection and attaches another token per call. Not attacked. The contracts take the
  client's stubs (`↦□` fields that `clientTokAt` names), and `outTokOk` covers the context's metadata,
  but call options were not examined.
* **Whether an existing property of `clientTokAt`** (its `attemptTokOk` after the #81 group D change,
  decision (A+)) already gives or contradicts the binding. Not examined.

## Retirement

* The text enters Lean in C1's commit, with ledger entries first (`notes/p2-AO-C1.md` §5).
* `New_user_dist` stays an interim axiom with the stronger post until R1 (M1 + M2) is proved. Then it
  is proved from the in-process `New.spec` and the Authenticate entry.
* Review again if the text changes from the reviewed draft other than by these fixes.
