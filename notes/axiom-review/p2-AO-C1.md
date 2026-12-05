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
* This write-up is by the draft's author, from the review's findings and its list of attacks as relayed
  to the author. Every file:line was re-checked at the pin (`d60ae05`); where the review's line numbers
  differed (the consistent-index sets, `Authenticate`'s loop), the pin's are given.

## The attacks (the reviewer's nine)

1. **Token sources.**
   * `UpdateAuthToken` is called only in `getToken` (`client/v3/client.go:285-307`), with `resp.Token` or
     `""`.
   * An empty token sends no metadata (`credentials.go`).
   * A preset `cfg.Token` is excluded by `clientCfgOk`.
   * With no password there is no token bundle (`client.go:409-413`).
   * Every refresh is `getToken` with `c.Username`: `refreshToken` (`retry_interceptor.go:173-188`, reached
     on `ErrInvalidAuthToken`, `ErrAuthOldRevision` or `ErrUserEmpty`, `:162-166`) and the per-stream call
     (`:123`).
   * Survives. **Fix 1:** the docstring names every trigger (the draft had missed `ErrUserEmpty`).
2. **Concurrent re-authentication.** A slow `getToken` may overwrite a newer token with an older one.
   Both satisfy `tokLogD`, which says nothing of expiry. Survives.
3. **The token index's off-by-one** (`tokIdxOf`, M1).
   * The index is `ConsistentIndex()`, read before any backend lock (`apply/backend.go:158`).
   * Every normal entry sets the consistent index to its own index through the deferred set
     (`server.go:1984-1992`). A conf change sets it through the hook when valid, and explicitly at
     `:2050-2057` when invalid (`applyConfChange`).
   * Every `LockInsideApply` caller (lease, mvcc, schema) is on the apply goroutine.
   * Nothing locks before the read on `Authenticate`'s path: `authApplierV3.Apply` needs no admin
     permission for it, and the corrupt and capped wrappers do not lock.
   * So the index is the entry's index − 1. Survives, by code and by the Go test below. Snapshot restore and
     v2-only entries remain M1's proof obligations.
4. **Prefix collisions, a token presented to another member, a user deleted and re-added, auth re-enabled.**
   * `tokLogD` is about the log only.
   * The user is the entry's `Name = r.Name` (`v3_server.go:906`).
   * Agreement follows from `idxStrict` and `tokPrefixOk` (a 16-letter prefix, with no digit or `.`).
   * Survives.
5. **`Authenticate`'s retry loop** (`v3_server.go:885-919`, in `Authenticate` at `:869`). Each iteration proposes its own raft entry.
   The response comes from the proposer's own apply, matched by a unique request id. Survives.
6. **JWT versus simple tokens.**
   * Every server configuration under `examples/` sets `AuthToken: "simple"`
     (`examples/lib/etcdstart/common.go:115`, `examples/lib/etcdstart/auth.go:39`,
     `examples/etcd/dist/server/server.go:133`).
   * `etcdAddrAt` and `membersAt` come only from the `Serve` axioms.
   * Survives through that tie, with no premise. **Fix 2:** the docstring states it.
7. **The anonymous client** (`P := False`). With no user or password there is no bundle and no token, so
   `False` holds of every token it sends: there is none. True.
   * (AO2 group 1, 2026-12-05) The no-principal arm of the corrected `userTokAt` (`principalOf cfg = none`:
     an empty user name *or* an empty password) rests on this attack's fact. There is no bundle without both
     a user name and a password (`client/v3/client.go:409-413`), so such a client sends no token
     (`notes/p2-AO-C1.md` §2, "Correction", pending OK 7440309631).
8. **Proving a panicking program safe.**
   * The token never reaches program values.
   * `tokLogD` needs a `monoListLbOwn` of the committed log, which a client cannot forge.
   * `userTokAt` is reached only through `clientAttemptMd`.
   * No exploit.
9. **Is `tokLogD` vacuous or forgeable?** No: it needs a real lower bound of the committed log with an
   entry that decodes to an `Authenticate` of `u`.

**Two more findings,** from fixes 3 and 4:
* **An `Authenticate` at entry index 1 (or 0).** `tokIdxOf` gives `0` there (and would wrap at 0), which is
  `WithRoot`'s index. Index 1 is always a bootstrap conf change, but the draft's `tokLogD` did not exclude
  it. **Fix 3:** `tokLogD` gains `1 ≤ uint.Z (tokIdxOf m)`; the alternative is entry indices `≥ 2` in
  `idxStrict`.
* **A token in the provider's table with no log entry.**
  * `authStore.WithRoot` (`server/auth/store.go:1181-1210`) assigns `<prefix>.0` to `root`, with
    `AuthenticateParamIndex` set to `0`, without proposing anything.
  * It is used for lease revocation (`etcdserver/server.go:886`) and the health checks
    (`etcdhttp/health.go:222`, `:434`).
  * So R1 as stated in `notes/p2-AO.md` was **false at a member**. The token never reaches a client, so
    `New_user_dist`'s post is unaffected.
  * **Fix 4:**
    * R1 restated as `tokIssued (Γ.au mid) t u ∗ ⌜tokIdxPos t⌝ ⊢ tokLogD Γ.kv.rlog t u`;
    * the readers take the premise from the client's own `tokLogD` (`tokIdxPos_of_tokLogD`);
    * M2 must model `WithRoot`'s index-0 tokens as not issued by the log.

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

* **A per-call `grpc.PerRPCCredentials` on a raw stub**: a program that builds its own stub over the
  client's connection and attaches another token per call. Not attacked. It would be a question about
  an existing property of `clientTokAt` (its `attemptTokOk`), not about C1.

## Retirement

* The text enters Lean in C1's commit, with ledger entries first (`notes/p2-AO-C1.md` §5).
* `New_user_dist` stays an interim axiom with the stronger post until R1 (M1 + M2) is proved. Then it
  is proved from the in-process `New.spec` and the Authenticate entry.
* Review again if the text changes from the reviewed draft other than by these fixes.
