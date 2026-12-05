# #84 part 2, group W (`Watch_dist`, `RequestProgress_dist`): stopped before trusted text (2026-12-04)

Branch `p2-grpc-client/2026-12-04`. **Nothing changed but this note.** The two axioms cannot become theorems
with at most `Γ.auth = false` added. Two blockers follow; both need a decision.

## What holds (no blocker)

- **Every request kind has an in-process registration.** The member registers one stream,
  `/etcdserverpb.Watch/Watch`, at `up = v3rpc.watchUp R` and `spec = v3rpc.watchSpec R W tok`, through
  `watchConnFacts`' `isGrpcStreamsMd`.
  - `watchUp` covers create, cancel and progress uniformly: `watchReqOk`, plus for a create
    `authPubLbM R.E.authMode c.bound`.
  - With auth off, the bound is trivial.
- **`grpcStreamSvcAt`'s three conditions** are each met by a member's own entry:
  - `□ ∀ md γ, spec₀ md γ (dn₀ md γ)` is `streamSpecOk_watchSpec`;
  - the `Up` and `Spec` conditions are `isGrpcStreamMd_mono`'s.

## Blocker W1: the statements' `∀ V` (a statement change, beyond `Γ.auth = false`)

`Watch_dist.spec` holds for every `V` that `New` was given (`watchClientAt cl w eps V Γ` ⊇ `isNewClient cl eps V`).
`New`'s spec lets the caller pick any `V`. The watcher's lock is `watcherMu (V.atEps eps) w`. The only proof
route is `watcher.Watch.spec`, and:

- **Its precondition can't be built.** It takes `isClientWatcher V' w ∗ ⌜V'.kst = γ.st⌝`, and for this
  watcher `V'` must be the lock's, `V.atEps eps`. Then:
  - At `V.addrs ≠ eps`, `V'.nm = 0`, so `watchSrvFacts V' ⊢ False`: there is no `isClientWatcher`.
  - At `V.addrs = eps`, `watchSrvFacts V` needs the registration at `V`'s own member values
    (`V.memOf a`, `V.memWOf a`) and `watchMemberFacts (V.atIdx i)`. These are arbitrary, so
    `membersAt eps Γ` cannot give them.
- **Its post is at the wrong names.** It is at `V'.kv`, not `Γ.kv`, and nothing relates the two.

So the posts are underivable for a general `V`, whatever the table holds. `WatchDist.lean`'s header says
this is open ("Whether the statements survive that unchanged is open at `V.addrs = eps`").

## Blocker W2: no member-free view entry that the in-process client proof can use

`v3rpc.watchSpec R W tok` is `Dn ∗-∗ watchDn γs R W tok`, and `watchDn` names the member's run:
- `WRun` with `r.srv = R`, `r.W = W`;
- `R : WSrv` holds the server's heap values (`s`, `wsl`, `lg`), its `AEnv`, `cid`/`mid`;
- `W : SrvW` holds the store handle, `γm`, `histLb`, `crevOk`.

None of these is a function of `(Γ, mid)`. A view entry `spec₀` at `Γ` has two choices, and neither works
with today's client proof:
- **(i) A per-stream existential**, `∃ R W, <member facts at Γ> ∗ watchStreamSpec γs R W tok Dn`. Its `_M`
  is easy. But `watcher.Watch.spec`'s invariants (`respcE V`, `isWGS V G`, `watchMemberFacts (V.atIdx i)`)
  fix the member values in `V` at `New`, not per stream as `NewStream` reveals them.
- **(ii) A heap-free `dn₀` at `Γ`**: the events are `Γ.kv`'s, and the compaction permit is
  `cmpOkOf Γ.kv`. Then the client proof (`run`, `serveSubstream`, the resume queue) must be re-proved over
  it instead of over `watchDn`.

Either way, `InvWatch.lean` (client v3) needs a refactor. That is untrusted but large: in-process
`watcher.Watch` / `RequestProgress` / `Close` and their users.

## Options for the decision

- **(a)** Restate `Watch_dist` / `RequestProgress_dist`, and `watchClientAt` / `isNewClient`'s `V`, so the
  watcher's environment is the view's. That is a `WEnv` that learns member values per stream (option (i)),
  with `kv := Γ.kv`. This changes `New`'s spec's `V` (trusted) and the client v3 watcher proof.
- **(b)** Keep both as axioms until that refactor. Group W then retires nothing in this step. Proceed with
  `Serve_dist`'s split.

## Caveat for whoever adds the `Watch` stream entry

`WatchDist.lean`'s header lists triggers for re-reviewing the encapsulation argument. Trigger (2) is "any law
about `etcdSvc` at the `Watch` name". An entry added to `etcdLeaseSvc`-style tables would fire it, for:
- `Client.Close.wp_proof`;
- any remaining axiom that locks `w.mu`.
