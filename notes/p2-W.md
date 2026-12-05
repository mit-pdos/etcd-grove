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

## Decision and outcome (2026-12-04 / 2026-12-05)

Upamanyu chose (c), via coordinator-E: define the entry per stream, keep both axioms, review. It went in two
steps on `p2-serve/2026-12-04`.

**Step A** (`4e349a0809`): the watch vocabulary over `[Gg : GooseGlobalGS]` (option (i) of the heap-free
gate, approved 7401372240):
- 18 definitions re-declared in v3rpc `InvWatch`, `InvWatchStream`, `WatchApi`; apply `AuthClass`; grpc
  `InvGrpcStream`; and `Spec/.../storage/mvcc/Api.lean`'s `wsSentLb`;
- `ctrlWatcherT`, `ctrlOkT`, `watchDnT`, `watchStreamSpecT`, `watchAuthedT` take the TLS fact as a parameter;
  the old names are them at `srvTLSId`, by `rfl`;
- the bodies are identical (`notes/p2-W-bodycheck/`: `bodycheck.py`, `output.txt`).

**Step B** (this commit): the entry, and `etcdSvc`'s auth-off arm.

Trusted before/after of `etcdSvc`'s auth-off arm:
- before: `etcdKvSvc Γ.kv <|> etcdLeaseSvc (Γ.ls mid) Γ.kv.lm <|> etcdSvcRest Γ mid`;
- after: `etcdKvSvc Γ.kv <|> etcdLeaseSvc (Γ.ls mid) Γ.kv.lm <|> etcdWatchSvc Γ.kv mid`;
- every other method has no entry (`none`); the auth-on arm is unchanged.

The definitions (`S2Interim.lean`, section `watchsvc`):
- **`etcdWatchSvc γk mid`:** one stream entry, `/etcdserverpb.Watch/Watch`, at `watchReqWire`/`watchRespWire`,
  with `watchUpV` (`⌜watchReqOk m⌝`), `etcdWatchDnV γk mid` and `etcdWatchSpecV γk mid`.
- **`etcdWatchDnV γk mid md γs j m`:** `∃ R W, watchSrvAtV γk mid R W ∗ watchDnT (fun _ => True) γs R W (mdTokenOf md) j m`.
- **`etcdWatchSpecV`:** `□ ∀ j m, Dn j m -∗ etcdWatchDnV …`, the one-way form. `etcdWatchSpecV_own` proves
  `grpcStreamSvcAt`'s first condition.
- **`watchSrvAtV γk mid R W`:** `R.mid = mid`, `R.E.authMode = .off`, `modeTag R.tag .off`, and two laws:
  - `srvKVFacts_fire`'s statement at `γk`: a certified log is a prefix of a state any read update at `γk` fires at;
  - `srvKVFacts_cmp`'s: a permitted compaction revision is `-1` or `γk`'s permit.

  These two laws are what binds the handler to `Γ` (`WatchDist.lean`'s trigger (2)). No raft or member ghost
  state is named.

**Trusted text the entry newly reaches from `etcdSvc`:** step A's re-declared vocabulary, mvcc's
`wsSentLb` among it (heap-free, meaning unchanged); `watchAuthedT`'s new signature (TLS fact `T : IProp GF`
for the old `s : Loc`, and `watchAuthed tag s = watchAuthedT tag (srvTLSId s)`).

**Review:** the self-review `notes/axiom-review/p2-watch-c.md` first found that `Watch_dist`,
`RequestProgress_dist` and `Serve_dist` survive. That was wrong: an independent review refuted trigger (2) at
`c600619af9` (on paper, its §2a). The fire law takes `□ W.histLb L`, and nothing made `W.histLb` persistent, so a
fake server with an exclusive `histLb` met it vacuously. Fixed in `933117b195`: `watchSrvAtV` now asks for
`srvWOk`'s persistence law. After the fix, the review found no further attack: the three survive. Trigger (2) fired;
the argument now rests on truth, not on encapsulation, at auth-off views.

**What is left:**
- `Watch_dist`/`RequestProgress_dist` stay axioms until route (a), the client proof over the entry.
- `Serve_dist.specOff`, step C, discharges the entry from the member's `srvKVFacts`.
