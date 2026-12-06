# B3: `kvBk` at half the share plus a lend token: fresh review (2026-12-06)

This is a non-author soundness review, using the `axiom` skill's method. The reviewer did not read
`notes/axiom-review/b1-b-server.md` before forming the view below, and checked it only afterwards.

- **Change under review:** branch `imgrow7/2026-12-06` at `6c60f09e7e`, diffed against `origin/lean`.
- **The change** (`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`):
  - `kvBk` (`:1003-1004`) goes from `∃ B, mvccBackend E.γ 1 B (E.Pk B) ∗ hookIs B E.f ∗ E.BkTie B` to
    `∃ B, mvccBackend E.γ ½ B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B`;
  - the new field `AEnv.γl : GName := 0` (`:777`);
  - the same rewrite inline in `mPre`/`mPreAt`/`mPreW`/`mPreV`/`kvOwnPre` (`:1863`, `:1872`, `:1912`, `:1927`, `:1942`).
- **The ledger's entry:** "2026-12-06 — B3" in `notes/specs-only/ledger.md`.
- **Builds:** the scratch collection and the scripts were run on the build VM (`vmlake`), at this SHA, after a full
  `lake build` there ("Build completed successfully (74073 jobs)"). Nothing in them is committed.
- **Go:** etcd's server as in `.lake/go-src/etcd` of the main checkout. Line numbers are approximate, to ±1 against
  the pin.

## Verdict

| condition | verdict |
|---|---|
| 1. Every reaching axiom, with its polarity | **Sound.** The four axioms that reach `kvBk` reach it at one place only: inside a triple that sits in a persistent hypothesis of their preconditions, and their Go never runs that triple. The twenty others name only the type. No axiom hands out `kvBk`, an `AEnv`-indexed share, `srvShare` or `srvBeOwn`. |
| 2. `token E.γl` is exclusive | **Holds.** It is allocated fresh at each of the three places a `kvBk` is built. No axiom mentions `srvShare`, `srvBeOwn`, `AEnv.γl` (except through `kvBk`, as in 1), or `token 0`. The two new laws are proved, and depend only on Lean's three axioms. |
| 3. No top-level text changes | **Holds.** No `TopLevelRobustness`/`TopLevelDefs` file names `AEnv`. No `Spec/` file builds an `AEnv` by a literal. The only `Spec/` change is two new law statements, which are proved. |

## 1. Reach, verified

I wrote a scratch collection (`roots .`, `axioms ^$`, `nomention` of `apply.kvBk`, `apply.AEnv.γl`, `apply.AEnv`,
`apply.mPre`/`mPreW`/`mPreV`/`mPreAt`, `apply.kvOwnPre`, `apply.kvOwn`, `srvShare`, `srvBeOwn`, `mvccBackend`) and ran
`etc/tcb-report.py` on it. It reports 60 mentions:

- **The four:** `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`,
  `etcd_dist.NewPeerHandler_dist.wp_proof` and `etcd_dist.Serve_dist.wp_proof`. Each mentions `kvBk`, `AEnv.γl`,
  `AEnv`, the five `mPre*`/`kvOwnPre`, `kvOwn` and `mvccBackend`.
- **The twenty:** these mention `AEnv` only.
  - `EtcdServer.monitorClusterVersions.wp_proof` and `EtcdServer.monitorStorageVersion.wp_proof`;
  - `etcd_dist.RequestProgress_dist.wp_proof` and `etcd_dist.Watch_dist.wp_proof`;
  - the 15 `etcd_dist.authd.*_dist.wp_proof`;
  - `etcd_noRefusal`.
- **No axiom mentions `srvShare` or `srvBeOwn`.** No axiom mentions `mvccBackend` other than these four.

The list matches the brief exactly.

## 2. Where `kvBk` sits in the four, and on which side

I ran a breadth-first search over constant bodies (a scratch Lean script under `vmlake env lean`, not committed). It
gives the path from each axiom to `kvBk`; `@[no_expose]` bodies are visible to it, since it found a path through
`srvPeerServeOk`. The paths:

- `leaseTimeToLive`, `rangeStream`: `spec → isServerReadM → srvReadFieldsAtM → srvKVInvsM → srvUberOn →
  apply.uberKVC → apply.kvOwn → apply.kvBk`.
- `NewPeerHandler_dist`: `spec → srvPeerServeOk → (∃ on, isServerReadM on …) → …` (the same path from there).
  `srvPeerServeOk` is at `PeerServeOk.lean:50-55`.
- `Serve_dist`: `spec → etcdstart.memberUpOnL → isServerReadM → …` (the same).

**It is the only path.** I reran the search with `srvUberOn` and `apply.revokeClause` cut out of the graph, and from
two more roots: `etcdstart.memberUpL` and `Serve_dist.specOff`. No root then reached any of these:

- `kvBk`, `AEnv.γl`, the `mPre*`, `kvOwnPre` or `kvOwn`;
- `applierTriples`, `applierFor` or `applierSpecW`;
- `srvShare`, `srvApplyKV`, `srvBeOwn` or `mvccBackend`.

So `kvBk` enters these four only through `srvUberOn`. `srvUberOn` sits only in the auth-on arm of `srvKVInvsM`
(`ServerOnDefs.lean:275-278`, `| true => srvKVInvsOn E γr ∗ srvUberOn s`), and is reached through `srvReadFieldsAtM`
(`ReadOn.lean:81`). The `mvccBackend` mention through `revokeClause` (`apply/Contracts.lean:381`) is separate. It
quantifies over every share `q`, and B3 does not touch it.

**The shape** (`ServerOnDefs.lean:254-266`, `apply/ApplyFnKVL.lean:69-90`):

```
axiom pre ∋ srvUberOn s = □ ∀ E' γa ua, ⌜E'.authMode = .on γa⌝ → srvUberBase s ua E' -∗
              (∀ γc, ∃ stl, … ∗ apply.uberKVC ua E' (.quota .backend) …) ∗ …
apply.uberKVC ua E' … = ∃ p, ⌜ua = p⌝ ∗ □ ∀ x …,
   {{ … ∗ apply.kvOwnPre v3 E' x.log Pre Q Post ∗ … }}  uberApplier.Apply r v3
   {{ … ∗ apply.kvOwn E' x'.log ∗ … }}
```

`E'` is bound by `srvUberOn`'s own `∀`, not by the axiom's `E`.

**Polarity.**

- `kvBk` is in the precondition of a triple that is a hypothesis of the axiom. Halving it there makes the triple
  demand less, so the triple is stronger, the axiom's precondition is stronger, and the axiom **claims less**.
- `kvBk` (through `kvOwn E' x'.log`) is also in the postcondition of the same triple. Halving it there makes the
  triple weaker, so the axiom **claims more**.
- So the change is non-monotone, as was the old text.

**Why it is still true of the Go.**

- The hypothesis describes one method, `uberApplier.Apply`. In Go only the apply thread calls it:
  `applyEntryNormal` → `apply.Apply(s.lg, e, s.uberApply, …)` (`server.go:1981`, `:2006`).
- None of the four functions calls it:
  - `leaseTimeToLive` (`v3_server.go:636-`) does lessor lookups or forwards to the leader;
  - `rangeStream` (`v3_server.go:197-`) reads through `txn.Range(… s.KV() …)`, under the reader token
    `mvccReaders E.γ 1`, which the spec takes and returns;
  - `NewPeerHandler` builds a mux;
  - `Serve` starts the gRPC and HTTP servers, whose handlers propose through raft and wait. The apply loop was
    started by `Start`, before `Serve`.
- So the axioms' Go never instantiates `srvUberOn`. No choice of its content can let a caller meet the precondition
  in a state where one of these four panics. The conjuncts that exclude their panics (the field points-tos,
  `isApplyLessor`, `isMvcc`, `rangeSendOk`, …) keep their texts.
- **Is `kvBk` in a postcondition?** None of the four has `kvBk` in its post:
  - `leaseTimeToLive`'s post holds the response's points-tos and the lease facts;
  - `rangeStream`'s holds the readers, the trace and the request;
  - `NewPeerHandler_dist`'s holds `http.handlerOk … ∗ srvLgReader s`;
  - `Serve_dist`'s is `True`.
- **The brief's question: can a caller run the function while someone else holds the other ½ and writes
  concurrently?** It does not arise. No axiom takes `kvBk` as a resource: it appears only inside the applier's
  triple, as above. What it would mean for the apply thread is in §3.

**The twenty that name only `AEnv`.**

- They mention neither `γl` nor `kvBk`. Adding a field that their statements never read leaves them meaning what
  they meant, whether `E` is universally or existentially bound.
- They cannot hand out a `token` at an `E.γl`: they never name `E.γl`.
- No `Spec/` file builds an `AEnv` with a record literal or a `{ E with … }` update. A grep for `{ E with`,
  `{ kv :=` and `γl :=` in the `Spec/` files that name `apply.AEnv` finds none. The `γl :=` hits elsewhere in
  `Spec/` are lessor names.

**Does `bootstrap` hand out `kvBk`?** No.

- No `Spec/go_etcd_io/etcd/server/v3/etcdserver/boot*.lean` mentions `AEnv`, `kvBk` or `mvccBackend` (grep).
- No `bootstrap.wp_proof*` axiom is among the 60 mentions.
- `bootstrap` returns the bbolt backend. The mvcc store, and with it `mvccBackend`'s whole share, comes from the
  proved `mvcc.New` inside the proved `NewServer`/`NewServerR`.

| axiom | where `kvBk`/`AEnv` occurs | polarity | effect of B3 | verdict |
|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | pre → `isServerReadM E.authOn` → (auth on) `srvUberOn` → `□∀E'` → `uberKVC` triple: pre (`kvOwnPre`) and post (`kvOwn`) | triple in a hypothesis: positive at the triple's pre, negative at its post | non-monotone; the triple is never run by the Go | **sound** |
| `EtcdServer.rangeStream.wp_proof` | same | same | same | **sound** |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | pre → `srvPeerServeOk` → `∃ on, isServerReadM on` → (on) same | same | same | **sound** |
| `etcd_dist.Serve_dist.wp_proof` | pre → (auth on) `memberUpOnL` → `isServerReadM` → same; the auth-off arm (`memberUpL`) does not reach it | same | same | **sound** |
| `EtcdServer.monitorClusterVersions.wp_proof`, `EtcdServer.monitorStorageVersion.wp_proof`, `etcd_dist.RequestProgress_dist.wp_proof`, `etcd_dist.Watch_dist.wp_proof`, 15 × `etcd_dist.authd.*_dist.wp_proof`, `etcd_noRefusal` | the type `apply.AEnv` only (a binder) | n/a | none: the new field is never read | **sound** |

## 3. `token E.γl`: exclusive, and no second half

**Where it is allocated.** A fresh `token_alloc` name, then `srvShare_alloc`, at each of the three places a `kvBk` is
built:

- `NewServer.lean:1061-1062`, after `mvcc.New` (the environment's `γl := γlk`);
- `NewServerR.lean:1172-1173`;
- `SnapApplyPost.lean:192-193`, after `Restore`. The new environment is `snapE … γL`, that is `AEnv.onBe … γl`
  (`SnapApplyNames.lean:71-75`, `InvApplyAll.lean:289-292`).

**Where the other half is.**

- The other ½ is in `inv shareN (srvShare E.γ d E.γl)` (`InvApplier.lean:931-932`), which is the arm
  `(∃ Pk', mvccBackend ½) ∨ token γl`.
- That invariant is part of `srvBeOwn` (`:953-958`), which is in the apply thread's `srvApplyKV` (`:978-983`).
- The halves are used at these points:
  - lent with `srvShare_lend` at `Restore` (`SnapApplyWalk.lean:524`), at the stop (`StopShutdown.lean:537`) and at
    the merged snapshot's freeze (`SnapSendBranch.lean:681`);
  - returned at the freeze only (`:820`, `srvShare_return`).
- After `Restore`, the old backend's invariant keeps the old token for good. The new backend gets a new name.
- The design notes call these G1 and G2. These are proofs, so Lean checked them; the only question for soundness is
  whether an axiom could forge either resource. Condition 2 says none can.

**Attacks.**

- **Forge `token E.γl` or a second `mvccBackend` share from an axiom.**
  - No axiom mentions `srvShare`, `srvBeOwn` or `mvccBackend`, apart from the four.
  - In the four, `mvccBackend` occurs only in `revokeClause`'s triple and in `uberKVC`'s triple, both in
    preconditions as hypotheses. A caller supplies those, so they hand out nothing.
  - No axiom's post contains an `inv`, a `□` or a persistent predicate that could open to a `token` at an
    `E.γl`.
  - Fails.
- **Two `kvBk`s at one `E`.** They need `token E.γl ∗ token E.γl`, which `token_exclusive` refutes (used at
  `InvApplier.lean:1658`). Fails.
- **The default `γl = 0` against a `token 0` elsewhere.**
  - Nothing in `Spec/` or `Proof/` writes `token 0`, `token (0` or `γl := 0` (grep).
  - `token_alloc` returns an existentially chosen name, so no proof can aim at name 0.
  - The default reaches only environments built without `kvBk` (the stand-in `E₀`s), whose `kvBk` would then be
    unprovable. That is a completeness matter, not soundness, and no axiom constructs one.
  - Fails.
- **A stale `AEnv` after `onBe`.**
  - The old `E` keeps the old `γl`, whose token sits in the old backend's invariant.
  - Getting it back takes `srvShare_return`, which needs `mvccBackend γ 1 (etcdStorage d_old)`.
  - After `Restore` the only whole share is at the new backend. `mvccBackend_agree.law` makes every share at `γ`
    agree on one `B`.
  - No axiom is involved in any case.
  - Fails.

**The laws.**

- `mvccBackend_join.law` and `mvccBackend_excl.law` are stated at `Spec/…/mvcc/Api.lean:1178`, `:1184`, over the
  sealed `mvccBackend` (`:397-405`).
- They are proved at `Proof/…/mvcc/Api/SnapLaws.lean:135`, `:173` and restated at `ApiResults.lean:187`, `:190`.
- `Link.lean` passes those theorems to `applySnapshot`, `applyAll` and `run`, from `etc/link-lean-first-server.txt`'s
  `=` callees.
- `#print axioms` of both: `[propext, Classical.choice, Quot.sound]`.
- They are true by their proofs. In short: `shareTok` is a `dghostVar` fraction at `γ.api.tok`, so `1 + q` is
  invalid, which gives `excl`. The join adds the fractions and agrees the physical names by `curAt_agree`.
- No axiom takes either law as a hypothesis.

## 4. Top-level text

- No file named `TopLevel*.lean`, in any part, mentions `AEnv` or `kvBk`. The one hit for `γl` is in
  `Proof/…/dist/putget/TopLevelRobustness.lean`, a proof file, where it is a lessor name.
- The diff touches no statement file. Its only `Spec/` change is the two laws above (`Spec/…/mvcc/Api.lean`, +15
  lines).

## Undecided

Nothing.

- An observation, not a soundness issue: whether `srvUberOn` is satisfiable with the new `uberKVC` is the proofs'
  business (`NewServer`, `applySnapshot`). Lean checked those proofs.
- A request for the record: the four axioms carry `srvUberOn`, a hypothesis their Go never uses. A later cleanup
  could narrow their preconditions so that a change to the applier's contract no longer reaches them.
