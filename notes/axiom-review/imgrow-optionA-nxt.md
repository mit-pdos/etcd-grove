# d6 §13.12.5 option (A): `AEnv.NxT`, `envAus`'s end builder, `certPre*`: fresh review (2026-12-06)

This is a non-author soundness review, using the `axiom` skill's method and B3's review
(`notes/axiom-review/b3-kvbk-half.md`) as the precedent. The reviewer formed the view below from the diff, the
definitions and the scans. The author's reach summary in the ledger entry was checked against them afterwards.

- **Change under review:** branch `imgrow12/2026-12-06` at `9151013368` (it contains `imgrow11`'s `cd05f5a4f3`),
  diffed against `origin/lean`. Paths are under `Proof/go_etcd_io/etcd/server/v3/etcdserver/`.
  - `apply/Chain.lean`: `AEnv` gets the new field `NxT : mvcc.Log → IProp GF := Nx`.
  - `envAus`'s end builder gets one more premise after `E.Nx (commitLog log pend)`, namely
    `(⌜pend ≠ []⌝ -∗ E.NxT (commitLog log pend))`.
  - `certPre`, `certPreT` (`apply/Chain.lean`) and `certPreW` (`apply/AuthApplyLatest.lean`) used to give
    `E.Nx (oc.logAfter log)`. They now give `E.Nx (oc.logAfter log) ∗ E.NxT (oc.logAfter log)`.
  - `Results.lean`: `apply_kv_entry_pre_on` takes `hNxT : E.NxT = E.Nx`.
- **The ledger's entry:** "2026-12-06 — d6 §13.12.5 option (A)" in `notes/specs-only/ledger.md`. The design is in
  `notes/etcd-dist-d6.md` §13.12.5.
- **The conditions checked:** those of coordinator-E (#50 7455811135), numbered 1-4 below.
- **Builds:** everything ran on the build VM (`vmlake -j 40`), at this SHA, after a `lake build` there ("Build
  completed successfully (74287 jobs)"). The scratch collection and the scratch Lean script are not committed.
- **Go:** etcd's server as in `.lake/go-src/etcd` of the main checkout, and its Goose translation in `Code/`.

## Verdict

**Sound.** The four axioms that reach the changed text are logical consequences of their texts on `lean`, which
B3 and earlier reviews found sound. Their Go never runs the triple that holds the changed text. The twenty others
name only the type.

| condition | verdict |
|---|---|
| 1. The `envAus`/`certPre*` paths, re-run | **Holds.** The fresh scan agrees with the author: the four §13.7 axioms mention all eleven names, the twenty others mention `apply.AEnv` only, and none mentions `apply_kv_entry_pre_on`. Every path goes through `srvUberOn s`, in each axiom's precondition. With `srvUberOn` cut, no target is reachable, `AEnv.NxT` included. |
| 2. No post of the four hands out a fresh `srvUberOn` or `NxT` contract | **Holds.** A BFS from the constants of each post reaches none of the targets. `Serve_dist`'s post is `True`. |
| 3. The four functions never run the uber-applier's `Apply` | **Holds.** In Go and in the translation, only `applyEntryNormal` loads `s.uberApply` to call `apply.Apply`. That runs on the apply loop, which `Start` launches and none of the four calls. |
| 4. The other twenty only re-index `AEnv` | **Holds.** None mentions `AEnv.NxT`, so each statement means for every `E` what it meant before. |

## 1. Reach, re-run

**The scan.** I wrote a scratch collection with `roots .`, `axioms ^$`, and one `nomention` line for each of
`apply.AEnv`, `apply.AEnv.NxT`, `apply.envAus`, `apply.certPre`, `apply.certPreT`, `certPreW`, `srvKVInvsM`,
`srvUberOn`, `uberIs`, `backendOptsOk`, `applierTriples` and `apply_kv_entry_pre_on`. I ran
`etc/tcb-report.py --collection` on it on the VM, without `--reuse` (245 s). It reports 64 mentions, 4 × 11 + 20:

- **The four:** `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`,
  `etcd_dist.NewPeerHandler_dist.wp_proof` and `etcd_dist.Serve_dist.wp_proof`. Each mentions all the names except
  `apply_kv_entry_pre_on`.
- **The twenty, which mention `apply.AEnv` only:**
  - `EtcdServer.monitorClusterVersions` and `EtcdServer.monitorStorageVersion`;
  - `etcd_dist.RequestProgress_dist` and `etcd_dist.Watch_dist`;
  - the 15 `etcd_dist.authd.*_dist`;
  - `etcd_noRefusal`.
- **No axiom mentions `apply_kv_entry_pre_on`.** It is a theorem, proved, and used by no proof: `grep` finds only
  its declaration and its `#print axioms`. No `TopLevel*.lean` file mentions `AEnv`, `NxT`, `envAus` or `certPre`,
  and the diff touches no `Spec/` file.

**The paths.** I ran a breadth-first search over constants (types, definition bodies, constructors) of the `Spec`
and `Proof` modules. It started from the four axioms, and gives the shortest path to each target:

- **The prefix to `srvKVInvsM`:**
  - `leaseTimeToLive` and `rangeStream`: `spec → isServerReadM → srvReadFieldsAtM → srvKVInvsM`.
  - `NewPeerHandler_dist`: `spec → srvPeerServeOk → isServerReadM → …`.
  - `Serve_dist`: `spec → etcdstart.memberUpOnL → isServerReadM → …`.
- **From `srvKVInvsM`:**
  - `srvKVInvsM → srvUberOn → srvUberBase → apply.uberBaseAuth → apply.uberIs → apply.backendOptsOk →
    apply.envAus`.
  - `srvUberOn → apply.uberKVC → apply.certPreVW → apply.certPreW`.
  - `srvUberOn → apply.uberKVC → apply.uberOwn → apply.applierSpecW → apply.applierSpec → apply.applierTriples →
    {putPre, txnPre, deletePre} → {certPreT, certPre}`.
  - `apply.AEnv.NxT`: through `applierSpecW`'s record update `{ E with win := w }`, which copies the field, and
    through `envAus` and the certificates.
- **Cut at `srvUberOn`:** rerun with `srvUberOn` not expanded, none of the four reaches any of these:
  - `envAus`, `certPre`, `certPreT`, `certPreW` or `certPreVW`;
  - `AEnv.NxT`;
  - `uberIs`, `backendOptsOk` or `applierTriples`;
  - `uberKVC`, `uberOwn`, `applierSpecW`, `putPre`, `txnPre` or `deletePre`.

  So the changed text enters these axioms only through `srvUberOn s`.

**Every step from the axiom to `srvUberOn` is positive in the precondition.**

- `isServerReadM` is `∃ v, srvReadFieldsAtM …` (`ReadOn.lean:97`).
- `srvReadFieldsAtM` has `srvKVInvsM on s E γr` as a `∗`-conjunct (`ReadOn.lean:81`).
- `srvKVInvsM true` is `srvKVInvsOn E γr ∗ srvUberOn s` (`ServerOnDefs.lean:275-278`).
- `srvPeerServeOk` has `∃ on, isServerReadM on s E ρ.rd` as a conjunct (`PeerServeOk.lean:50-55`).
- `memberUpOnL` has `∃ E, … ∗ isServerReadM … s E ρ.rd ∗ …` (`MemberLessor.lean:250-`).

**Polarity inside `srvUberOn`.** Here "+" means that strengthening the subterm strengthens the axiom, that is,
the axiom claims more. `srvUberOn` itself is in the precondition, so it is −.

| occurrence (inside `srvUberOn s = □ ∀ E' γa ua, … srvUberBase s ua E' -∗ (∀ γc, … uberKVC ua E' …) ∗ (… uberAdmC …)`) | sign | the change | effect on the axiom alone |
|---|---|---|---|
| `envAus E'`, through the premise `srvUberBase → uberBaseAuth → uberIs → backendOptsOk` | + | weaker (one more wand premise) | claims less |
| `certPre`/`certPreT`, through `uberIs → applierSpecW → applierTriples → *Pre`, in the pre of a method triple | − | stronger | claims less |
| `certPreW`, through `uberKVC`'s `Apply` triple and `certPreVW`, in its pre | + | stronger | claims more |
| `certPre`/`certPreT`, through `uberKVC`'s triple, `uberOwn` in its pre, `applierTriples` and `*Pre` | − | stronger | claims less |
| `certPre`/`certPreT`, through `uberKVC`'s triple, `uberOwn` in its post, `applierTriples` and `*Pre` | + | stronger | claims more |
| the same through `uberAdmC`'s triple (`uberOwn` in its pre and post) | ∓ | stronger | mixed |

The change is non-monotone, as B3's was. That alone settles nothing, so the next argument does not rely on
polarity.

**The new axiom follows from the old one.** `srvUberOn s` takes no `AEnv`: its environment `E'` is bound by its
own `∀`. Everything else in the four preconditions reads `E` only through fields other than `NxT`, as the cut
search shows. Instantiate the new `srvUberOn`'s `∀ E'` at `E'' := { E' with NxT := fun _ => True }`. There:

- `envAus E''`'s end builder has the extra premise `⌜pend ≠ []⌝ -∗ True`, which is trivially provable. So it is
  equivalent to the old end builder in both directions.
- `certPre`, `certPreT` and `certPreW` at `E''` give `E.Nx … ∗ True`, which is equivalent to the old `E.Nx …`.
- `applierSpecW`'s `{ E'' with win := w }` keeps `NxT = fun _ => True`. So the nested `applierTriples`
  certificates are the old ones too.
- No other part of `srvUberOn`'s body reads `NxT`.

So the new body at `E''` is equivalent to the old body at `E'`, whatever the polarity, and the new `srvUberOn s`
entails the old `srvUberOn s`. Hence each of the four new preconditions entails the old one at the same `E` (its
`NxT` forgotten), and the posts are unchanged. **Each new axiom is a consequence of the old axiom on `lean`:**
option (A) can only make the four claim less, never more. Note that `NxT := Nx` would not do for this instance:
`Nx ∗ Nx` is not `Nx` unless `Nx` is persistent. `True` is the right instance.

## 2. The posts

A BFS from the constants of each post reaches none of the targets, nor `srvKVInvsM` or `srvUberOn`.

- **`leaseTimeToLive`:** `levelTok`, `ufWire`, `leaseTTLRow`, `lease.leaseTTLAt`, `lease.leaseAbsentFrom`,
  `applyErrIs`, `errIsTrue`.
- **`rangeStream`:** `mvcc.api.mvccReaders`, `srvLgReader`, `traceutil.ownTrace`, `rangeRequestBack`, `applyErrIs`,
  `rangeReadErr`. `Ξ` is the caller's.
- **`NewPeerHandler_dist`:** `http.handlerOk`, `raftHttpNet`, `netRh`, `peerReqRes`, `threadTok`, `srvLgReader`.
- **`Serve_dist`:** `True`.

So the changed text occurs only in what the axioms assume. None of them builds an `srvUberOn`, an `envAus`, a
certificate or anything carrying `NxT` in what it promises.

## 3. The Go: the held contract is never run

- **The one call.** `s.uberApply` is read in three places, in Go (`server/etcdserver/server.go`) and in the
  translation (`Code/go_etcd_io/etcd/server/v3/etcdserver/chunk0.lean`):
  - `NewServer` writes it (`:391`);
  - `applySnapshot` writes it (`:1189`);
  - `applyEntryNormal` loads it and calls `apply.Apply(s.lg, e, s.uberApply, …)` (`:2006`). This is the only
    `FuncResolve … apply.Apply` in the translation (`chunk0.lean:9244`, in `EtcdServer.applyEntryNormal.impl`).
- **How it is reached.** `applyEntryNormal` is called only from `apply` (`:1954`). `apply` is called only from
  `applyEntries` (`:1242`), which is called from `applyAll` (`:981`), which is scheduled by `run` (`:841`).
  `run` starts as a goroutine of `start` (`:600`), which `Start` calls.
- **The four:**
  - `leaseTimeToLive` does a lessor lookup, or forwards the request to the leader.
  - `rangeStream` reads through `txn.Range` under the reader token.
  - `NewPeerHandler` builds the mux (`etcdhttp/peer.go:44-`).
  - `etcdstart.Serve` (`examples/lib/etcdstart/common.go:217-`) builds `v3rpc.Server`, listens, and runs
    `gs.Serve` on a goroutine. Its handlers propose through raft and wait.

  None of them calls `Start` or `applyEntryNormal`.

So no execution of the four instantiates `srvUberOn`'s triples. The assumed contract plays no part in their runs.
The conjuncts that exclude their panics (the field points-tos, `isApplyLessor`, `isMvcc`, `rangeSendOk`, …) keep
their texts.

## 4. The twenty that name only `AEnv`

- None of them mentions `AEnv.NxT` (scan), `envAus` or a certificate.
- Their statements read only other fields of `E`. For each `E` they say what they said before, whether `E` is
  bound by `∀` (the caller's choice) or by `∃` (the axiom's).
- If `E` is existential, the caller learns nothing about `E.NxT`, and nothing they state uses it.
- The default `NxT := Nx` matters only to a record literal. No literal in their texts reads `NxT`, so they are
  unchanged at the default.
- This is B3's `γl` argument, unchanged.

## Attacks tried (the skill's method)

The aim was a Go program that panics yet gets a proof from the axioms because of this change. Each attempt failed:

- **Use the stronger certificate.** A program would need to obtain `srvUberOn` from one of the four and use
  `certPreW`'s extra `E.NxT`. The four only take `srvUberOn`, and §2 shows none hands it out. A proof that holds an
  `srvUberOn` got it from the proved `NewServer`/`applySnapshot`, which Lean checked.
- **Exploit the default.** A statement could build an `AEnv` literal whose `NxT := Nx` default meant something.
  No axiom-reached text builds one where `NxT` is read. The server's literal is in proved code (`srvEnvOk`, which
  reaches no axiom: the ledger's 13.12.3 scan, consistent with this one, since no axiom mentions `srvEnvOk`'s
  callers' names here).
- **Make the end builder vacuous.** A caller of an axiom could satisfy the weaker `envAus` and gain from it.
  `envAus` sits in `srvUberBase`, a premise the caller's `srvUberOn` receives, so weakening it makes `srvUberOn`
  harder to give. And by §1 the new axioms follow from the old ones in any case.
- **Escape through a post.** None of the posts mentions the changed text (§2).

No counterexample exists that the old axioms did not already admit, because the new ones are implied by them.

## Undecided

Nothing needs a decision.

- An observation, as in B3: the four still carry `srvUberOn` in their preconditions, a hypothesis their Go never
  uses. Each change to the applier's contract (B3, now option A) reaches them through it. Narrowing their
  preconditions so that it no longer does would remove the need for these reviews.
- On the scan: `etc/tcb-report.py` printed "Lean run of 1 root modules (RaftNoAx…)", so the other groups came
  from its shared cache. The result is of this head: it reports `apply.AEnv.NxT`, which exists only here.
