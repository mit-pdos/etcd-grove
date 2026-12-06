# A reader's `managed` token in bbolt's transaction registry (review-mgown, 2026-12-05)

This is a non-author review, done with the `axiom` skill. It covers the change on branch `i88-view/2026-12-06`
(worktree `/shared/etcd-grove-wt/i88-view`, HEAD `2d603c6982`; diff against `0d5c4524cb`) to
`Proof/go_etcd_io/bbolt/Inv/Names.lean` and `Proof/go_etcd_io/bbolt/Inv/Tx.lean`. The change makes three edits:

- `TxNames` gains a field, `mg`.
- There is a new predicate, `mgOwn r tx q m`. It holds the `managed` field at `q`, a discarded share of the `dghostVar r.n.mg`, and an owned share
  of `q` when `m` is set or `q/2` when it is not.
- `rtxFrac` holds `mgOwn r tx q t.managed'` in place of `managed ↦{q} t.managed'`. Its pure fact `t.managed' = false` becomes `True`.

The change was made for the new `DB.View.spec`. The callback gets `boltTx tx γ ½ (ro D)` while the field is
`true`.

I only read the worktree. Nothing was built, and I attempted no Lean counterexample, because no attack got
as far as a state where the new definitions say something false.

## Target

The axioms whose statements reach `TxNames`/`rtxFrac`/`mgOwn` through `isBolt` (via `isBackend`):

- In the post: `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist`, `wp_proofRestart`.
  The path is `bootOk`/`bootOkR` → `isBackend`.
- In the pre only (23): `auth.NewAuthStore.wp_proof`, `EtcdServer.{leaseTimeToLive,monitorStorageVersion,
  rangeStream}.wp_proof`, and the `etcd_dist` `*_dist.wp_proof` axioms
  (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/*Dist.lean`).

None of these axioms' texts changed. What they mean changed, because they are stated over `isBolt`/`isBackend`.

## Verdict

| Axiom | Verdict |
|---|---|
| `bootstrap.wp_proofOne` | **survives** |
| `bootstrap.wp_proofUnserved` | **survives** |
| `bootstrap.wp_proof_dist` | **survives** |
| `bootstrap.wp_proofRestart` | **survives** |
| the 23 pre-only axioms | **survive** |

There is no counterexample. For every fraction below the whole, the new `rtxFrac` is *weaker* than the
old one: `managed` may be either value, where it used to be `false`. For the whole it is equivalent:
`mgOwn_whole` still gives `managed = false`, and the change adds a ghost token that bbolt's own proved
`Begin` allocates. `isBolt` itself mentions no `mg` resource.

## Reasoning

### 1. What `isBolt` holds of a reader: nothing of `mg`

`isBoltDef` → `isBoltP` → `isBoltCoreP` holds `inv (txsN N) (txsInv B p sp t0)`. `txsInv` is the
authority `B.txs : Loc → TxReg` with one `txEntry` per transaction (`Inv/Txs.lean:156-172`). A live reader's entry
holds these resources:

- its `tx.db` quarter;
- `done`;
- `stats`;
- either `txExcl` (`r.n.v` half, `done` half, `mmaplock` read-locked, the pool loan, the `statlock`
  token, the `rds` half) or the `ex` token;
- `readerHandles`.

None of these is `rtxFrac`, the `managed` field or `r.n.mg`. `rwR`, `metaR`, `Pm`/`Ps` and `rdPair` do not
mention `TxNames.mg` either. So the only thing `isBolt` gains is that each registered `TxReg` carries one more `GName`,
which nothing constrains. A client cannot derive any `mg` token or any value of `managed` from
`isBolt` alone. `mgOwn` appears only inside `rtxFrac`, so only through `rdTx`/`rdTxK`/`boltTxDef`, which
is what the holder of a transaction owns.

### 2. What `isBackend` holds: whole Begin'd readers

`isBackend` holds bbolt transactions as `txLive tx γ q T = onFs (boltTx tx γ q T)` (`backend/InvBbolt.lean:359`).
The idle read side holds the long-running `readTx` whole (`ReadSide.lean:513,591,825,948`), or split into halves
shared with in-flight readers. The batch side holds the writer whole. Every such `tx` comes from
`backend.unsafeBegin` → `db.Begin(false/true)` (`backend.go:607-610, 691-692, 782-783`). This is proved
(`backend/Link.lean:239`, `wp_unsafeBegin` from `bbolt.DB.wp_Begin`), and `wp_newBackend`/`wp_New` are
proved over `bbolt.wp_Open`.

In Go, `Begin` never sets `managed`. Only `DB.View`/`DB.Update` set it, on their own local
transactions (`db.go:1126,1157`), and they clear it before they return. etcd calls `db.View` only in
`backend.Hash` and `hashBucketUpToKey` (`backend.go:433,1073`). Neither callback keeps the `tx`, and
neither runs as part of bootstrap. So at the moment bootstrap returns:

- every bbolt transaction reachable from the backend has `managed = false`;
- the new invariant's whole-reader law, `managed = false`, holds;
- each fractional share's existential `t.managed'` is witnessed by `false`, with the owned token share `q/2`.

Those shares sum to `½` over the whole reader, which is valid with the discarded share.

The token is allocated by `rd_names_alloc` (`Txn/RdReg.lean`) and split in `rdTxK_intro` (`Txn/RdInit.lean:78-86`).
Both belong to bbolt's proved `Begin`. So the resources the bootstrap posts assert are exactly what a proof of the real
code produces. bbolt has no axioms (`grep '^axiom' Proof/go_etcd_io/bbolt` is empty).

### 3. What a client could newly derive from the post

From the post, nothing new. `isBackend` and `isBolt` are sealed. The only new laws about `managed` are internal to bbolt:

- `mgOwn_agree`, `mgOwn_whole`, `mgOwn_fractional`;
- `boltTxDef_mg_open`;
- `rdTxK_flags_acc`, which now gives `∃ m, ⌜q = 1 → m = false⌝`.

None of them is in `Spec/go_etcd_io/bbolt/Api*.lean`. The only client-visible change is `DB.View.spec` itself. Compared with the old definitions:

- **A token share:** it can only be had together with a share of the `managed` points-to, inside a `boltTx` the client already
  owns.
- **A value of `managed` at a fraction:** it is existential. A share no longer implies `false`, so this is weaker.
- **Readers live at return:** nothing new. They are recorded the same way, and `mg` is not in the invariant.

The one new state the change admits is a `boltTx … ½` whose `managed` is `true`. That is the callback's half inside a real
`View`. The attack I tried was to pass such a half to an axiom whose real code then calls `Rollback`/`Commit`, which
would panic with `managed tx rollback not allowed`. It fails for two reasons:

- No trusted axiom takes a raw `boltTx`/`txLive`. A grep over `Proof/` and `Spec/` finds no axiom whose file mentions either,
  except docstrings in `InvBbolt.lean`/`InvSnapshot.lean`.
- `isBackend`'s transactions are all the backend's own Begin'd ones. A Go program cannot put a `View`
  transaction into `backend.readTx`/`batchTx` (unexported fields set only from `unsafeBegin`), and the logic offers no law that would.

Every proved `Rollback`/`Commit` still needs the whole, which gives `false` (`Tx__Rollback_r`, `RollbackRSpec`).

### 4. The 23 pre-only axioms

Each takes `isBackend` (or the server/dist handles built over it) in its pre. A stronger pre could not make one of them false.
A weaker pre could, if it admitted a real state where the call panics. Here the pre is weaker only for a
bbolt transaction share whose `managed` is `true`, and such a share can only be a `View` callback's
transaction, which `isBackend` never holds (section 3). For the whole it is the old pre plus a token. Those axioms' code
(auth store construction, lease TTL, storage-version monitor, range streaming, the dist RPCs) reaches
bbolt only through the backend's `readTx`/`batchTx`/`ConcurrentReadTx`, all Begin'd. And whatever they give
in their posts is stated over the same sealed predicates. No new consequence follows.

## Docstring nits

1. `Inv/Tx.lean:347` (`mgOwn`'s docstring) refers to `boltTx_mg_open`. The lemma is `boltTxDef_mg_open`
   (`Inv/Tx.lean`, after `boltTxDef_nonnull`), and no `boltTx_mg_open` exists.
2. `Inv/Names.lean:147` says the `mg` token is "a discarded share, so that the whole of the owned part is never
   held". More exactly: a discarded share **plus** owned shares (`q` set / `q/2` not set), so that the owned
   part is never whole *together with* the discarded share. As written it reads as though the token were only
   the discarded share.
3. `rtxFrac`'s pure fact is now a literal `True` kept for positional stability. That is acceptable, but a reader of
   `rtxFrac`'s facts might take it for a dropped obligation; the docstring explains it, which is enough.
