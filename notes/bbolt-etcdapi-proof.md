# The proof of `bbolt_etcd_robust`: the workload side (etcd-grove#88, 2026-12-05)

This note is the plan of the workload-level proof of `bbolt_etcd_robust.spec`
(`Spec/github_com/mit_pdos/etcd_grove/examples/bbolt/etcdapi/TopLevelRobustness.lean`, program
`examples/bbolt/etcdapi`). The bbolt side (B7 `Open.spec`, B2/B3 `DB.View`/`Tx.Cursor`, B10, `DB.Sync`/`DB.Close`,
defragmentation) is the #88 lead's and is in `notes/bbolt-etcdapi-gap.md`. Stages, each landed on its own:

- **W1, pure:** the flat-map model and its Go closures (`model.go`), and the witness theorem;
- **W2, the checker** (`check.go`, `wire.go`, the address protocol);
- **W3, the server** (`server.go` but `defrag`/`defragdb`, which stay a per-function axiom until defragmentation is
  proved);
- **W4, the top level**, with the collection `etc/tcb-collections/bbolt-etcdapi.txt`.

## W1: the model

**The model's state is bbolt's own `Data`** (`Spec/go_etcd_io/bbolt/Data.lean`: `GMap GoString BktData`), so that
W3's refinement of `runOp` compares a bbolt transaction's `cur` with the model's state directly, and a bucket's entries
in order are `bktEnts` on both sides.

**The abstract transaction and outcome** (`ModelDefs.lean`):
- `TxnA`: `writable`, `ops : List Op` (Go's `Op` struct: its fields are pure), `commit`. `How` is not in it: the
  model ignores it;
- `ResA`: `code`, `found`, `val`, `pairs : List BoltEnt`, `dump : List (GoString × List BoltEnt)`, the fields
  `sameResult` compares, so that `sameResult` is equality of `ResA`s;
- `OutA`: `known`, `results : List ResA`.

**The sequential model:**
- `applyA D w op : Data × ResA` and `runTxnA D t : Data × List ResA` are `apply`/`runTxn` in Lean, case for case;
- `bboltM dec start : SeqModel Data OpV`:
  - starts at `start`;
  - steps `(i, o)` to `(runTxnA s t).1` when `dec (i, o) = some (t, out)` and either `out.known` is false or
    `out.results = (runTxnA s t).2`;
  - otherwise it is not allowed.

**Why a decoder `dec`.** Porcupine's `SeqModel` is a function of the operation's Go values `(i, o)`. A boxed `Txn` holds
a slice header, not its operations, so the abstract transaction is not a function of the value. The checker's slices are
read-only once recorded (`↦*□`), so a pure decoder agreeing with every operation of a finished history exists:
- take the first operation with the same values;
- two operations with equal values have equal contents, by agreement of the discarded points-to.

`modelFrom.spec` therefore returns `∀ dec, isModel (etcdapiS dec start) m`. `checkRound` picks `dec` for its history
(`decOfHist`) just before `CheckOperations`.

**Ownership** (all read-only, `↦$□`/`↦*□`, because the model never writes a state or a recorded slice once made):
- `bktRep l m`: `l ↦$□ m`;
- `stateRep l D`: a map of bucket maps, `dom` equal, each `bktRep`;
- `txnOwn x t`: `x.Ops' ↦*□ t.ops` and the flags;
- `resOwn r ra` / `outOwn y out`: the nested slices (`Pairs`, `Dump`, each `Bkt`'s `Pairs`);
- `etcdapiS dec start : ModelSpec GF Data`:
  - `rep _ v D` is `v` a boxed `state` with `stateRep`;
  - `ioOk i o` is `i`/`o` a boxed `Txn`/`Outcome` whose contents are what `dec` says (`txnOwn`, `outOwn`).

**The specs of `model.go`.** Each spec is functional, over the Lean functions:
- `writes`;
- `copyState`, `copyBucket`: owned, mutable copies;
- `sortStrings`: a sorted permutation, in place;
- `pairs`: `bktEnts`;
- `dump`;
- `stateOf`;
- `rangeOf`, `upTo`;
- `apply`, `runTxn`: read-only results;
- `samePairs`, `sameDump`, `sameResult`, `sameResults`, `sameBucket`, `sameState`: `b = decide (x = y)`;
- `hashString`: FNV-1a;
- `hashState`: any `w64`;
- `modelFrom`.

## W1: the witness theorem (`LinTheory.lean`, pure)

Over an abstract history `h : List (Op (TxnA × OutA))` (porcupine's `Theory.Op`) and a start `D0`:
- a log `L : List (Nat × Int)` (history index, clock at its linearization point);
- `L`'s indices are distinct and in range;
- `τ` does not decrease along `L`;
- each entry has `call ≤ τ`, and a known operation also has `τ ≤ ret`;
- every known operation is in `L`;
- the model runs `L`'s operations from `D0`;
- every operation with an unknown outcome returns no earlier than every call (`never`).

Then `Linearizable (bboltM' D0) h`, with `L`'s indices followed by the rest. The operations left at the end all have
unknown outcomes, and the model takes any unknown outcome. This is lintest's `LinTheory`, generalized to never-returning
operations and to operations that never took effect. The lemma `linearizable_dec` carries it to `histOf ops`
through `dec`.

## W1 as built (2026-12-05, helper H1)

Files: `Proof/.../examples/bbolt/etcdapi/{LinTheory,ModelDefs}.lean` (defs tier, both fully proved, no
`sorry`), and the twenty spec texts `Spec/.../examples/bbolt/etcdapi/<fn>.lean` (no proofs yet: they go to
review first). What changed from the plan above, and why:

- **`LinTheory.lean` is generic and imports only porcupine's `Theory`**: `LinWitness M known h L` over any
  model and any test `known`, with `LinWitness.linearizable` (given that the model allows every operation
  whose outcome is unknown); `viaDec dec M` (a model read through a decoder), `DecAgrees`,
  `linearizable_viaDec`; `decOfList`/`decOfList_spec`. `ModelDefs.lean` imports it and specializes:
  `bboltM dec start := viaDec dec (bboltM' start)`, `bboltM'_unknown`, `bboltM'_linearizable`. The witness
  conditions are the note's, with `never` stated of every operation with an unknown outcome, logged or not
  (an unknown one that is logged still needs its return after every later call).
- **The decoder is proved to exist, not left**: `ioRep_agree` (two recorded operations with equal Go values
  have equal contents: `Txn`/`Outcome` values are injective, from the translation's field projections, and
  the discarded slice points-to agree, recursively through `Result`, `Bkt`, `Pair`) and
  `decOfHist_ok ops abs : ([∗list] o;a ∈ ops;abs, ioRep o.Input' o.Output' a) ⊢ ⌜∀ k o a, ops[k]? = some o →
  abs[k]? = some a → decOfHist ops abs (opvOf o) = some a⌝`. `ioOk i o` of `etcdapiS dec start` is
  `∃ a, ⌜dec (i, o) = some a⌝ ∗ ioRep i o a`.
- **Fractions**: the result and transaction predicates (`pairsOwn`, `dumpOwn`, `resOwn`, `resultsOwn`,
  `txnOwn`, `outOwn`) take a `DFrac` (fresh results `DFrac.own 1`, recorded ones `DFrac.discard`; the
  comparisons take any). The state predicate is `stateOwn dq l D` (the outer map at `dq`, every bucket map
  `↦$□`), `stateRep := stateOwn DFrac.discard`: `copyState`'s and `stateOf`'s fresh maps are `stateOwn (own 1)`
  until persisted, with no second predicate. `bktRep` is not a separate definition (a bucket is `l ↦$□ m`).
- **No size bound**: Perennial's `append` takes no length premise (`wp_slice_append`), and `len` of a map
  gives `size < 2^63` itself (`wp_map_len_lt`); no state, `rep` or `ioOk` carries a bound.
- **The pure functions are stated as what they compute**: `rangeA` (no `End`: the entry of `Key`; else the
  sorted entries in `[Key, End)`, the first `Limit` if not 0) and `upToA` (the entries up to `Key` if it is a
  key, else all) are filters of `bktEnts`, not Go's loops; `dumpA` sorts `D.toList` by name as `bktEnts` sorts
  a bucket; `stateOfA` folds (a later name or key wins, as Go's map stores); `fnv1a` is FNV-1a over bytes;
  `runTxnA` runs `runOpsA` (structural recursion).
- **The specs' posts** (all functional): `writes`: `writesA k`; `copyState`/`copyBucket`: an owned copy
  (`c ↦$ M`); `sortStrings`: a sorted (`Pairwise ¬ b < a`) permutation, in place; `pairs`: `bktEnts b`;
  `dump`: `dumpA D`; `stateOf`: `stateOwn (own 1) l (stateOfA d)`; `rangeOf`/`upTo`: `rangeA`/`upToA`;
  `apply`/`runTxn`: `stateRep` of the new state and fresh results; `samePairs`/`sameDump`/`sameResult`/
  `sameResults`: `r = decide (x = y)`; `sameBucket`/`sameState`: `r = true ↔ x = y`; `hashString`:
  `fnv1a s`; `hashState`: any `w64`; `modelFrom`: `∀ dec, isModel (etcdapiS dec D) m`.

## Later stages

W2 to W4 follow `notes/bbolt-netscw-proof-plan.md` §2:
- an abstract log of committed states with a durable mark;
- the linearization points at `Begin(false)`'s update and at `Commit`'s;
- B8's and B9's synced marks for the evidence that an operation with a known outcome is durable;
- the address protocol with sessions.

Each is designed when it starts, here.
