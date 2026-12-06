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

## W2/W3 design (2026-12-05, helper H2: design only, nothing built)

New modules under `Proof/.../examples/bbolt/etcdapi/`, all in the defs tier: `Ghost.lean` (§A, §B), `Witness.lean`
(pure, §C) and `Proto.lean` (§D). Then one `Spec`/`Proof` pair per Go function (§F). Names are proposals.

### Findings first: three bbolt API asks; nothing false in the Go program

1. **An acknowledged commit is not durable through the public crash record after a no-change commit. This blocks
   W3.**
   - `boltCrashRec_putStep` keeps the old fallback when a commit leaves the data unchanged (`if S = Dn then Dl else
     Dn`).
   - Commit `k` changes the data, leaving the record at `(D_{k-1}, D_k)`. Commit `k+1` changes nothing, so the
     record stays there.
   - Then `k`'s `Commit` returns, with `boltSynced γ ν_k`. `boltCrashRec_synced` needs the record at `ν_k`, but it
     is at `ν_{k+1}`. No public law excludes a crash back to `D_{k-1}`, so the server cannot make entry `k`
     durable before it acknowledges it.
   - bbolt itself is right: by F1, `k+1`'s commit point comes after `k`'s meta sync. Its API is too coarse to say
     so.
   - **Ask B8′:** `Tx.Commit`'s update gives the synced mark of its pre-version in its commit, `<{ ⌜D' = T.base⌝ ∗
     boltSynced γ ν ∗ boltStateV γ 1 T.cur (ν+1), COMM … }>`. This is true: the writer holds `rwlock`, and `regX`
     carries the mark.
   - The commit then applies `boltCrashRec_synced` before `putStep`, and the fallback is always the pre-commit
     data (§B).
   - No law on the writer's side can replace it. Between such a law and the update, nothing public says that no
     other commit landed: `⌜D' = T.base⌝` is equality of data, not of version.
2. **Nested reader slots.** A `serve` goroutine holds three reader slots at once:
   - `s.mu.RLock`;
   - `db.Begin(false)` or `db.View` (`mmaplock`), whose spec takes the whole `threadTok`;
   - inside it, a snapshot's `sdb.View`, on another database's `mmaplock`.

   One `threadTok` cannot pay for three. **Ask:** bbolt's reader specs over Perennial's levels (`threadTokFrom l ⊣⊢
   levelTok l ∗ threadTokFrom (l+1)`; `RWMutexThreads` has level pools). `Open` would fix the database's reader
   level `l`, and `Begin(false)`/`View` would take `threadTokFrom l`. The workload then uses level 0 for `s.mu`, 1
   for `db` (and defrag's `odb`), and 2 for `sdb`.
3. **`.inv`'s `openGot` has no `boltSyncs γ`,** so the writer's reset (`boltCrashRec_close` then
   `boltCrashRec_new`, §B) cannot be used. **Ask:** `boltSyncs γ` there (true by `optsAtSyncs`), or the law
   `boltTx_wr_synced : boltTx tx γ 1 (TxView.wr D) ∗ boltStateV γ q D' ν ⊢ boltSynced γ ν`. It is needed only to make
   a known writable rollback's read event durable.
4. **The Go program: no checker false positive and no reachable server panic found,** given the protocol's facts
   (§D):
   - names, keys and values non-empty;
   - values at most 16384 bytes;
   - no write in a read-only transaction, no snapshot in a writable one.

   The proof must carry two facts:
   - **No value is ever empty**, so the log keeps `valsNE` of every state. `Bucket.Get`'s margin reads an empty
     value back as nil, which the server would answer as `Found = false`.
   - **`checkRound` reads `h.ops` without `h.mu`, after `wg.Wait`** (§A.3).

   A request over `maxFrame` (thousands of large puts) is dropped by the server's `recv`: an unknown outcome, not a
   false positive. The audit's answer is at most about 1 MiB.

### A. Global ghost state (allocated at the start, in plain invariants, so that every generation and the crash update open it)

**A.1 The event log** (`logInv`, `etcdapiN.@"log"`).
- **Types.** `Clk := Nat × Nat` (round, reading), ordered lexicographically. `Ev := commit tok (t : TxnA) (D :
  Data) (τ : Clk) | read tok τ`.
- **Indices.** An event's index is the number of commits up to it. `stOf es k` is commit `k`'s data (`∅` for
  `k = 0`: the first boot's empty database).
- **The invariant.** `logInv := ∃ g evs δ`, of:
  - `monoListAuth (γE g) evs`, the log of generation `g`;
  - `monoListAuth γD (durPre evs δ)`, the longest prefix whose indices are `≤ δ`;
  - `genAuth ½ g`;
  - `⌜LogWf⌝`:
    - indices nondecreasing;
    - `δ ≤ #commits`;
    - a commit's `D = (runTxnA (stOf prev) t).1`, and `valsNE`;
    - at most one event of each kind per token;
    - the `τ` nondecreasing, each at most `●clk` and at least its token's call.
- **Fragments, persistent.**
  - `evLbG g es`: `es` is a prefix of generation `g`'s log.
  - `evDur es`: `es` is a prefix of the log forever. A truncation to `j' ≥ δ` keeps `durPre`.
- **Tokens**, one per recorded operation, allocated between its `call` reading and its first write:
  - `tokCall tok (ρ, call)`, with `clkLb (ρ, call)`;
  - `lpR tok` and `lpC tok`, exclusive, spent by its read and commit events;
  - `askedCommit tok`, persistent, which a commit event needs;
  - `noCommit tok`, persistent: the client froze its requests without a commit request;
  - `askedCommit ∗ noCommit ⊢ False`.

**A.2 The clock** (`clkInv`).
- **Its parts:** `●clk (ρ, c)` (monotone, with persistent `clkLb τ`) and `ghostVar γcur ½ (ρ, c)`. The other half
  of `γcur` is in round `ρ`'s `histInv`.
- **The server reads it atomically,** inside a bbolt update, as `clkLb` of the current value.
- **It is bumped only by `history.now`.** At the store to `h.clock` under `h.mu`, `clkInv` and `histInv` are opened
  together; both halves of `γcur` and `●clk` move to `(ρ, c+1)`.
- **The checker bumps it to `(ρ+1, 0)` at a round's start,** with both halves of `γcur`, which it holds once the
  round is closed.

**A.3 The round's history.**
- **The resource of `h.mu`:**
  - `h.clock ↦{½} c ∗ h.ops ↦{½} sl ∗ sl ↦*□ ops`, with the spare capacity;
  - `⧗ (c + 8·|ops|)`;
  - `absList ½ abs`, where `abs : List (tok, t, call, out, ret)`, each element with a persistent `recOk ρ`.
- **`histInv ρ h`:** `(h.clock ↦{½} c ∗ h.ops ↦{½} sl ∗ ghostVar γcur ½ (ρ,c) ∗ absList ½ abs ∗ wpAuth) ∨ (wperm 1 ∗
  closed)`. The clients hold `wperm q`s. After `wg.Wait` (`sync.tokJoin`), the checker has `wperm 1`. It closes
  `histInv` and keeps `h.ops` read-only, and `γcur ½`.
- **`recOk ρ (tok, t, call, out, ret)`:**
  - `tokCall tok (ρ, call)`, or `call = 0` for a pending operation;
  - if `out` is known: `knownEv tok t out.results`, and the event's `τ < (ρ, ret)` (or no operation, no result, and
    `call < ret`: a defragmentation);
  - if not: `ret = never`, and `t.writable ∧ t.commit` or `noCommit tok`.
- **Bounds, by CounterClock's receipt mechanism** (`wp_go_step_receipt'`, `receipt_add_one_lt`).
  - `DistCrashAdequacy` gives both machines `lo ≤ receiptBound GF ≤ bound`, with `bound = etcdapiStepBound = 2^63`.
  - Each round starts a fresh `⧗ 0`. `now` spends 1 receipt and `add` 8 (it takes at least 8 steps).
  - So `c < 2^63`: the clock does not wrap, and every reading is below `never`. And `|ops| < 2^60`: `HistOk`.

### B. The server's generation invariant and the crash

**`srvInv g`** is a fresh invariant per generation, `Live ∨ crashed`. Threads open it by `inv_nc_acc`; bbolt's
updates use `ncAUd true`. Below, `n`, `δ` and `D_k := stOf evs k` are `logInv`'s.

**The phases of `Live`:**
- **boot**, until `Open`'s update commits: `osNames j [db] r h ∗ openFileC h db D_n` (B7's `.inv (some q) r Q`),
  and `δ = n`;
- **open γ i off:** `boltCrashRec γ i D_j D_n ∗ boltStateV γ ½ D_n (off+n) ∗ ⌜δ ≤ j ∧ n ≤ j+1 ∧ j ≤ n⌝ ∗ genIs ½ g ∗
  boltIno γ i ∗ boltSyncs γ`;
- **defrag's phases**, as in gap note §3: declared in W3, so that `server.defrag`'s axiom keeps its statement when
  W5 proves it.

**The laws** (in `Ghost.lean`; `etcdapiN` is disjoint from `γ.ns`):
- **read LP**, in `Begin(false)`'s or `View`'s update:
  - lend `boltStateV γ ½ D_n ν`;
  - append `read tok τ`, with `τ` the clock now, spending `lpR tok`;
  - the result is `evLbG g es`, whose last event is at index `n` and reads `D_n`.
- **raise**, for an event at index `k`, with `boltSynced γ (off+k)` (at `Begin(false)`'s or `Commit`'s return):
  - if the record is at `off+k`, `boltCrashRec_synced` sets `j := n`;
  - otherwise `n > k`, and `j ≥ n-1 ≥ k`;
  - then `δ := max δ k`, and `evLbG g es` becomes `evDur es` (the generation is the same, `genIs`).
- **writer's reset**, after `Begin(true)`:
  - `boltTx_base` gives `D = D_n`;
  - `boltCrashRec_close` then `boltCrashRec_new` give the record `(D_n, D_n)`, so `j := n` and `δ := n`;
  - for a transaction that may roll back (a one-shot with `¬commit`, or any writable session), append `read tok τ`,
    already `evDur`.
- **commit LP**, in `Commit`'s update:
  - `boltCrashRec_synced` with B8′'s mark;
  - `boltCrashRec_take`, and the two halves give `boltStateV γ 1 D_n ν`;
  - fire the update;
  - `putStep` gives `(D_n, S)`;
  - `j := n`, `δ := max δ n`, `n := n+1`;
  - append `commit tok t S τ`, spending `lpC tok` (given `askedCommit`);
  - `S = (runTxnA D_n t).1`, from `T.base = D_n` and `runOp`'s fold (§E).
- **crash**, in `Server`'s `CrashBootWpE` update (at `⊤`):
  - take `Live` out of `srvInv g`;
  - in the open phase, `boltCrashRec_crash` gives `D' ∈ {D_j, D_n}` and `fileHoldsMDurC i D'`; in the boot phase,
    B7's crash form of the file does;
  - in `logInv`: `evs := durPre evs j'`, where `j' = n` if `D' = D_n` and else `j`; then `δ := j'`, `g := g+1`, and
    a fresh `γE`. This is legal because `j' ≥ δ`;
  - allocate a new `srvInv`, in its boot phase.

Since every commit sets `j` to the old `n`, a late return can always raise.

### C. Rounds and the witness

**`roundInv ρ r`:**
- `stateRep r.start D_a ∗ evDur es_a`, where `es_a` ends with the last audit's read, at index `a`, and `D_a = stOf
  es_a a`;
- `pendRep r.pending ps`: the `(tok, t)` with `t.writable ∧ t.commit`;
- `issuedLb S ∗ [∗ tok ∈ S] (tok ∈ ps ∨ noCommit tok ∨ commitDurLe tok a)`;
- both halves of `γcur`.

It starts at `a = 0`, `D_0 = ∅`, `S = ∅`.

**The witness** (`Witness.lean`, pure), from the decoded history `hA`, the log `evs` read once just before
`CheckOperations`, and the audit indices `a` and `a'`:
- **`L`** is, in log order: the commits with `a < index ≤ a'`, and the read events of the known operations that
  are not `writable ∧ commit`. Each becomes `(tok's position in hA, τ̂ τ)`, where `τ̂ (ρ', c) := if ρ' < ρ then 0
  else c`.
- **Pending operations:** one landed in an earlier round sits at time 0, before every call.
- **Defrag** (known, no operations) has no event: it goes in at `τ = call`, in sorted position.
- **The fields of `LinWitness (bboltM' D_a) known hA L`:**
  - **nodup:** one event per kind per token, and one kind used per token.
  - **sorted:** from `LogWf` and `τ̂` monotone.
  - **call_le:** from `tokCall`.
  - **le_ret:** from `recOk`.
  - **known_mem:** a known event is durable before its return, so it is before the audit's read at `a'`. It is
    after `a`, because it was called after the last audit and the log never goes below `δ ≥ a`.
  - **runs:** indices are nondecreasing, a read at `k` reads `stOf evs k`, and every commit in `(a, a']` has its
    token in `hA` (by `roundInv`).
  - **never:** every unknown operation has `ret = never`.

Then `linearizable_viaDec` and `decOfHist_ok` (W1) give `CheckOperations = true`, so the panic is unreachable.

**The next round:**
- `a := a'`;
- `r'.start := stateOf (dumpA D_{a'})`, which is `D_{a'}` (a W1 lemma);
- `ps'` is the unknown `writable ∧ commit` operations;
- every other token is `noCommit`, or its commit is durable at an index `≤ a'`.

### D. The address protocol

**Reuse:**
- `GooseLang/Ext/Net/Slot.lean`'s deposit slots (`depSlot_register`/`depSlot_claim`), for a one-time hand-off that
  works across incarnations;
- `remote`'s `frame` and `frame_prefix_eq` (the same 8-byte LE length, `2^26`).

**New in `Proto.lean`: a conversation per connection,** `net/rpc`'s `connInv` (`Net/Proof/net/rpc/Proto.lean`)
simplified to alternation. No existing protocol lets the client choose each request after reading the last answer:
`remote`'s has one request and one answer, and `net/rpc`'s is tied to its codec.

**Per connection,** the key is `k = (γc, tok)`:
- `γc.reqs`, a monotone list, the client's authority;
- `γc.anss`, a monotone list, the server's authority, which the deposit hands over;
- `γc.base`, an agreement cell.

After `dial`, the client calls `depSlot_register cn γ k`. The deposit holds `lpR tok` (if a read event is due),
`lpC tok` (if the request may commit) and the authority on `anss`. A claim is ready once a whole first frame is
written.

**The protocols:**
- `P cn W := ∃ γ k rs, depSlotOf cn γ k ∗ reqsLb k rs ∗ ⌜W ≼ frames (rs.map encReq)⌝ ∗ [∗] reqOk`:
  - the first request is one of `reqTxn`, `reqView`, `reqShared`, `reqBegin`, `reqDefrag`;
  - the next ones are `reqOp`, then `reqEnd`, in sessions only;
  - every op is `opOk w`, the audit's `opHash` with empty names included;
  - a commit request carries `askedCommit tok`.
- `Q cn W := ∃ γ k as, depSlotOf cn γ k ∗ anssLb k as ∗ ⌜W ≼ frames (as.map encAns)⌝ ∗ [∗ i] ansOk k i as[i]`.

`ansOk` is persistent:

| request | answer | `ansOk` |
|---|---|---|
| `reqTxn`/`reqView`/`reqShared t` | `(code, rs)` | if `code = OK`, `\|rs\| = \|t.ops\|` and no `codeErr`: `knownEv tok t rs` |
| `reqBegin w` | `code` | if `OK`: `base k B`, and a durable read event of `tok` reading `B` |
| `reqOp` (the `i`-th) | `r` | if `r.code ≠ codeErr`: `r = (runOpsA w B ops[..i]).last` |
| `reqEnd c` | `code` | if `c ∧ OK`: a durable `commit tok ⟨true, ops, true⟩ S τ` on base `B` |
| `reqDefrag` | `code` | nothing |

**`knownEv tok t rs`** is `evDur es` with `clkLb τ`, where `es` ends with:
- if `t.writable ∧ t.commit`: `commit tok t S τ` on a pre-state `D`, and `rs = (runTxnA D t).2`;
- otherwise: `read tok τ` at index `k`, and `rs = (runTxnA (stOf es k) t).2`.

**Dead incarnations.**
- Deposits and conversations are global, so generation `g' > g` claims a connection dialed to `g` and serves it.
- A generation that claimed and crashed loses `lpR`/`lpC` with its thread: the outcome is unknown, and a pending
  commit that can no longer land is harmless.
- An abandoned dial (D16) is never registered, because the client registers after `dial` succeeds.

**The wire.**
- `send` and `recv` run under deadlines: `deadline_au` with `rdlTok` (`dial_rdl_au`/`accept_shared_rdl_au`), and
  `write_acc`.
- A frame over `maxFrame`, or a short read, gives `ok = false`.

### E. The server (W3)

| request (`serve`, `s.mu` read-held at level 0) | linearization point | before answering |
|---|---|---|
| `reqTxn` read-only, `reqView` (B2), `reqShared`, `reqBegin false` | `Begin(false)`'s update | `raise` |
| `reqTxn` writable `commit`, a session's `reqEnd true` | `Commit`'s update | `raise` |
| `reqTxn` writable `¬commit`, `reqBegin true` | the writer's reset after `Begin(true)` | durable already |
| `reqDefrag` | none | none |

`reqShared`'s goroutines hold fractions of `boltTx`, and `tokJoin` collects them before `Rollback`.

**`runOp`'s spec:**
- pre: `boltTx tx γ q T ∗ ⌜T.rw = w ∧ (w → q = 1) ∧ opOk w op ∧ valsNE T.cur⌝`, plus `srvSnap s` for a snapshot;
- post: `∃ T', boltTx tx γ q T' ∗ ⌜T'.rw = w ∧ T'.base = T.base ∧ T'.cur = (applyA T.cur w op).1 ∧ valsNE T'.cur⌝ ∗
  resOwn (own 1) r rA ∗ ⌜rA = (applyA T.cur w op).2 ∨ (op = snapshot ∧ rA.code = codeErr)⌝`.

**The snapshot**, under `snapMu`, whose resource is the name `snap`, absent or holding any file:
1. `Remove`, then `OpenFile(O_EXCL)`: `newMeta`.
2. `WriteTo` through `fileWriter` (`io.writerOk`, from `Proof/os/WriterStream.lean`).
3. `Close`, then `fileHolds_of_image`, giving `nameHolds`.
4. `Open.spec (.caller true)`, then `sdb.View` (B2 at `nc = false`, level 2), then `hashRead`: `dumpA D`.
5. `DB.Close.spec`, then `Remove`.

**`Server(d)`.**
- **Its resources:** `srvInv g`, in its boot phase; the names `db` (in `srvInv`), `snap` (in `snapMu`) and `db.tmp`
  (in `s.mu`'s exclusive part).
- **`s.mu`'s level-0 pool:** shared, `s.db ↦ db`, `isBolt db γ`, and the open phase at `γ`; exclusive, `boltCloser γ`.
- **The steps:**
  1. `Open` at `.inv (some q) r Q`: the update turns the boot phase into the open one, and `openGot`'s `boltState γ ½
     D` gives `off`.
  2. `Listen`.
  3. Each accepted connection gets a `serve` fork, with its own `threadTok`.
  4. The first `recv` meets `P`; `depSlot_claim` then takes the deposit.

**Shapes to announce to the #88 lead:**
- **B2, `DB.View.spec`:**
  - pre: `isBolt db γ ∗ threadTokFrom l ∗ ncAUd nc readAU Q ∗ (∀ tx D ν, txDB tx γ db -∗ boltTx tx γ 1 (ro D) -∗ Q
    (D,ν) -∗ boltSynced γ ν -∗ WP fn tx {err, boltTx tx γ 1 (ro D) ∗ Ψ err})`;
  - post: `threadTokFrom l`, and `err = nil ∗ Ψ nil`, or `err ≠ nil ∗ Ψ err`, or `Begin`'s error arm.
- **B3, `Tx.Cursor.spec`**, for both kinds of transaction (`opHash` runs in writable ones):
  - a root cursor whose `First`/`Next` give the names of `T.cur` in bytewise order (`txBytes`), then nil;
  - the value is unconstrained.
- **B8′, the levels and `boltSyncs`** (findings 1 to 3); **B7's `.inv (some q) r Q`.**

### F. The spec texts (one per Go function: pre → post)

**W2, the wire** (`wire.go` and `dec.ops`):
- `enc.u64`/`byte1`/`bool1`/`str`/`op`/`pairs`/`result`: `e.b` holds bytes `bs` (`x` read-only) → `bs ++ encX x`.
- `dec.*` (the same seven) and `dec.ops`: `d = (b, ok)` with `b ↦*□ bs` → the rest is a suffix and `ok' → ok`; if `ok
  ∧ bs = encX x ++ rest`, the result is a fresh `x`, with `rest` and `ok' = true`.
- `readFull`: `recvTok … R` → if `ok`, the next `|buf|` bytes, and `R' = R ++ buf`.
- `send`: `sendTok … W ∗ □ P cn (W ++ frame bs)` → `W ++ frame bs` if `ok`, else a prefix of it.
- `recv`: `recvTok … R ∗ rdlTok` → if `ok`, a fresh `bs` with `|bs| ≤ 2^26` and `R' = R ++ frame bs`, and `□ P cn W`
  for some `W ⊒ R'`.

**W2, the checker** (`check.go`):
- `history.now`: `histOwn h ρ q ∗ clkLb τ0` → `t`, with `clkLb (ρ,t) ∗ ⌜τ0 < (ρ,t) ∧ 0 < t⌝`.
- `history.add`: `histOwn ∗ txnOwn x t ∗ outOwn y out ∗ recOk ρ …` → `histOwn`.
- `dial`: `addrProto` → `connEnd cn false P Q [] [] ∗ connFresh cn false ∗ rdlTok`.
- `roundTrip`: the connection and `□ P` of the frame → if `ok`, an answer with `□ Q`.
- `failed`: `b ↔ ∃ r ∈ rs, r.code = codeErr`.
- `bucket`, `key`, `randomValue`, `randomOp w`: in `{a,b,c}`; one or two letters of `abcd`; 1 to 16384 copies of
  one letter; `opOk w`.
- `oneShot`: `histOwn ∗ txnOwn x t ∗ ⌜opOk on t.ops⌝` → `histOwn ∗ outOwn out ∗ (out.known → knownEv tok t
  out.results)`.
- `randomOneShot`, `session`, `defrag`, `client`: `histOwn h ρ q` → `histOwn h ρ q`.
- `audit`: `histOwn` → `stateOwn (own 1) st D ∗ evDur es`, with the audit's read event at `a'` and `D = stOf es a'`.
- `checkRound`: `roundInv ρ r ∗ chk ρ` → `roundInv (ρ+1) r' ∗ chk (ρ+1)`.
- `Check`: `isPkgInit ∗ addrProto ∗ logInv ∗ clkInv ∗ roundInv 0 ⟨∅, []⟩ ∗ chk 0` → returns only if `¬WellFormed`.

**W3, the server** (`server.go`, except `defragdb` and `syncDir`, which only `server.defrag` calls):
- `etcdOptions`: → `optsAtSyncs`.
- `rollback`: `boltTx tx γ 1 T` → `txDone`, and the level token back if read-only.
- `end(tx, c)`: `boltTx tx γ 1 T`, and if `c`, `lpC ∗ askedCommit ∗ ⌜T.cur = (runTxnA T.base t).1⌝` → `code`; if `c
  ∧ OK`, a durable commit event.
- `forEach`, `unsafeRange`, `upToKey`: a bucket `m` at fraction `q` → `pairsOwn (own 1)` of `bktEnts m`, of `rangeA m
  op`, or of `upToA m last`.
- `hashRead`: `boltTx tx γ q T` → `dumpOwn (own 1) (dumpA T.cur)` (needs B3).
- `fileWriter.Write`: the `os` writer stream's contract.
- `server.snapshot`: `srvSnap s ∗ boltTx tx γ q (ro D)` → `{Dump := dumpA D}`, or `codeErr`.
- `server.runOp`: as in §E.
- `server.oneShot`/`view`/`shared`: `srvConn s ∗ threadTokFrom 1 ∗ lpR/lpC tok ∗ opsOk` → `(code, rs)`, meeting
  `ansOk`'s first row, with the token back.
- `answer`: `sendTok … W ∗ ansOk k i (code, rs)` → `W ++ frame`.
- `server.serve`: `srvGenThread g ∗` the acceptor's tokens `∗ threadTok` → `threadTok`.
- `server.serveSession`: `boltTx tx γ 1 T ∗ base k B ∗` the conversation (`∗ lpC` if writable) → `threadTokFrom 1`.
- `Server`: `srvGen g L ∗ addrProto ∗` the globals → returns only if `¬WellFormed`, or if `Open` or `Listen` fails.
- `server.defrag`: **a per-function axiom in W3, a trust change to review.** `s.mu` held exclusively and `srvInv` at
  any phase → the same, with `code` unconstrained.

### G. Order of work (about one session per chunk)

| chunk | work | needs from bbolt |
|---|---|---|
| W2a | `Ghost.lean` (the invariants, tokens, the laws of §B as ghost steps, truncation); `Witness.lean` | nothing |
| W2b | the wire (`enc`/`dec` round trips, `readFull`, `send`, `recv`) | nothing |
| W2c | `Proto.lean`, `dial`, `roundTrip` | nothing |
| W2d | `history` (`now`, `add`, the close), the generators, `failed` | nothing |
| W2e | `oneShot`, `session`, `defrag`, `audit`, `client`, `randomOneShot` | nothing |
| W2f | `checkRound`, `Check` | nothing |
| W3a | `srvInv`, the crash update, `Server`'s boot | B7's `.inv`, finding 3, B8′ |
| W3b | `runOp`, `forEach`, `unsafeRange`, `upToKey`, `hashRead` | B3 |
| W3c | `rollback`, `end`, `oneShot`, `view`, `shared`, the LP lemmas | B2, B8′, the levels |
| W3d | `serve`, `serveSession`, `answer` | the levels |
| W3e | `snapshot`; the statement of the defrag axiom | B2 at `nc = false` |

W2 needs nothing new from bbolt: the server's side of the protocol is stated in W2c and proved in W3.

### H. Open questions and risks

- **B8′ is required** (finding 1). If it is refused, the fallback is a write view that carries its base version,
  with `Commit`'s update pinning `ν` to it. That too changes a bbolt spec.
- **The levels** (finding 2): without them, the server cannot hold `s.mu` and a read transaction on one goroutine. A
  counted stock for `s.mu` has no natural bound.
- **The defrag axiom** is only as good as `srvInv`'s defrag phases (and gap note §3's risk about a durable non-crash
  `Close`). Review it with the phases written out.
- **The lock-free history read** (A.3) has no precedent: check that `sync.tokJoin` returns every client's `wperm`.
- **B7:** check that `openFileC h db ∅` covers an absent `db`, and that its crash form gives the boot phase back.
- **`fileWriter`:** check that its `os` errors meet `Tx.WriteTo`'s `http.errStrOk`.
- **No case is assumed away:** under `FsNoErr`, the workload handles every error arm `Begin`, `Commit` and `Open`
  have left.

## W2, the checker's side, as built (2026-12-06, helper H6: definitions and spec texts, no proofs)

Modules (defs tier, `Proof/.../examples/bbolt/etcdapi/`): `WireDefs` (pure encoders: `encU64` ... `encResult`,
`encOps`, `Req`/`encReq`, `Ans`/`encAns`, `frame`/`frames` = `remote`'s), `Ghost` (§A), `Proto` (§D), `Witness` (§C).
Spec texts: `Spec/.../etcdapi/{history__now,history__add,dial,roundTrip,oneShot,randomOneShot,session,defrag,client,audit,
checkRound,Check}.lean`. What differs from the design above, and why:

- **A commit event stores no state** (`Ev.commit tok t τ`): `stOf es k`/`stEnd es` are `runTxnA`'s fold over the
  commits, so `LogWf` has no state clause, and indices are derived (`durPre` is the prefix before the `δ+1`-th commit).
- **`askedCommit tok t` names the transaction** (the decision `tok.a` is a one-element list of `Option TxnA`,
  `noCommit` is `none`). A pending transaction's commit can land in a later round's window; the witness must run the
  recorded `t`, which nothing tied to the event's `t` before.
- **The round's issued tokens** (`RoundNames.iss`, keys persistent; `tokCall` includes `issuedIn tok τ.1`) **and the
  parked fractions** (`RoundNames.un`, `tokUnrec ρ tok q`): issuing a token parks a fraction `q` of the client's
  permission in `histInv`; `history.add` gives it back. With the whole permission back, no token is issued and
  unrecorded, so the closed round's issued set is its recorded set, which `roundInv` keeps for good
  (`roundClosed`: each issued token settled). The note's `issuedLb S` had no such completeness argument. An earlier
  round's pending transaction is issued again by the checker at the round's start, so every record spends a `tokUnrec`.
- **No `chk ρ`**: `roundInv` holds the checker's exclusive parts (the rounds' names' authority, half of the clock);
  `Check` starts from `chkStart`.
- **`isHist` owns the receipt bound** (`receiptBound GF ≤ 2^63`, `notes/bounds-plan.md`): `history.now` takes no
  premise; `checkRound` and `Check` take it.
- **`Check`'s address**: `⌜addrOk d.Server' = false⌝ ∨ etcdapiAddr d.Server'` (a case split on the input), post
  `⌜addrOk d.Server' = false⌝`.

- **The history's fields are lent, not split for good** (H10, 2026-12-06, the lead's decision): the
  stores to `h.clock` (`now`) and `h.ops` (`add`) are not atomic (GooseLang's `PrepareWrite` and
  `FinishStore`), so the lock's holder needs the whole points-tos across each, which a half kept in
  `histInv` for good forbade (`history.now`/`add` were unprovable). `histOpen` now holds its halves as
  `histFields`: at rest, or lent to the lock's holder (`RoundNames.lend`, `ghostVar` of
  `Option (Qp × Nat × GoSlice)`, halves in `histR` and `histOpen`), which parks a fraction of its share
  of the round's permission; the checker, with the whole permission, finds them at rest for its unlocked
  read of `h.ops`. `histOpen` also keeps `c < 2^63` (the receipts' bound, so that the lent clock's
  value is the lock's). Laws: `hist_lend`, `hist_return_now` (with `clk_bump`), `hist_return_add` (the
  record appended, its token's parked fraction back).
- **One receipt per record** (H15, 2026-12-06): `histR` holds `⧗ (c + |ops|)`, not `⧗ (c + 8·|ops|)`:
  `add` reaches three resolutions (`Lock`, `append`, `Unlock`), not eight, and nothing needs `|ops| < 2^60`
  (only `c < 2^63`, for the clock).
  **Wrong** (H31, 2026-12-06): `checkRound`'s `porcupine.CheckOperations` needs `HistOk h.ops`, whose first
  conjunct is `|ops| < 2^60`; one receipt per record under `receiptBound GF ≤ 2^63` gives only `|ops| < 2^63`, and
  `histOpen` keeps no bound on `|ops|` at all. Open (for the reviewer): the step bound `2^60` (`checkRound.spec`,
  `Check.spec`, `etcdapiStepBound`), with `histOpen` keeping `c + |ops| < receiptBound GF` from `history.add`'s receipts.

- **Four blockers found at the proof stage** (H15, 2026-12-06; OK'd by coordinator-E, #88 7452361133,
  applied by H17, ledger entry of 2026-12-06): (1) `roundTrip` is unprovable over `recv.spec`: its failure post says nothing of `dv.b'`
  (the code returns `dec{}`), while `roundTrip`'s failure post needs `a.b' ↦* []`; fix: `recv`'s `ok =
  false` case gives `dv.b' ↦* []`. (2) `roundWitness.law` is false: `RoundFacts` relates an event-less
  known record's (a defragmentation's) call and return not at all (two such records at call 10, return
  1 are not linearizable); fix: `r.call < r.ret` in `recOut`'s and `rec_known`'s defrag case. (3) A
  known record's `ret ≠ neverN` (`recOut`) does not follow from `history.now`'s post (`t = 2^63-1` is
  allowed); fix: drop it from `recOut` and `rec_known` (the witness never uses it). (4) `WellFormed` has
  no spec, which `Check` needs.
- **Proved over their callees' specs** (H17, 2026-12-06): `roundTrip` (with `ansP`'s bound on the answers'
  bodies, the fifth finding of the ledger entry), `defrag`, `oneShot`, `session`, `WellFormed`; with
  `randomOneShot`, `audit` and `client` they link (`--skip-unproved` still drops `checkRound`, `Check`).
  `roundWitness_law_holds` is H23's (`WitnessLaw.lean`). Left: `checkRound` and `Check` (W2f), which need the
  laws of the round's start and close (below), never written.
- **Proved over their callees' specs** (H15): `client`, `randomOneShot`, `audit`; laws `tok_issue`,
  `tok_noCommit`, `tok_askCommit` (Ghost), `conv_register` (Proto), `hist_return_add`.
- **`checkRound`** (H25, 2026-12-06): blocked on `audit.spec`, whose `es` is any durable prefix (nothing ties
  it to the audit's read event), while `roundInv (ρ+1)` needs every issued token settled at `nCommits es`
  (counter-model: `es = []`); proposed fix for the reviewer: `audit` and `oneShot` take `evDur es0` and
  return `es0 <+: es`. `histOpen` now keeps `∀ r ∈ abs, r.call < neverN` (`RoundFacts.rec_bound`, which
  `c < 2^63` alone did not give; `hist_return_add` derives it from the clock, `opRec_call_le`). Laws of the
  start and close in `Round.lean`: `clk_round`, `round_alloc`, `tok_reissue` (a pending transaction issued
  again while the checker holds the whole permission), `hist_close`; pure and family lemmas for
  `RoundFacts` (`commit_not_after`, the window's step; `fn_of_agree`, `callOf`/`decided` from agreeing
  persistent facts; `auth_lbs`).
- **`checkRound`, the handle split** (H27, H30, 2026-12-06; #88 7454098821, ledger W2 "Seventh"): `audit.spec`
  on `histOwn` let the audit record a committing transaction after its prefix; now `histView`/`histCommit`, a
  view's token decided `noCommit` at its issue, and the round's commits sealed after `wg.Wait`
  (`Round.hist_seal`; `hist_close` gives every issued token recorded before the seal or `noCommit`;
  `tok_reissue` gives the persistent `ghostMapElem γr.iss tok`, takes the checker's unsealed half).
- **`checkRound`, still blocked** (H30, 2026-12-06), two more gaps, both in its spec's vocabulary, for the
  reviewer: (1) `pendRep` needs `askedCommit` of every pending transaction, while `recOk` allows a record of
  a writable committing transaction whose token decided `noCommit` (a client meeting `client.spec` may record
  one; the checker then puts it in `next.pending`, and `askedCommit` is exclusive of `noCommit`); fix:
  `pendRep`'s `askedCommit p.1 p.2` → `askedCommit p.1 p.2 ∨ noCommit p.1`, or `recOk`'s `noCommit` disjunct
  with `⌜¬(t.writable ∧ t.commit)⌝`. (2) `checkRound`'s `wg.Add(1)` runs in a loop of unbounded length; the
  counter is bounded only by the live goroutines (`sync.tokJoinL`: `2 * threadBound GF ≤ 2 ^ 31` and the
  caller's `levelTok 0` at each `Add`), and `checkRound.spec`/`Check.spec` have neither (only
  `receiptBound`); fix: both take `threadBound GF ≤ 2 ^ 30` (or `[ThreadBoundLe GF (2 ^ 30)]`) and `levelTok 0`
  in the pre and post, as `etcd/dist/client`'s `CallAll.spec`.
- **`reqP` waits for the answers** (H35, 2026-12-06; #88 7454638768, ledger W2 "Ninth"): `reqP` carries a lower
  bound `ans` of `k.anss` with `rs.length ≤ ans.length + 1` (request `i+1` written only once answers `0..i` are held),
  so `serveSession`, its authority of `k.anss` at the answers it wrote, cannot read a request past a failed `send`
  (`Proto.reqP_anss_le`, `reqP_anss_le_succ`); on the checker's side only `roundTrip` changed (`convC`'s lower bound).

Laws left for the proof stage (W2a/W2c): allocation (`EtcdapiGS`, `logInv`, `clkInv`, round 0), the clock's bump
(`now`, the round's start), a token's issue (`histOwn q ⊢ histOwn (q/2) ∗ tokFresh … (q/2)`), the decisions
(`tokUndecided ⊢ askedCommit`/`noCommit`, `askedCommit ∗ noCommit ⊢ False`, `askedCommit_agree`), the event appends
(read LP, commit LP, raise, the writer's reset, truncation: §B), `durPre` monotone (`durPre (durPre evs j') δ = durPre
evs δ` for `δ ≤ j'`), the round's close, the slot's registration (`dialed` with `tokFresh` to `convC c k [] []`), the
conversation steps (`reqP`/`ansP` over `send`/`recv`), and `roundWitness.law`.
