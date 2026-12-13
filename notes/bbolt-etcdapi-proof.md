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

## W3a as built (2026-12-06, helper H8: definitions, law statements and two spec texts, no Go proofs)

Module `SrvInv.lean` (defs tier); spec texts `Spec/.../etcdapi/{Server,etcdOptions}.lean`. What differs from §B/§E:

- **The tie to the log.** `logInv`'s half of `ghostVar eg.gen` is now of `(g, evs, δ)`, not `g`; `srvLive g sn` holds
  the other half, so the server's phase is stated over the log itself (`D_k = stOf evs k`, `n = nCommits evs`).
- **Per-generation names** `SrvNames` (`cell`, `dead`, `dir`): `srvCtx g sn := inv srvN (srvLive g sn ∨ crashed ∗
  srvDead sn)`; the crash update holds `srvDead sn` (the token refutes the crashed side when it opens the invariant).
  The cell (`srvCell sn ½ c`, a `ghostVar` of `SrvCell`) is the phase both the invariant and the thread (then `s.mu`)
  agree on; the boot cell carries the log and the claim's history `h` that `Open`'s update must be given up front.
- **The version offset** is `DbCfg.ν0`/`n0` (the version when the log had `n0` commits; index `k` is version
  `ν0 + (k - n0)`, `n0 ≤ δ`), not an integer `off`.
- **Phases**: `boot evs h` (claim half, `dbNameCrash`, `openFileC h db D_n`, `δ = n`); `opening γ i` (Open committed,
  not returned: record `(D_n, D_n)`, the name maybe lost if `D_n = ∅`); `live c` (record `(D_jx, D_n)` with `δ ≤ jx ≤ n ≤
  jx + 1`, half at `ν0 + (n - n0)`, `boltIno`, `boltSyncs`, the name durable); `lent c` (as `live`, the half lent to
  defragmentation's `Close.specC`); `closed evs h` (the name `db` names, after every crash, one of the files `I`, each
  `fileHoldsMDurC` of `D_n`: after `Close`, across the rename and `syncDir`). `lent`/`closed` are declared for
  `server.defrag` (W3e/W5), minimal: what a crash finds, nothing of `defrag`'s steps; reopening goes back to `opening`.
- **The name's crash promise** `dbNameCrash j h P` restates the backend's `nameCrash` at `db` (no backend import).
- **Proved (pure)**: `commitsOf_durPre`, `stEnd_durPre`, `nCommits_durPre`, `stOf_durPre`, `durPre_prefix`,
  `durPre_mono`, `prefix_durPre`, `durPre_idem`, `LogWf.raise`, `LogWf.truncate` (the crash's log), the `_append` lemmas.
  **Stated, not proved** (`.law`): `srvRead` (read LP, an `ncAUd` read update for `Begin(false)`), `srvRaise`,
  `srvReset` (writer's reset with its read), `srvCommit` (commit LP, an `ncAUd` commit update with B8′'s mark),
  `srvOpenAU` (boot to opening, in the `osAUnc` form, see below), `srvCrash` (in `Net.CrashBootWpGT`'s crash-update form).
  Not stated yet: opening to live (needs ask 2), the first generation's allocation, the defrag phases' steps.
- **Checked by hand against the landed bbolt specs: no law is false.** Commit: `take`, agreement with the half, B8′'s
  mark, `boltCrashHole_synced`, `putStep` give `(D_n, S)` whatever commits overtook. Raise: `n = k` uses
  `boltCrashRec_synced` with the half (version pinned by `ν + n0 = ν0 + k`); `n > k` has `jx ≥ n - 1 ≥ k`. Crash: `D'
  ∈ {D_jx, D_n}`, `j' ∈ {jx, n} ≥ δ`, new log `durPre evs j'` (`stEnd_durPre`), dur list grows to it (`durPre_mono`).
- **Asks for the bbolt lead** (also in the ledger entry): (1) `Open.spec`'s `.inv` update as `ncAU` (a plain AU cannot
  be built over `P ∨ crashed ∗ _`); (2) at an absent name, the create's durability in `Open`'s post (it syncs the file,
  which commits the create on the stock-ext4 configuration); (3, statement) the top-level bounds `2 ^ 30`/`2 ^ 63` exceed `Open`'s
  `2 ^ 29`/`2 ^ 62` (pending Upamanyu). **Levels (B10, not landed)**: `s.mu` at level 0, `db` at 1, `sdb` at 2; no text
  here names a level yet.
- **Ask (1) landed, `srvOpenAU.law` to restate (H21, 2026-12-06; decided: coordinator-E OK on #88 request 7452877193,
  committed by H22, see "W3a laws as proved").** b4r-r4 (`a9044a91f7`) made
  `openHold`'s `.inv` update an `osAUnc` at `boltAuMaskC N` (`Proof/os/SharedAu.lean`): each opening receives `notCrashed`
  and gives it back at once; the commit gives `Q x.1 x.2.2` of the outcome `x = (γ, oc, i)`. The law as stated (`notCrashed -∗
  AU <…> COMM notCrashed ∗ srvCell ½ (.opening γ i)`) holds the token across the whole update; `osAUnc_au` goes only from
  `osAUnc` to that shape, not back, so `Server`'s proof cannot feed it to `Open.spec`. The restatement (its update is
  `openHold (.inv (some ½) ½ (fun γ i => srvCell sn ½ (.opening γ i))) dbN sn.dir dbName h (stEnd evs)` less `osCrOwn`, by
  `unfold`; `Server` needs no `notCrashed` of its own):
  ```
  abbrev srvOpenAU.law : Prop :=
    ∀ (g : Nat) (sn : SrvNames) (evs : List Ev) (h : Fs.NamesH),
      srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.boot evs h) ⊢
        Fs.osAUnc iprop(Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) h ∗
            bbolt.openFileC h dbName (stEnd evs))
          (fun x : bbolt.BoltName × Option (Nat × Nat × Fs.Ino) × Fs.Ino =>
            iprop(⌜x.1.ns = dbN ∧ crIno dbName h x.2.1 x.2.2⌝ ∗
              bbolt.boltCrashRec x.1 x.2.2 (stEnd evs) (stEnd evs) ∗
              crOut sn.dir dbName h (DFrac.own (1 : Qp).half) x.2.1))
          (fun x => srvCell sn (1 : Qp).half (.opening x.1 x.2.2)) (bbolt.boltAuMaskC dbN)
  ```
  `srvOpenAU_holds_tl`'s proof carries over: `osAUnc_coiter` with `P := srvCell ½ (.boot evs h)`, then the same steps
  inside the accessor (`inv_nc_acc` already returns the token; the abort closes the invariant and gives `P` back). Checked
  on a scratch copy on the VM (`lake env lean`, no error, with the holder identity as an `example`). It still takes
  `Timeless (fileHoldsMDurCI)`: bbolt exported `fileHoldsMDurC_timeless` (R4 point 1) but not `fileInitC`'s.
- **`Server.spec`'s post is `True`**: `Listen`'s error is unconstrained, so "returns only if …" is no state fact; the
  spec's content is safety in every generation and the invariant kept for the crash.

## W3a laws as proved (2026-12-06, helper H11)

`SrvLaws.lean` (defs tier; no linked result needed) proves the laws by the law pattern, with the log's append
lemmas (`LogWf_snoc_read`/`_commit`, `evOks_clk`, `lpR_fresh`/`lpC_fresh`, `durPre_prefix_mono`):
- `srvRaise_law_holds`: as stated.
- `srvCommit_law_holds`, `srvRead_law_holds`: the laws gained `c.γ.ns = dbN →` (#88 7451183404). The update's mask
  `⊤ \ ↑c.γ.ns` must contain `srvN`, `logN` and `clkN` before `srvCtx` can be opened. The backend's `cmtK_commitAU`
  takes the same premise.
- `srvReset_law_holds`: H11 gave the law the caller's `boltSyncs c.γ ∗ boltIno c.γ c.i` (interim, option (a)):
  `srvRec`'s copies are under a later, and `boltCrashRec_new` must run outside the later because it takes and
  returns the caller's `boltTx`. **H24 (2026-12-06):** premise dropped (option (b), #88 7451183404, "Once they land,
  drop (a)'s premise"): `srvRec`'s copies are taken at once with bbolt's `boltSyncs_timeless`/`boltIno_timeless`
  (`i88-apilaws`, `dc7f9ff181`). No caller used the premise; `srvGenCtx` (named by `end_.spec`) keeps its
  `boltSyncs`/`boltIno` conjuncts, now unused by any law (dropping them is a `Spec/`-visible change, not made).
- `srvOpenAU_law_holds`: H11 proved it given `∀ i D, Timeless (fileHoldsMDurCI i D)` (`srvOpenAU_holds_tl`); the
  update's precondition is in the boot phase, under a later. **H24:** the hypothesis is gone, discharged by bbolt's
  exported `fileHoldsMDurCI_timeless`; `srvOpenAU_holds_tl` is now `srvOpenAU_law_holds`.
  **Decided (H22, 2026-12-06; coordinator-E OK on #88 request 7452877193, `posts/w3a-openau.md`):** the law is restated
  in the `osAUnc` form above (H21's text, verbatim), and the proof is `osAUnc_coiter` with the boot cell kept across
  the aborts. `srvOpenAU_hold` proves the holder identity: `osCrOwn sn.dir db h (some ½)` with the law's update gives
  `openHold (.inv (some ½) ½ (fun γ i => srvCell sn ½ (.opening γ i))) dbN sn.dir db h (stEnd evs)`, by `unfold`.
- **The boot phase knows `db` is not a directory** (H22, 2026-12-06; same OK). `srvPhase .boot evs h`'s pure fact
  gains `∀ J, h.cur !! dbName ≠ some (.dir J)`, which is `Open.spec`'s `.inv` `openPrem` conjunct. Without it
  `openFileC` at a directory is only `⌜D = ∅⌝`. `srvGen0_alloc` (`Start.lean`) gets the fact from the start condition:
  the tree's entry is `none`. `srvCrash_holds_bb` gets it from `srvPhase_crash` and `srvRec_crash`, which now also
  return `∀ J, V'.now.entry j db ≠ some (.dir J)`: a crash leaves `db` naming a file or nothing in every phase. The
  boot phase re-checks its own fact through the name's crash promise. `srvCrash.law`'s post did not need the
  approved extra conjunct: the fact lives in the new `srvCtx`'s boot phase, which the post already gives.
- `srvCrash` (H12): restated as coordinator-E OK'd it (#88 7451237260; proposal 7451224457) and proved as
  `srvCrash_holds_bb`, given bbolt's crash law for a crash-left database file, `fileHoldsMDurCI_crash.law`
  (stated in `SrvLaws.lean` exactly as the backend's `fileHoldsMDurCI_crash`). **H24 (2026-12-06):** bbolt now
  exports it (`bbolt.fileHoldsMDurCI_crash`, `ApiCrash.lean`, same statement up to the generic `hlc`); the
  hypothesis and the local `fileHoldsMDurCI_crash.law` are gone and the theorem is `srvCrash_law_holds`. The law takes the kept `£ 1` (the phase's bbolt pieces come out of `srvCtx` under a later),
  the old generation's `osSharedInv R` (`crashRest_region'` for the name `db`, `crashRest_treeS'` for the new
  tree), the path, and `(dir, sn.dir) ∈ R`: the directory is a root, and a crash keeps the roots and their
  inodes, so its durability needs nothing more. The post adds `sn'.dir = sn.dir`, the new generation's
  `osSharedInv R` and path at `dq` (what the next crash takes) and the crash rest with the tree taken
  (`Dx`: the file `db` took). No `Timeless` hypothesis: the credit strips the later.
  - W4's discharge: the first boot already needs the directory's path (`Server`'s pre, `srvBoot`; the program
    does not create `d.Dir`, `server.go`), so W4 needs a start-state fact relating `d.Dir` to the server
    machine's roots in any case; the crash law asks it in the form "`d.Dir` is a root" (as dist's
    `ServerStart` asks of the data directories, `etcdWalAreasInit`), its inode `sn.dir` at the first boot,
    and each crash keeps it (`sn'.dir = sn.dir`, the same `R`). No condition beyond the first boot's, if W4
    states that fact as a root; if W4 wanted `d.Dir` below a root (a path with components), the law would
    need the spine's durability instead (a commit lower bound on the components' claims, through
    `crashRest_region'`). The `£ 1` per crash comes from the machine's crash resources, as dist's `KeepB`.
    The rest of the new tree (other directories' claims, the other roots' call permissions,
    `osAboveInv`) is dropped: the server is the machine's only file user.

## W3b–e texts (2026-12-06, helper H13: spec texts, no Go proofs)

Spec texts `Spec/.../etcdapi/{forEach,unsafeRange,upToKey,hashRead,fileWriter__Write,server__snapshot,server__runOp,
rollback,end_,server__oneShot,server__view,server__shared,answer,server__serve,server__serveSession}.lean` (`end`'s
file is `end_.lean`, its spec `«end».spec`, as `meta_.lean`), over a new defs module `SrvDefs.lean`: `opFits`, `srvSnap`
(the directory and `s.snapMu`, whose resource `snapRes` is the claim on `snap`), `srvGenCtx` (generation `g`'s
invariants and the open database's facts the laws take: `γ.ns = dbN`, `boltSyncs`, `boltIno`), `srvShare` (a reader's
share of `s`: `s.db` at `q`, `isBolt`, `srvCell` at `q / 2`), `srvMuR`/`srvMu` (`s.mu`'s guard and its reader pool at
level 0), `convS` (the server's end of a conversation), `acceptedS`. `server.defrag`, `defragdb`, `syncDir`: no text
(the reviewer asked for defrag's exact text first); what it needs is listed below. What differs from §E/§F, and why:

- **runOp** takes `opFits` beside `opOk`, and `(w = false → T = TxView.ro T.cur)` (`snapshot`'s `Tx.WriteTo` needs a
  `ro` view); its post keeps a read-only view unchanged. `levelTok 2` is lent for a snapshot's database (B10).
- **forEach/unsafeRange/upToKey** are over a bucket's data `m` (`boltBkt`, or a cursor `boltCur … (bktEnts m) pos` at
  any position); `upToKey` is stated at `last = op.Key'` so that its post is the model's `upToA m op`.
- **fileWriter.Write** forwards: whatever triple `(*os.File).Write` has on the field, `Write` has (stronger than one
  writer contract; `snapshot`'s proof builds `io.writerOk` from it and `os.File.writerStream`).
- **rollback/end** take the reader slot's level as a parameter `l` (B10: it becomes `γ.lvl`; until `BoltName.lvl` exists
  the texts claim too much and are unprovable, as the reviewer's B10 shape asks). `end` bundles the commit LP and the
  raise (its callers, `oneShot` and `serveSession`, both need the durable commit): with `commit` it takes the cell, `lpC`,
  `askedCommit tok t` and `T.cur = (runTxnA T.base t).1`, and gives `code ∈ {OK, Err}`, on `OK` a durable commit event.
- **oneShot/view/shared** take `srvShare` (the note's `srvConn`), `threadTokFrom 1` (B10: `db` at 1, a snapshot at 2), the
  tokens (`lpR`, `lpC` for `oneShot`, `∃ τc, tokCall tok τc`) and give `resultsOwn` with `txnGood → knownEv` (`ansFor`'s
  first row). `serveSession` takes the conversation after its `Begin` was answered (`convS c k [begin w] [code OK]`,
  `baseIs k B`, the transaction at `wr B`/`ro B`, `valsNE B`), `threadTokFrom 2` and a writable session's `levelTok 1`
  and `lpC`; gives `threadTokFrom 1`. `serve` takes `srvMu`, `srvSnap`, `etcdapiAddr a`, `acceptedS c a`, `threadTok`.
- **B3** (`Tx.Cursor.spec`, drafted at `f5d387f0c2`): only `hashRead`'s proof needs it.

**Open questions (found writing the texts; no Go bug, no reachable server panic):**
1. **`Commit`'s error arm loses the reader's cell.** `srvCommit.law` puts the reader's `srvCell` fraction inside the
   commit update; `Tx.Commit.spec`'s error post may hand the update back, and a commit update cannot be committed by its
   holder (its commit needs `boltStateV γ 1 S (ν+1)`). Then `serve` cannot give `s.mu` its share back (`RUnlock`).
   (Reads are fine: a returned read update is committed by the server itself, its commit giving back what it took, with
   a harmless read event.) Options: bbolt's `Tx.Commit` without its error arm under `FsNoErr` (if every error there is
   the file system's: an ask to the bbolt lead), or `srvCommit.law` restated so that the cell stays outside the update
   (a persistent pin of the phase while `s.mu` is read-held).
2. **The protocol does not carry a read's `tokCall`.** `srvRead.law` and `srvReset.law` take `tokCall tok τc`; a commit
   request has it inside `askedCommit`, but a read-only request has nothing: neither `reqP` nor `convDeposit` holds it.
   Ask (W2, `Proto.lean`): `∃ τ, tokCall k.tok τ` in `convDeposit` (persistent; the checker has it from `tokFresh`).
3. **`valsNE` of the data read.** `runOp` needs `valsNE T.cur`; the read LP (`readPost`) and the reset give `D = stEnd
   es0` but not `valsNE D`. A law `srvVals.law : srvCtx g sn ∗ logCtx ∗ srvCell sn q (.live c) ∗ evLbG g es ⊢ |NC={⊤}=>
   srvCell sn q (.live c) ∗ ⌜valsNE (stEnd es)⌝` (true: the live generation's log has `es` as a prefix, `LogWf.vals`).
4. **`opOk` bounds no length.** A `reqsOk` request may carry a key over `MaxKeySize` (`Put` fails, the server panics)
   or a created bucket's name over it (`Tx.CreateBucketIfNotExists.spec`'s premise). The checker never sends one (one-
   letter names, keys of one or two letters, values at most `maxVal`), so this is a gap of the protocol, not a bug: ask
   W2 to put `opFits` into `opOk` (its generators' specs give it), then `runOp`'s `opFits` premise goes.
5. **`fileWriter`'s errors** must meet `Tx.WriteTo`'s `http.errStrOk` (§H's question; `os`'s `*PathError`s): to check in
   `snapshot`'s proof.

**What a `server.defrag` spec needs** (not written): `s.mu` held exclusively (`isRWMutexGuard`'s `P 1`) with the
exclusive part `srvMuR` lacks today, `boltCloser c.γ` and the claim on `db.tmp` (a `Fractional` guard resource cannot
hold them as they are: a fractional token keyed to them, or a second lock-guarded part); `srvCtx`'s `lent`/`closed`
phases and their steps (`DB.Close.specC` lending the half, the rename and `syncDir` making `fileHoldsMDurC` of `D_n`
under the new name, `Open` back to `opening`/`live` with a fresh `DbCfg`); a reader-slot level for `odb` (1) and
`tmpdb`'s writer; the bbolt specs of `DB.Sync`, `Tx.Commit`/`Begin(true)` on a `NoSync` database, `Bucket.FillPercent`'s
store, and `os.Rename` over the claims (`db.tmp` to `db`); post: `code` unconstrained, the phase back at `live c'` with
the same data, `s.db` the new database. `serve`'s proof waits for it (its `reqDefrag` arm).

## W3 after B10 (2026-12-06, helper H28)

`lean` merged with B10 (`e18ff6c91c`: `BoltName.lvl`, `Open`'s caller-chosen level, reader specs at `levelTok
γ.lvl`, `Open.spec` at `ThreadBoundLe GF (2 ^ 30 - 1)`/`ReceiptBoundLe GF (2 ^ 63)`); clean, nothing broke.

- **Placeholders filled** (pre-approved, #88 7450687869, 7451779258, 7450869310): `rollback.spec` and `«end».spec`
  lose the parameter `l`, the slot is `levelTok γ.lvl` / `levelTok c.γ.lvl`; `Server.spec`'s instances are
  `Open.spec`'s. Nothing else: the other `-- B10:` markers are not pure swaps (below).
- **Proved and linked**: `rollback` (over `Tx.Rollback.spec`), `answer` (over `enc.byte1`/`u64`/`result`, `send`).
- **Not provable as stated** (texts to revise; no Go bug):
  1. `server.view`, `server.shared`, `server.oneShot`: the pre lends `threadTokFrom 1`, from which `View`/`Begin(false)`
     need `levelTok c.γ.lvl`, and nothing relates `c.γ.lvl` to 1 (`srvGenCtx`/`srvShare` carry `c.γ.ns = dbN` only).
     Same for `serveSession` (its writable `levelTok 1` as `levelTok cfg.γ.lvl`: its post `threadTokFrom 1` needs a
     read-only session's `Rollback` to give back level 1). Proposed: `c.γ.lvl = 1` beside `c.γ.ns = dbN` in `srvGenCtx`
     (and in the `opening`/`live` phases, from `Server`'s `Open` at `l = 1`); the texts then stay as written.
  2. The same functions (and `serveSession`, `threadTokFrom 2`) hand `runOp` a `levelTok 2` beside level 1, which
     `threadTokFrom 1` gives only if `2 < threadBound GF`; `ThreadGS` gives `1 < threadBound GF`, and at `threadBound
     GF = 2` level 2 does not exist (an `opSnapshot` is `opOk false`). Proposed: a premise `3 ≤ threadBound GF` (as
     `restart`'s `threadTok_lend2`), up to `Server.spec`, discharged by the top-level's choice of `T`.
  3. `server.snapshot`: (a) `Open` at `.caller` needs `nameHolds`, a mappable file (`fileHoldsM`, at most
     `boltMaxMapSize` bytes), but `Tx.WriteTo.spec`'s post bounds the image only by `boltImage` (`< 2 ^ 62`): ask bbolt
     for `bs.length ≤ boltMaxMapSize` in it (true: the pages below the high-water mark, inside the mapping, as
     `fileHoldsM`'s docstring says). (b) `Tx.WriteTo` takes `io.writerOk` (every `Write`, any chunk); no spec builds one
     over `*os.File`: `os.File.Write.wp_long`/`os.File.writerStream` need the write to end below `2 ^ 62` (`WriteAt`'s
     below `2 ^ 63`). Needed: an `os` spec of `Write` past that (an error), or `Tx.WriteTo` over a bounded writer. (c)
     open question 5 (the file's errors as `http.errStrOk`) is unchecked.
- `runOp` (callee of the above) uses `tx.Bucket`: blocked with `hashRead` on the pending `Tx.Bucket` change.

## W3c after the texts' fix (2026-12-06, helper H29)

The fixes proposed above (items 1-2) and the bounds landed as approved (#88 7454063464): `c.γ.lvl = 1` beside
`c.γ.ns = dbN` in `srvGenCtx` and in the `live`/`lent` phases' `srvRec` (not in the opening phase: `openHold`'s
update pins only `x.1.ns`; `Server` learns the level from `Open`'s post), the premise `3 ≤ threadBound GF` on `view`,
`shared`, `oneShot`, `serveSession`, `serve` and `Server`, and `ThreadBoundLe GF (2 ^ 30 - 1)`/`ReceiptBoundLe GF
(2 ^ 63)` (ledger entry of 2026-12-06).

- **Proved over their callees' specs** (no axiom, no `sorry`): `server.view` (over `DB.View`, `runOp`, `srvRead`/
  `srvRaise`/`srvVals`), `server.oneShot` (over `DB.Begin`, `runOp`, `«end»`, the same laws and `srvReset`),
  `server.shared` (over `DB.Begin`, `runOp`, `rollback`, the laws, and Perennial's `WaitGroup` through
  `sync.tokJoinL` at pending level 2). Listed in `etc/link-lean-first-etcdapi.txt`; `--skip-unproved` leaves them
  out until `server.runOp` (blocked on `Tx.Bucket`) and `«end»` are proved (`runOp`'s and `end_`'s callee lists
  there are provisional).
- Shared lemmas: `SrvTxLemmas` (`srv_aupd_frame`, Rocq's `atomic_update_wand`, absent from the Lean port;
  `readAUOf_frame`, `readAUOf_self`, `threadTokFrom_lend12`, `ResRel`, `srvValsDur`) and `SrvShared` (`dhalf`,
  `ownSlice_replicate_acc`).
- Proof facts worth knowing: `DB.View.spec` drops what `fn`'s wand captured on its error arm, so `view` frames the
  slice and level 2 into the read update (`readAUOf_frame`) and commits it itself when `View` fails
  (`readAUOf_self`); `srvReset.law` gives `evDur`, not `evLbG`, so the values' fact after a writer's reset comes from
  `srvValsDur`; `shared`'s goroutines take half of what the server still holds of the transaction and of `ops`
  (`dhalf`), the join's adder accumulating a wand back to the whole.
- **Left**: `serveSession` (not started: the recv/decode loop over `reqP`'s frames, `ansOk` of each answer,
  `commitAsked` to `askedCommit` for a committing `end`); `serve` and `Server` stop on `s.defrag`, which has no
  spec (`serve`'s `reqDefrag` arm).

## W4 design (2026-12-06, helper H19: design only, nothing built)

**No statement change is needed beyond T1.** T1 is already approved (Upamanyu, #88 7450872896) and lands with B10:
`etcdapiThreads := rwmutexMaxReaders - 1`. W4 discharges everything else from what the statement already has:
- the receipt bound, from the adequacy constants (#88 7450568060 cond. 2);
- the directory's durability, from the existing start condition (7451237260);
- the address, by a case split on `addrOk d.server`;
- `FsNoErr` and the crash premise, from `etcdapiFsSem`.

**The adequacy theorem.** `Net.robust_of_dist_crash_adequacy_fsT` (`Net/Statement/DistCrashAdequacy.lean`), over
Perennial's `goose_dist_mixed_crash_adequacy_below`. It is instantiated at:
- the ghost state `kvraftGF` (every camera through `AllG`, `NaInvG`);
- `Q := bbolt.BoltCrashDb`, with no other crash rest (`X := fun _ _ => emp`);
- `threads := etcdapiThreads`, `bound := etcdapiStepBound`, `lo := 0`;
- `addrs := if addrOk d.server then [d.server] else []`, which gives `Nodup` and `addrOk` by cases.

A machine's generation then runs at `threadBound GF = threads` and `0 ≤ receiptBound GF ≤ 2^63`.

**The transfer to the statement.** The statement is `RobustWithAssumption (Fs.EnvAssumption etcdSQ BoltCrashDb)` over
the extensions' own semantics (`kvraftExtsSemantics`). The proof is `Robust` over `etcdapiSemantics` (the file
extension at `fsSemWithS etcdSQ BoltCrashDb`). No kvraftExts version of the transfer exists yet. New module
`GooseLang/Ext/NetFs/EnvTransfer.lean` (base tier, untrusted, general in `SQ Q`, so netscw reuses it):
- `kvraftExtsWithS SQ Q`, with its `HasExt` instances (net, fs, reflect);
- the crash interpretation `(net_crash_interp, fs_crash_interpS SQ Q, reflect_crash_interp)`;
- `kvraftExts_crashStart_splitS` (the file extension's crash start and `emp`);
- `kvraftExts_initR` (`fsSemWithS`'s `initLocal` is `FsInit`, as `etcdNetExts_initR`);
- `kvraftExts_robust SQ Q`, by `RobustWithAssumption.of_filtered`. It is the three lemmas of `etcdstart/EnvTransfer.lean`'s
  `etcdNetExts_robust` at the three-extension list.

**The start** (`Hstart`, global ghost state `G`, `receiptBound ≤ 2^63`):
1. `netProto_alloc` (π), then `depSlots_alloc` (σ).
2. **The workload's ghost names** (new law `etcdapiGS_alloc`, defs tier, `Start.lean`):
   - `eg.clk := [(0,0)]` and `eg.cur := (0,0)`: one half in `clkInv`, the other in `chkStart`;
   - `eg.gens := [γE0]`, with `γE0 := []`, and `eg.dur := []`;
   - `eg.gen := (0, [], 0)`: one half in `logInv`, the other handed to the server's first start;
   - `eg.rounds := [γ0]`, an empty closed round: `ghostMapAuth γ0.iss 1 ∅`, the other names fresh;
   - `logInv` with `LogWf [] 0`.

   It yields `∃ eg, logCtx ∗ clkCtx ∗ chkStart ∗ ghostVar eg.gen ½ (0, [], 0)`.
3. **The address.** If `addrOk d.server`: `addr_set_proto` at `reqP`/`ansP` from `addrUnset d.server`, then
   `etcdapiAddr d.server` (with `depSlotsCtx`). Otherwise `⌜addrOk d.server = false⌝`. Call this `A`; it is persistent
   either way.
4. **The shares:**
   - `Ps 0 := logCtx ∗ clkCtx ∗ chkStart ∗ A`;
   - `Pc 0 L := srvGenPre d L`, defined below;
   - the first-start wand of the crashing machine captures `ghostVar eg.gen ½ (0,[],0)`.

**`srvGenPre d L`** (defs tier, `Start.lean`) is `∃ g sn R dq`, of:
- `logCtx ∗ clkCtx ∗ A ∗ srvCtx g sn ∗ srvBoot sn d.dir ∗ ownGoState ∅`, for the thread;
- `srvDead sn ∗ osSharedInv R ∗ osPathS R d.dir dq sn.dir ∗ ⌜(d.dir, sn.dir) ∈ R⌝`, kept for the crash.

The path is split by `osPathS_frac`: one fraction goes to `srvBoot`, the other is kept. `osSharedInv` is persistent.

**The first generation** (new law `srvGen0_alloc`, defs tier): from `fsStartResG L st`, the start condition and the
half of `eg.gen`, to `srvGenPre d L` at `g = 0`.
- The start condition's `d.dir ∈ roots` gives `(d.dir, j) ∈ R` with `R := st.fs.roots`; set `sn.dir := j`.
- `lookup (joinPath d.dir [c]) = none` gives `treeDur.entry j c = none` at `db`, `snap` and `db.tmp`:
  - `lookup = lookupH (treeDur, metaLog)` (`lookupH_eq`) and `FsInit`'s `metaLog = []`;
  - then `lookup_joinPath`, with `RootsOk` from `FsInit`.
- From `osShared R (treeDur, [])`:
  - `osSharedInv R`;
  - `osPathS R d.dir 1 j`, by `osPathS_root`;
  - the root's `osCallPerm`, from `osCallPerms R`;
  - `osNames j (.except []) 1`, split (`osNames_except`/`osNames_split`) into `.only [db]` (halved: `dbClaim` for
    `srvBoot` and for the phase), `.only [snap]` and `.only [db.tmp]`, the rest dropped.
- The boot phase `srvPhase j [] 0 (.boot [] h)`, with `h.cur !! db = none` and `h.ents = []`:
  - `dbNameCrash j h (· = h.cur !! db)` at `n = 0` (`osCommitLb_zero`; with no entry, `valAfter` is `cur`);
  - `openFileC h db ∅ = ⌜∅ = ∅⌝` (`openFileC_none`);
  - `δ = nCommits [] = 0`.
- Allocate `sn.cell` (`.boot [] h`, halves), `sn.dead`, and `srvCtx 0 sn`, holding `eg.gen`'s half.
- Nothing beyond the statement's start condition is used: the directory is a root, and every crash keeps it
  (`srvCrash`'s `sn'.dir = sn.dir`, the same `R`).

**The crashing machine** (`CrashBootWpGT BoltCrashDb emp threads 0 2^63`). Its program is
`etcdapi.initialize' #() ;; Server (deploymentLit d)`.
- **The WP:**
  - first `subst` the local context (`L.goose_go_local_context = lctx`), so the statement's `go.Semantics` and
    `etcdapi.Assumptions` instances apply (as `grpcdriver_robust`);
  - `ownGoState ∅` gives `isPkgInit` through the generated `wp_initialize'` (`InitLinked.lean`, as grpcdriver's
    `ownInitializing_of_empty`);
  - `wp_deploymentLit`, a new small lemma: the composite literal evaluates to `#⟨d.server, d.dir⟩`, so
    `d.Server' = d.server` and `d.Dir' = d.dir`;
  - then `Server.spec`, with these instances:
    - `ThreadBoundLe GF (2^30 - 1)`, by `ThreadBoundLe.of_eq` from `threadBound = threads` (after B10 and T1);
    - `ReceiptBoundLe GF (2^63)`, from `receiptBound ≤ bound` (after B10's R1);
    - `FsSemOk`, from `fsSemWithS_ok etcdSQ _ (noIoErr_noMapLockErr_keeps allIo allIo)`;
    - `FsNoErr`, from `fsNoErr_of allIo`, with `fsSemWithS_sat` (as `etcdFsNoErr`);
  - the main thread's `threadTok` is passed if `Server.spec` gains it, else dropped.

  `Server`'s post `True` and its `RET #()` meet `v = #()`.
- **The crash wand** gives `crashed`, `osInv L'`, `crashRest BoltCrashDb … [] false V'`, `ownGoState ∅` and `£ 1`. It
  applies `srvCrash.law` at `Q := BoltCrashDb` (its premise `Q → BoltCrashDb` is the identity), with:
  - the kept `srvDead sn`, `osSharedInv R`, path and root fact;
  - `logCtx`;
  - the `£ 1` the bridge gives each crash. `srvCrash` is its only consumer, so no keep slot is needed (unlike dist's
    `KeepB`).

  The wand gets back `srvCtx (g+1) sn'`, `srvBoot sn' d.dir`, `srvDead sn'`, `osSharedInv L' R` and the path at
  `sn'.dir = sn.dir`. Rewriting the root fact gives `srvGenPre d L'`. The returned `crashRest … Dx true V'` is
  dropped: the server is the machine's only file user.
- **The machine's first start** is `srvGen0_alloc`, from `fsStartResG` and the captured `eg.gen` half.

**The stable machine** (`DistBootWpSLT threads 0 2^63`). Its program is `etcdapi.initialize' #() ;; Check
(deploymentLit d)`.
- The start resources are unpacked by `fsStartResG_of_localStart`, and the files dropped. No `T` version of
  `distBootWpSL_of_stableBootG` exists; inline it.
- `wp_initialize'`, then `wp_deploymentLit`, then `Check.spec`, with `receiptBound ≤ 2^63` direct from the bridge's
  `receiptBound ≤ bound` (cond. 2: no premise in the statement).
- **Check's post `⌜addrOk d.Server' = false⌝` is not a problem.** The statement only needs `v = #()` (`Check`'s
  `RET #()`), so the pure fact is dropped by `wp_mono`. It says that with a valid address `Check` never returns, which
  a WP allows.

**The modules and tiers:**
- `GooseLang/Ext/NetFs/EnvTransfer.lean`: base tier, above.
- `Proof/.../etcdapi/Start.lean` (defs tier): `etcdapiGS_alloc`, `srvGenPre`, `srvGen0_alloc` and
  `wp_deploymentLit`. These are ghost and pure laws, with no linked result.
- `Proof/.../etcdapi/TopLevelFrom.lean` (defs tier, no `wp_proof`), as `etcd_safe_nocrash_of_split`:
  `bbolt_etcd_robust_of (hC : Check.spec) (hS : Server.spec) (hcr : srvCrash.law) (hI : <the wp_initialize' fact>) :
  bbolt_etcd_robust.spec`. The skeleton can be built and checked before `Check` (W2f) and `Server` (W3d) are proved.
- `Proof/.../etcdapi/TopLevelRobustness.lean` (linking): `theorem bbolt_etcd_robust := bbolt_etcd_robust_of
  wp_Check wp_Server srvCrash_law_holds wp_initialize'`, with `#print axioms`. It imports:
  - the Spec file;
  - `Link` (for `wp_Check`, `wp_Server`; the regenerated Link passes W2's `=roundWitness_law_holds` and W3's
    `srv*_law_holds` to the proofs, not W4);
  - `InitLinked`, `TopLevelFrom`, `SrvLaws`.
- (`srvCrash_law_holds` exists since H24, 2026-12-06.)
- Then the collection `etc/tcb-collections/bbolt-etcdapi.txt` (roots `bbolt_etcd_robust`), the regenerated interfaces
  and STATUS.

**Risks and gaps:**
1. **The bounds wait on B10.** Today's `Server.spec` takes `ThreadBoundLe GF (2^29)` and `ReceiptBoundLe GF (2^62)`.
   The bridge gives `threadBound = threads` and `receiptBound ≤ 2^63`, which meet neither (`2^30 > 2^29`). After B10
   and T1 they meet exactly (`2^30 - 1`, `2^63`). Write `TopLevelFrom` against the post-B10 `Server.spec`. Not a new
   statement change.
2. **The `server.defrag` axiom** (W3e/W5): while it stays a per-function axiom, it is in `bbolt_etcd_robust`'s trust
   base and the collection's baseline. It needs coordinator-E's OK of its exact text (H13's open item); W4 adds no
   other axiom.
3. **Listening in every generation**: `Server.spec` takes `etcdapiAddr` as a persistent pre in each generation. Its
   proof (W3d) must `Listen` from `addrProto`'s `lisTokInv` again after a crash; check `listen_au` returns the token
   (hraftnet's crashing nodes do it). This is not W4's, but W4 relies on it.
4. **Instance transport**: `srvCrash.law` takes `go.Semantics` at `L` and `L'`; both local contexts equal `lctx`, so
   the statement's instance transports. This is mechanical, as grpcdriver's `subst`.
5. **Checked, no risk:**
   - the start condition's `lookup` is the durable tree at start (`lookupH_eq`, `metaLog = []`), so emptiness is durable;
   - `osCommitLb 0` exists (`osCommitLb_zero`);
   - an absent `db` meets `openFileC` (`openFileC_none`);
   - `osShared`'s `R` is `st.fs.roots`, the set the statement quantifies over.

**W4a and W4b as built (2026-12-06, helper H20; proved, no axiom, no `sorry`):**
- `GooseLang/Ext/NetFs/EnvTransfer.lean` (base): `kvraftExtsWithS SQ Q`, its `HasExt` instances
  (`kvraftExtsWithS_hasNet`/`_hasFs`/`_hasReflect`), `kvraftExtsCrashInterpS SQ Q`, `kvraftInitCompatS`,
  `kvraftExts_crashStart_splitS` (`osLocalCrashStart Q ∗ emp`: `X := fun _ _ => emp`), `kvraftExts_initR`
  (the three facts `robust_of_dist_crash_adequacy_fsT`'s `HI` asks), `kvraftExts_robust` (the transfer).
  General in `SQ Q`, for netscw too. No earlier copy existed (tree, branches, netscw plan).
- `etcdapi/Start.lean` (defs): `etcdapiGS_alloc E` (at any `HeapGS`), `etcdapi_heap_irrel` (`logCtx`, `clkCtx`,
  `chkStart` at `⟨G, L⟩` equal those at `⟨G, L'⟩`, by `rfl`), `srvGen L dir g` (the design's `srvGenPre` without
  `logCtx ∗ clkCtx ∗ A ∗ ownGoState ∅`, which W4c adds: they are not the first generation's to make) and
  `srvGen0_alloc` (from `Fs.osInv ∗ Fs.osShared st.fs.roots (st.fs.treeDur, [])`, i.e. `fsStartResG` without the
  files, `FsInit st`, the start condition and `eg.gen`'s half). `wp_deploymentLit` is not done (W4c's).
- **Finding for W4c: `Hstart` has no generation, but the workload's global vocabulary needs one.** `logCtx`,
  `clkCtx`, `chkStart` (`Ghost.lean`, `Witness.lean`) are stated over `[hG : HeapGS]` though they read only its
  global part; the bridge's `Hstart` has only `G`, and `Ps 0` is an `IProp` with no `L`. Two ways: (a) in
  `Hstart`, allocate a throwaway generation (`goose_local_init` at the checker's start state, after intro'ing
  `Robust`'s premises: `kvraftExts_initR` gives its `extsInitP`), run `etcdapiGS_alloc` at `⟨G, L0⟩`, and move
  each piece to the real generation by `etcdapi_heap_irrel` (`rfl`); (b) restate `Ghost.lean`'s and `Witness.lean`'s
  heap-free definitions over `[AllG GF] [InvGS GF]` (as kvraft's `TopStart.lean` does with `kvFactsG`). (a) touches
  only W4c; (b) touches W2's files. `srvGen` takes the generation explicitly and needs neither.
- Also for W4c: the first generation needs `FsInit` of the server's start state (for `RootsOk`, `TreeWf`,
  `metaLog = []`); `Hstart`'s crashing-machine wand gives only `fsStartResG`, so intro `Robust`'s premises before
  applying the bridge (`kvraftExts_initR` gives it).

**Estimate: about 3 sessions** (2.5 to 4). W4d waits on W2f, W3d (with the defrag decision), B10 and bbolt's
`fileHoldsMDurCI_crash`.

| chunk | work | sessions |
|---|---|---|
| W4a | `NetFs/EnvTransfer.lean` | 0.5 |
| W4b | `Start.lean`: `etcdapiGS_alloc`; `srvGen0_alloc` (the claim split is the fiddly part); `wp_deploymentLit` | 1 |
| W4c | `TopLevelFrom.lean`: the adequacy instantiation, the two machines, the case split on the address, the crash wand | 1 |
| W4d | linking, collection, interfaces, STATUS | 0.5 |

## W3d: `serveSession` after the reqP conjunct (H36, 2026-12-06)

- **(C), closed**: `reqP` bounded no request's body, so a frame's header did not determine its body (a `kRange`
  whose `End` is `2^64` long parses as one with `End = []`). `reqP` and `convC` now carry `∀ r ∈ rs, (encReq r).length <
  2 ^ 63` (#88 7454989840; ledger, the W2 findings' tenth bullet).
- **(D), open**: the ninth bullet's conjunct does not close (B). `send`'s `□ ansP (frames (ans ++ [x]))` needs
  `monoListLbOwn k.anss (ans ++ [x])`, so the server raises the authority before it sends `x`. A peer that reads a
  partial frame of `x` gets `protoPrefix`'s `□ ansP ext` with `ext ⊇` what it read, so it holds a lower bound with
  `x`. `reqP` then allows the next request, the server's `recv` returns it, and the next `send` needs `ansP` of
  `frames ans ++ partial ++ frame bs`, which is false. Proposed: the Go fix `if !send(c, e.b) { rollback(tx); return }`
  (H32's (B)), or `reqP` gated on the server end's actual bytes (`sentLb cn true (frames ans)`).
- `server.defrag` is an interim axiom (W3e, #88 7454673781). `Server` needs `PathFits (d.Dir/db.tmp)` (R2) and the
  opening→live step.

## W3c: `end` proved; `oneShot`, `serveSession`, `serve` linked (H50, 2026-12-06)

- `Tx.Commit.spec` is now in the resource-to-update form (ledger 2026-12-06, coordinator-E #88 7457087572): the pre
  takes `R ∗ (R -∗ update)` and the uncommitted error arm gives back `(∃ ν, Q ν) ∨ R`. bbolt's internal
  `Tx.Commit_err.spec` already took a carrier `P ⊢ update` and returned it whole (U11i, for `Open`), so only the
  wrapper proof changed; the backend's batch commit takes `R :=` the update (`Tx.Commit.spec_upd`, private).
- `end` (`end_.lean`): `R := srvCell sn q (.live c) ∗ lpC tok ∗ askedCommit tok t`, the wand `srvCommit.law` at
  `T.base` to `T.cur`; on success `srvRaise.law` with `Commit`'s synced mark; on an error the cell comes back from
  `commitPost` or from `R`. `end.spec` unchanged (open question 1 of the "W3b–e texts" resolved).
- `etc/link-lean-first-etcdapi.txt`: `bbolt_Tx__Commit: @`, `etcdapi_end_`, and the `#~` lines of `oneShot`,
  `serveSession`, `serve` enabled; their proofs linked unchanged.

## Ask 2: the created name's durability, and opening → live (H55/H57, 2026-12-06; route A of H53's design)

**Superseded 2026-12-09** (branch `fsdir-fix/2026-12-09`; PI: no file-system promise that fsync(2) disclaims).
`Impl.lean`'s `commitCreated` is gone (a file's `Fsync` commits no name), and with it everything below that
rested on it: `γcs`, `osCommitted`, `crashRest_regionX'`/`RegionCrashedX`, `FsyncCommit.lean`'s wrapper, the
`…C` pass-through (`specCrashILARC`, `wp_RC`/`wp_PzC`, `osCreatedAtO`), `Open.spec`'s `openDur`, `dbNameCrash`'s
`X` and `dbNameCrash_created`. `Server` (Go) now calls `syncDir(d.Dir)` after a successful `bolt.Open` and
returns on its error; its proof reads `osLogLb` past `Open`'s create off the claim (`osNames_next`), and the
sync's `osCommitLb` gives the live promise (`opened_crash` over `dbNameCrash_logged`). `syncDir.spec` lost its
`PathFits` premise: an error, then `¬ PathFits dir` (defrag refutes it, `Server` returns). `srvOpened.law`
is unchanged. The text below is the design as of 2026-12-06.

- **Fs** (untrusted; `Impl.lean` unchanged): `OsGS.γcs`, `commitRes` with a committed set `C` beside the prefix bound,
  `osCommitted x` (`TreeCommit.lean`), `crashRest_regionX'`/`RegionCrashedX` (the kept clause `y < n ∨ y ∈ X`).
  The commit is minted by a WP-level wrapper, `wp_fsyncCommitW` (`GooseLang/Ext/Fs/FsyncCommit.lean`): around any
  proof of an `Fsync` call, at any mask containing `osShN`, it reads the fd and the create entry `x` (`osCreatedAt`:
  `osLogEnt x ⟨.create j b i, s⟩` with the shared invariant) before the step (`fsync_pre_acc`), and after it records
  the commit the trusted step made (`commitCreated`) at result 0 (`fsync_step_commit` over `extOp_step_invS`,
  `fsync_post_commit`). H55's premise-form wrapper (`wp_os_stepFsyncCm`, `osFsyncC_step`, `wp_osFsyncCC`) could not
  open `osSharedInv` inside `wp_osFsync_L`'s `wp_atomic` at `⊤ \ crashN N` and is gone.
- **The pass-through**: `wp_osFsync_LC` (wrapper around `wp_osFsync_L`, no copy), `syscall.Fdatasync.specCrashILARC`
  (`Spec/os/CrashStILR.lean`, proof `wp_proof_crashILARC`), bbolt's `wp_bFdatasyncC` (crash branch),
  `fdatasync.specC` (+ `wp_proofC`), `fdatasync.wp_RC`/`wp_PzC` (`Inv/SyncUses.lean`, crash branches of `wp_R`/`wp_Pz`).
- **`Open.spec`**: the success arm gains `openDur hd oc` (`ApiOpen.lean`; H53 §d's text): at `.inv`, an outcome
  `some (x, _, _)` gives `osCommitted x`; nothing otherwise. Proof: `openFileDbC.spec` gains `Xo : X → Option Nat`
  and `osCreatedAtO i (Xo x)` (`crOut_createdAt` reads it off `crOut`'s `osLogged`), the sync at `db.go:312` goes
  through `wp_RC`/`wp_PzC`, `Open.wp_proofGC`'s post carries `osCommittedO (Xo x)`. `Open.wp_proof` takes
  `fdatasync.specC` (linked). Callers: `newBackend` (two instantiations), `server.snapshot` (pattern only).
- **SrvInv**: `dbNameCrash` gains `∃ X, [∗list] x ∈ X, osCommitted x` with kept clause `xe.1 < n ∨ xe.1 ∈ X`
  (`dbName_crash` over `crashRest_regionX'`; boot promises at `X = []`). `srvOpened.law` (H53 §a's text) is proved
  (`srvOpened_law_holds`, SrvLaws); with `srvBoot_nameCrash` (the boot promise copied out before `Open`) and
  `dbNameCrash_created` (boot promise + `osCommitted x` → the live promise after the create), `Server` has what it
  needs at both outcomes. `Server` itself is not proved yet (needs R2).
- The proof now depends on `Impl.lean`'s `commitCreated` (`meta_file_fsync.go`, pending the user's review).

## `Server` proved over two gap lemmas (H70, 2026-12-07)

`Proof/.../etcdapi/Server.lean` (`Server.wp_proof`), linked (`etcdapi_Server`, `etc/link-lean-first-etcdapi.txt`;
`Link.lean` builds). Steps: `WellFormed`; `srvBoot_facts` (the boot promise and `db` naming no directory, out of
`srvCtx`); `Open` at `.inv (some ½) ½ (srvCell ½ ∘ opening)` over `srvOpenAU.law` (`srvOpenAU_hold`);
`opened_claim` (the claim and its durable promise at both outcomes) and `srvOpened.law`; the server built
(`s.dir` persisted, `keyInv` allocated with the whole call permission, `s.snapMu` over `snapRes`, `s.mu` over
`srvMuR`, proved `Fractional` in the file, its slots in a level-0 pool: `srvMu`, `srvSnap`); `Listen.specProto`;
the accept loop (`Accept.spec_addrOk` with `accept_rdl_au`), each connection forked to `serve` on its `go`
statement's token (`wp_fork_tok_body`). R4-A's `boltWr γ 1 false` is one more conjunct of `openGot`'s destructuring
and of `hOpened`'s frame.

Two facts no spec or law gives, isolated as `sorry` lemmas (the only ones):
- `gap_dirRoot`: the directory is a root of `R`. `srvMuR … 1` holds the path at `own 1` and `snapRes` another
  `own qd`; with components (`osSpine`) they cannot coexist, so `srvBoot` must say `dir` is a root. Proposed:
  `srvBoot` gains `⌜(dir, sn.dir) ∈ R⌝` (`srvGen0_alloc` and `srvCrash_law_holds` both have it).
- `gap_tmpFits`: `PathFits (d.Dir/db.tmp)` (`srvMu`'s conjunct, defrag's R2). Proposed: `Server.spec` takes it
  as a pure premise, discharged at the top level from the deployment's directory.
  (Both resolved 2026-12-07: `gap_dirRoot` by `srvBoot`'s root conjunct; `gap_tmpFits` by #88 option (e), change 3:
  `srvMu` no longer carries it, `server.defrag` takes it from `bolt.Open(db.tmp)`'s `openFits`. `Server` has no
  `sorry`.)
