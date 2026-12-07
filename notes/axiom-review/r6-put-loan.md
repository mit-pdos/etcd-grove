# REV6: non-author review of R6's definition moves under axioms (bbolt's `Put` loan ledger)

Branch `i88b-r6/2026-12-07`, head e7528fda1c, worktree /shared/etcd-grove-wt/i88b-r6. R6's own change only:
`git log i88b-r4a/2026-12-07..HEAD`, diff `git diff i88b-r4a/2026-12-07...HEAD`. R4-A's change, which this branch
contains, has its own review (`r4a-writer-right.md`, on the R4-A branch) and is not redone here. The axiom list is
the land-time `nomention` (/shared/tmp/zeldovich-proving-3/i88b/review6/nomention-r6.txt). 27 axioms reach
`bbolt.boltTx`. None reaches `bbolt.Bucket.Put.spec`, `bbolt.putLoan` or `bbolt.txBytes`. This was a read-only
review: no build was run. Go line numbers are from the pinned sources (`.lake/go-src/{bbolt,etcd.proph}`).

## Overall verdict: SURVIVES. No axiom becomes false or vacuous.

R6 adds `sorry` or `axiom` nowhere (`git diff ... -- '*.lean'` adds neither).

- **Group A** (all 27: `EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}`, `auth.NewAuthStore`,
  `bootstrap.{wp_proofOne,wp_proofRestart,wp_proofUnserved,wp_proof_dist}`, the 19 `etcd_dist.*`).
  - They reach `boltTx` the same way they reach R4-A's names: `isBackend`'s batch lock → `batchFree`/`batchPhys`
    (`InvBackend.lean:1447,1377`) and `btW` (`InvBatch.lean:43`) → `backend.ownWTx`/`ownWTxG` →
    `txLive tx γ 1 (wView D S G)` → `onFs (bbolt.boltTx …)` (`InvBbolt.lean:364,379`). They also reach it through
    the read side's `txLive … (TxView.ro D)` (`InvBackend.lean:1084,1245`, `ReadSide.lean`), but R6 does not
    change the `rw = false` arm of `boltTxDef` (`Inv/Tx.lean:462-467`).
  - **Meaning: same, up to a ghost conjunct.** The `rw` arm of `boltTx` now also asserts the writer's loan
    ledger. Every state the old `boltTx` described can carry one, built from resources the old definition
    already required (§2).
  - Where these axioms assume `boltTx`, they get more, so they claim less.
  - Where they produce it, the ledger is always available, and the claim is true of etcd's real backend (§3).
- **Group A′** (side note, outside `nomention`'s four names). bbolt's `txsInv` entry for a done writer
  (`txEntry`, `Inv/Txs.lean:163`) now also holds `loansBack`. Axioms reach this through `isBolt`.
  - This is true of the real `Tx.close` (`tx.go:382-385` drops the nodes).
  - The proved `txs_close` establishes it, from the live `loanAuth … 1`.
  - Nothing outside bbolt can use it without a `putLoan` token. No axiom names that token.

## 1. What moved (sealed in `Spec/go_etcd_io/bbolt/Api.lean`, bodies in `Proof/go_etcd_io/bbolt/Inv/`)

- **The ledger and its auth** (`Inv/LoanDefs.lean`).
  - `loanL g q bs = ⌜loansAt g bs⌝ ∗ loanAuth g q`.
  - `loanAuth g q = ∃ L, ghostMapAuth g q L ∗ [∗map] x ∈ L, x.1 ↦*{dfScale x.2.1 q} x.2.2`. This is the auth of
    a ghost map from loan ids to (slice, share, bytes), together with every lent slice's bytes at its share
    scaled by `q`.
  - `loansAt g bs` is pure: every `Src.loan γ _` value source of the records is of ledger `g`.
- **Where the ledger sits.** It is the 12th conjunct of `wtxCore`/`wtxCoreQ` (`Inv/Ctx.lean`). It is also in
  `wtxFrac` (`Inv/Tx.lean:435`), which is what the `rw` arm of `boltTxDef` holds, as
  `loanL r.n.loan q X.t.bs`. The name `r.n.loan` is a new field of `TxNames`.
- **A new `Src`.** `Src.loan γ i` is a value source whose `srcOwn` is the persistent fragment
  `i ↪[γ]□ (s, dv, bs)` (`Inv/WtxHeap.lean`).
- **`txBytesDef` gets a third disjunct**: a slice lent to the writer. No axiom reaches `txBytes`.
- **The done arm of `txEntry`** gets `if r.rw then loansBack r.n.loan else emp`.
- **`Bucket.Put.spec`** (no axiom reaches it).
  - The value is taken as `↦*{dv}`; it was `↦*□`.
  - On the refused path the value is given back.
  - On success, the caller gets `putLoan` (half of the loan's fragment), which `putLoan_done` swaps for the bytes
    once `txDone`.
  - `txBytes_lend` is a corollary of `txBytes_acc` and `boltTx_fractional`.
- **Every `boltTx` law in `Api.lean` is still proved**, including `boltTx_fractional`, which uses the new
  `loanL_fractional`. `loanAuth_fractional` uses `ghostMapAuth_agree`, so `loansAt` and the map agree across
  splits.

## 2. Group A: the meaning of the assumed and produced `boltTx`

The axioms never unfold `boltTx`: it is `@[no_expose]`. They use it only through the backend's definitions and
bbolt's API laws. So the question is which resource states the new `boltTx` at `rw = true` denotes, compared
with the old one.

- **New ⇒ old.** Drop the conjunct. Every other part of `wtxFrac` is unchanged except one thing: the records'
  value sources may now be `Src.loan`, where they used to be `Src.own` (`↦*□`). This difference cannot be seen
  outside bbolt's sealed internals. Every client-visible law is proved from the definition.
- **Old ⇒ new** is not literally true, but no axiom needs it. A state of the old `boltTx` has only `Src.own`,
  `Src.view` or `Src.stale` sources. It satisfies the new `boltTx` with:
  - a freshly allocated ledger with the empty map (`loanAuth g q`, `[∗map]` over `∅` is `emp`);
  - `loansAt g bs`, which holds trivially, because no source is `Src.loan` (`srcAt_ne_loan`).

  This is exactly what the proved `Begin(true)` does: `wr_names_alloc` allocates `n.loan` fresh with
  `ghostMapAuth … 1 ∅` (`Txn/WInitH.lean:249-268`), `DB__beginRWTx.lean:458-467` builds `loanL` with `∅`, and
  `loansAt_wx0` (`Txn/WInit.lean:73`) supplies the pure fact. Each writer gets its own name, so two transactions'
  ledgers never alias. A reader's `loan` name (`default`) is unused, since `loanL` sits only in the `rw` arm.

Hence:

- **Assumed `boltTx`** (an axiom opening the batch lock, or a hook handed `btW`). The axiom receives a ledger it
  cannot read, because the definition is sealed and it holds no `putLoan`. Its precondition is stronger, so it
  claims less.
- **Can the assumed precondition become vacuous?** No. Every place a writer's `boltTx` is made is a proved bbolt
  operation (`Begin(true)`, `Put`, `Delete`, `CreateBucket*`, `Commit`'s rebalance and spill, `Rollback`). These
  were re-proved on this branch with the conjunct, without a new `sorry`. `loanL` is satisfiable at every
  fraction (ghost auth plus bytes). So the backend states the linking proofs pass into these axioms
  (`newBackend`, `backend.unsafeBegin`, `batchTx.unsafePut`, `batchTx.commit`, all proved) still exist.

## 3. Group A: produced `boltTx`. Is a ledger available where the axioms assert one?

- **Who produces it.** The `bootstrap*` and `_dist` posts build `isBackend`, and the `EtcdServer.*` axioms close
  the batch lock or return lock-holding states. These must establish `ownWTx`, and with it a writer `boltTx`, in
  whatever state the real backend's batch transaction is in.
- **The ledger is not always empty**, and the axioms do not need it to be. In real etcd, the batch transaction
  between commits holds the values of every `UnsafePut` since its `Begin(true)`.
  - Go: `batchTx.unsafePut` calls `bucket.Put(key, value)` (`etcd server/storage/backend/batch_tx.go:183`).
  - Go: bbolt keeps `value` by reference (`bucket.go:455`, "Supplied value must remain valid for the life of the
    transaction"; `bucket.go:498`; `node.go:139` `inode.SetValue(value)`) until `Commit`'s spill copies it into a
    page (`internal/common/inode.go:104`) or `dereference` copies it (`node.go:503-505`).
- **The backend lends only discarded shares.** `batchTx__unsafePut.lean:87` instantiates `Put.spec` at
  `dv = DFrac.discard`, from the backend's persistent `#Hv : value ↦*□ vb`. Its premise is unchanged from before
  R6.
  - Every loan in the backend's ledger is therefore `(s, discard, b)`, whose `loanBytes` at any `q` is
    `s ↦*□ b` (`dfScale .discard _ = .discard`).
  - The resources a produced ledger needs are exactly the `↦*□` that the old encoding needed as `Src.own`
    sources: persistent and duplicable, already owned by the producer's state.
  - The `putLoan` halves the backend receives are dropped (`icases Hres with ⟨%He, -, Hl⟩`), so no other holder
    exists.
- **Is the produced claim true of real etcd?** Yes, for the same reason as R4-A's: in scope, every `Begin(true)`
  on the backend's `b.db` is the batch's own (`batch_tx.go:281` `commit`, re-begin after commit). Each one starts
  from an empty ledger, which the proved `Begin` mints, and each later `Put` lends a persistent value.
  - `bootstrap.wp_proofRestart`/`Unserved` and snapshot recovery reopen through the same proved constructor.
  - After `CommitAndStop`, `batchFree`'s stopped arm holds no `ownWTx`.
- **A consumer cannot use a produced `boltTx` to derive `False`.**
  - The ledger's auth at `q` combines only with the same transaction's other fractions (`loanL_fractional`).
  - Its fragments are persistent.
  - The only exclusive pieces are the `putLoan` halves. No axiom names them, and the backend drops them.

**Verdict, Group A: survives.**

## 4. Group A′: `txEntry`'s done arm (through `isBolt`)

- **The change.** A done writer's entry in bbolt's `txsInv` now holds `loansBack r.n.loan`: the ledger's full
  auth, and for each loan either its bytes at its share or the caller's half token.
- **Establishing it.** The proved `txs_close` does so from the writer's `loanAuth … 1` (`loanAuth_back`), and
  `Tx.close_w` passes the ledger.
- **True of Go.** `Tx.close` (`tx.go:382-385`) sets `tx.root = Bucket{tx: tx}` and `tx.pages = nil`, dropping the
  nodes that referenced the values. A bucket handle kept past the close is refused (`bucket.go:468`, `b.tx.db == nil` → `ErrTxClosed`),
  and `boltBkt` without a live `boltTx` gives nothing. So bbolt no longer uses a lent value, and handing it back
  is sound.
- **Axioms that produce `isBolt`** (the bootstrap posts, "what the proved `bolt.Open` mints") produce an
  invariant whose done entries are those that proved closes deposited. The old entries are satisfiable in the new
  form with an empty `loansBack`.
- **Axioms that consume it** gain an invariant part they can open only with a `putLoan` half, which no axiom
  holds.

**Verdict: survives.** (Not among `nomention`'s names. It is listed here because the same 27 axioms reach
`isBolt`.)

## 5. Hygiene notes (no verdict impact)

- **H1.** On the backend path the ledger is pure bookkeeping, because every loan is `discard`. The loan
  machinery pays off only for `defragdb`'s owned values (`txBytes_lend`), which no axiom reaches.
- **H2.** A second `Put` of the same key leaves the first loan in the ledger until done, though the node no
  longer references it. This is conservative: the caller waits for `txDone`, which is weaker for the caller and
  sound.
