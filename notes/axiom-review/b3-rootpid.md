# The root bucket's root page in a writer's facts (review-b3-rootpid, 2026-12-05)

This is a non-author review, done with the `axiom` skill. It covers the change on branch `i88-cursor/2026-12-06`
(worktree `/shared/etcd-grove-wt/i88-cursor`, HEAD `17369e3e6d`; diff against `b8219ea933`, mainly
`550839b476`) to bbolt's writer invariant. `wrCurFacts` (`Proof/go_etcd_io/bbolt/Model/WrCur.lean:52`) gains a fifth
clause:

    (X.rootPid X.rl).toNat = X.v.root

The clause says that the root bucket's `InBucket.root` (`WX.rootPid`: `B.ib.root'` of the record at
`X.rl = txRoot tx`, from `heapOK`) is the root page of the base view. `wrCurFacts` sits inside
`wtxFrac`'s pure facts, so it is inside `boltTxDef`'s writer case and therefore inside `boltTx` and `isBackend`'s batch
side (`batchFree`, under the batch mutex of `isBackendX`). The new root `Tx.Cursor.spec` for writers
uses the clause.

I only read the worktree. I ran no Lean, and I attempted no counterexample, because no attack reached a state where
the clause is false.

## Verdict

| Axiom group | Where `boltTx` sits | Verdict |
|---|---|---|
| `bootstrap.wp_proof{One,Restart,Unserved,_dist}` | post (via `isBackend` → `batchFree`, the batch writer) | **survives** |
| `EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}.wp_proof`, `auth.NewAuthStore.wp_proof` | pre (`isBackend`, persistent; the batch mutex's invariant must be given back on each unlock) | **survives** |
| `etcd_dist.{NewPeerHandler,RequestProgress,Serve,Watch}_dist.wp_proof` | pre, same | **survives** |
| `etcd_dist.authd.*_dist.wp_proof` (15) | pre, same | **survives** |

There is no counterexample. In the real code, the clause holds at every point where a writer `boltTx`
is held outside `Commit`. The proofs establish it at the only place a writer is created and keep it at every
proved write step.

## Reasoning

### 1. In Go, nothing changes `tx.root.InBucket.root` between `Begin` and `Commit`'s spill

The source is the bbolt pin `c7bf5a9` (`.lake/go-src/bbolt`, the pin in `etc/goose.py`). These are every write of a
bucket's root page or `InBucket` pointer:

- `tx.go:56-59` (`Tx.init`): `tx.root.InBucket = &InBucket{}` holds a copy of `tx.meta.RootBucket()`. It is a fresh
  allocation, so nothing else aliases it. The proved `wx0_rootPid_root` (`Txn/WInit.lean`) matches this: from
  `Init0`, `ib.root' = W64 C.root`, and `View.ofC b C` has `root = C.root`, with `C.hwm < 2^64`.
- `bucket.go:807` (`Bucket.spill`: `b.SetRootPage(b.rootNode.pgid)`). Etcd reaches it only from `Commit`
  (`tx.go:200`), and on the root after `tx.root.rebalance()`. Every exit from `Commit` after this point closes the
  transaction: `tx.rollback()` on any error, `close` on success. `Commit`'s spec consumes `boltTx`, and etcd's
  `batchTx.commit` immediately runs `backend.begin(true)`, a fresh `beginRWTx` and so a fresh `wx0`. Both are proved
  (`backend/Link.lean:281,285`, over `bbolt.Tx.wp_Commit` and `backend.wp_begin`).
- `bucket.go:926` (`Bucket.free`: `SetRootPage(0)`). It is called only on a child: `DeleteBucket`'s
  `child := b.openBucket(v)` (`bucket.go:327`) and spill's inlineable `child` from `b.buckets` (`:761`).
  `tx.root` is never in any `buckets` map, because `openBucket` makes fresh `Bucket`s.
- `bucket.go:135-139` (`openBucket`). This only sets a new child's `InBucket`.
- `tx.go:384` (`close`): `tx.root = Bucket{tx: tx}`. This happens after the transaction ends.

The operations etcd's backend performs as a writer only change nodes and child buckets: `Put`, `Delete`,
`CreateBucket`/`CreateBucketIfNotExists` and `DeleteBucket` on the root (through `Tx.*`, `c.node().put/del`). So do the
nested-bucket operations, cursor moves, `NextSequence`/`SetSequence` (which touch the sequence field, not the root),
and `MoveBucket`. `Bucket.node(pgid, nil)` sets `b.rootNode` and never sets `b.root`. Root-node collapse in
`node.rebalance` keeps the root node's `pgid` and does not touch `b.root`, and it runs only inside `Commit`.

The root bucket is never inline. Its page is a real page (`treeOK_root`), so the inline/`free` paths do not apply to it.
A root split happens only in `node.spill` → `Bucket.spill`, which is again `Commit`. Even direct use of the root bucket
(`tx.Cursor().Bucket().Put/CreateBucket/...`, which etcd does not do) leaves the root page alone.

### 2. The model agrees

`X.v` changes only through `WX.rebase` (`Inv/WtxHeap.lean:184`). That is the mmap remap, reached only from
`Commit`'s allocations (`Spill/*`, `Tx__commitFreelist`, `DB__mmap`). It keeps `v.root`, and `BRec.unview` keeps `ib`, so
the clause is invariant under it anyway. Lean checks the preservation lemmas
(`wrCurFacts_{congr,nodeAdded,matGrow,setNode,bktOpened,delMid,dropRoot,gen,wx0}`, `Write/WrCur.lean`,
`Write/DelBktCur.lean`, `Retarget.lean`). Every proved write step that hands back `wtxFrac` has to prove the clause,
with no `sorry` or axiom added (the diff adds none). The tcb baseline has no bbolt axiom on writer
transactions, so no trusted bbolt step could carry a writer through a root-page change. `beginRWTx` is the only place
a writer `wtxFrac` is made from nothing (`DB__beginRWTx.lean:425`, `wrCurFacts_wx0`).

### 3. Per group

- **Bootstrap (post).** The writer it gives in `isBackend`'s `batchFree` is the backend's batch transaction. It was
  begun by `backend.begin` → `unsafeBegin` → `db.Begin(true)`, written to by etcd's bootstrap (schema buckets,
  puts), and possibly committed and re-begun. By §1 the Go state at return has `tx.root.root` equal to the root of the
  committed state that the current writer began on. By §2, the ghost state the real execution builds through those proved
  functions satisfies the clause. The post claims nothing that is false.
- **Pre-only (23).** These axioms assume `isBackend` (persistent). The new clause makes the batch mutex's invariant
  stronger on acquire, so the axiom assumes more. It also obliges the axiom's real code to re-establish the clause
  on each release. Etcd's code under the batch lock does only §1's root-page-preserving writes plus
  `unsafeCommit` (`Commit`, then a fresh `begin`, before the unlock), so it always does. None of these axioms gives a
  writer `boltTx` that the real code did not obtain this way.
- **Cross-world check** (LESSONS 2026-11-17). Not applicable. The clause is a pure fact about the existential `X`, tied to
  the transaction's ghost variable `r.n.v`, not an entailment from bare persistent cells to an opaque function of a
  pointer.

## Docstring nits

1. The `wrCurFacts` docstring says "(no operation before `Commit`'s spill moves it)". This is correct, but it could
   cite the evidence: `SetRootPage` is written only at `bucket.go:807` (spill) and `:926` (`free`, on children only),
   and `InBucket` is assigned only in `openBucket` (children) and `Tx.init`.
2. `wx0_rootPid_root` ends in `try simp [wx0, View.ofC]`. A `try` that may do nothing hides whether the goal was
   already closed by `rw`. Either drop it or make it a plain `simp`/`rfl`.
3. The `boltCurRootDef` docstring: "the root is never inline: its page field is nil" is said for the reader case. The writer
   case relies on the same fact (`wInlOwn v v.root ipg els` with a non-inline root). One clause covering both would
   read better.
