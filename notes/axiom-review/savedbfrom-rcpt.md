# `snap.Snapshotter.SaveDBFrom.wp_proof`: the saved file's time receipt

Reviewed 2026-12-06 on `lean` at `dc7f9ff181` (the axiom, its spec, `snapDirBody`/`snapFileAt`
(`Proof/.../rafthttp/Net.lean`), `backend.fileAtDurS`/`fileAtPend`, `bbolt.fileHoldsMDurS`
(`Spec/go_etcd_io/bbolt/ApiCrash.lean`), `bbolt.boltImageRcpt` (`Spec/go_etcd_io/bbolt/Api.lean`) =
`bbolt.fileRcpt` (`Proof/go_etcd_io/bbolt/Inv/FileImg.lean`)). Prompted by a reviewer's suspicion on #88;
checked independently.

## Verdict

**False** (semantically, with a Go program that panics: `examples/axiomcx/savedbrcpt`, PASS at go1.27.3,
the fork's pin `a86c6b486`, deterministic). **Lean counterexample not built** (no Lean run): the plan and
its cost are below; no step of it is known to be blocked.

## The claim that is false

On success the axiom's ghost steps put the index's file into the directory's invariant: at the link, the
pending arm `fileAtPend p D`, at the directory's sync the saved arm `fileAtDurS p D`; both are over
`fileHoldsMDurS i D`, which holds the file's bytes `bs` (`osBytes i 0 1 (bs.map durB)`, the real bytes) with
`boltImage bs D` **and `boltImageRcpt bs`**: `fileRcpt bs` = "no valid meta, or `⧖ t` with every valid
meta's txid ≤ t". A time receipt `⧖ t` says at least `t` counted steps have run (`preceipt_lt`:
`t < receiptBound GF`). The pre supplies no receipt: only the pure `∀ t, Φ (r0 ++ t) → boltImage t D`,
`□ img id D` (`img` is the client's, any family), the reader contract `streamReaderOk` and the directory
handle. `boltImage` bounds the txid only by `2^62` (`fileOK`). So for a stream that is a valid bbolt image
of txid `2^61`, the axiom manufactures `⧖ 2^61` after a few thousand steps. Under etcd's
`[ReceiptBoundLe GF (2^60)]` that is `False` in the logic; in Go it is just a file.

The gap predates (iii′): `fileAtDur`'s `fileHoldsMDur` (D6-T6, 2026-11-25) and the S5 `fileAt`'s
`fileHolds` already carried `fileRcpt`. The receipt is load-bearing downstream: `fileHoldsMDurS` →
`fileHoldsM` (the snapshot backend's `Open`, which needs the receipt to bound later txids).

Nothing in the pre excludes the stream: `isSnapshotter` is about `ss`'s fields; `streamReaderOk` is a
`Read` contract any reader meets (a `*bytes.Reader` over `X`: `Proof/bytes/Reader`, `http.readerHas`'s
third case); `img` and `Rm` are chosen by whoever calls `snapDir_init`. etcd's own caller (`snapshotHandler
.ServeHTTP`) passes `backend.readerStreams rc (fun bs => boltImage bs D)` from `netSnapBundle`, which also
carries no receipt: the server's proof gets the snapshot file's receipt from this axiom alone.

## The program (`examples/axiomcx/savedbrcpt`)

`Run(dir, img)`: `snap.New(zap.NewNop(), dir).SaveDBFrom(bytes.NewReader(img), 1)`; on `err == nil`,
`os.ReadFile` the index's path and `panic` if both meta pages' txid fields (offset `16+48` of pages 0 and 1)
are `≥ 2^60`. The test builds `img` with bbolt (one bucket, one key), sets meta 0's txid to `2^61` (even, at
slot 0: the current meta, as `CommitSt.metaOk` requires) and meta 1's to `2^61-1`, recomputes both FNV
checksums; bbolt opens it (`tx.ID() = 2305843009213693952`, the key reads back), then `Run` panics:

```
=== RUN   TestSaveDBFromBigTxid
    savedbrcpt_test.go:55: bbolt opens the image: tx.ID() = 2305843009213693952 (2^61 = 2305843009213693952), key k = "v"
    savedbrcpt_test.go:73: panic: saved file's txid is not below the receipt bound
--- PASS: TestSaveDBFromBigTxid (0.00s)
```

## The Lean proof, not built (plan)

`{{ fs resources ∗ isPkgInit }} Run dir X {{ True }}` under `[ReceiptBoundLe GF (2^60)]`, from
`SaveDBFrom.spec`:
1. directory: `os.MkdirAll` (proved spec), then `bootSnap.snapDir_carve` → `snapDirOwn` + `snapFreeAll`;
   `snapDir_init` with `img := fun _ _ => True`, `Rm i :=` a mono-counter lower bound whose auth at 0 is
   the taker's `R` (the server's `snapRmM` shape); `snap.New` is proved (`snap.New.spec`).
2. reader: `bytes.NewReader` + `streamReaderOk` with `Src r := readerAt l (X.drop |r|) ∗ ⌜r <+: X⌝`,
   `Φ := (· = X)`. **The costly step**: `boltImage X D` for the concrete `X` (pages × 4096 bytes:
   `fileOK`'s `treeOK`, `flFileOK`, FNV checksums). Cheapest route: `X :=` `initImg`
   (`Proof/go_etcd_io/bbolt/Open/InitImage.lean`, its `fileOK` facts proved) with the two metas' txids
   patched and checksums recomputed, a lemma that the patch keeps `fileOK` (the txid enters only
   `metaValid`'s checksum, `metaOk`'s parity/order clauses, `1 ≤ txid < 2^62`), and the program builds
   the same bytes. No `native_decide` (it adds an axiom).
3. `wp_apply` the axiom; on `err = nil`, `snapSaved γd 1`; `snapDir_take` → `storage.snapHeld`, unsealed by
   `import all` of `Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld` (a seal is not a soundness boundary)
   → `fileAtDurS` → `fileHoldsMDurS i D`: bytes `bs`, `boltImage bs D`, `fileRcpt bs`.
4. read: `os.OpenFileS` + `File.ReadAt` (proved specs over the file extension) return `bs`.
5. the check: from `boltImage bs D` (D ≠ ∅) a `C` with `fileImage bs C ∧ C.metaOk`; `C.txid` is the txid
   field of slot `C.txid % 2` (`isMeta`), one of the two the program read, so `≥ 2^60`; `fileRcpt_get` →
   `⧖ C.txid`; `preceipt_lt` + `ReceiptBoundLe.le` → `C.txid < 2^60`. The panic branch is dead.
Estimated: several days, dominated by step 2 and the decoding lemma (`metaOf`'s `txid'` = little-endian
bytes 64..72 of the slot) in step 5.

## Results that rest on it

Collections naming it: `etc/tcb-collections/server.txt`, `etcd-all-single-process.txt`,
`k8s-all-single-process.txt` (not re-run: `etc/tcb-report.py --roots SaveDBFrom` needs a build).

## Proposed restatement (not applied)

Make the receipt an input: add to the pre `□ (∀ t, ⌜Φ (r0 ++ t)⌝ -∗ bbolt.boltImageRcpt t)` (the stream's
complete images have their txid reached), and have the caller supply it: `netSnapBundle`'s
`readerStreams rc (fun bs => boltImage bs D)` gains the receipt, which the sender's `Tx.WriteTo` gives for
the bytes it writes (`boltImageRcpt`'s docstring). To check before adopting: whether time receipts are
shared across the machines of a distributed run (the sender's `⧖ t` valid at the receiver); if not, the
receiver needs another way to bound a received snapshot's txid (e.g. `snapFileAt` without the receipt and
the snapshot backend's `Open` taking a weaker bound), which is a statement change for the owner.

## Fix (2026-12-06, branch `i88-savedb/2026-12-06`; approved by coordinator-E, #88 7453319411)

Design: `/shared/tmp/zeldovich-coordinator/issue88/savedb/FIX.md` (option (B): nothing on the receive path bounds the
image's txid, so the receipt travels with the snapshot request); globality review
`/shared/tmp/zeldovich-coordinator/issue88/savedb/review-rcpt-global.md` (sound under five conditions, now in the
docstrings of `SaveDBFrom.spec` and `snapSReq`). Ledger entry 2026-12-06 in `notes/specs-only/ledger.md`.

**The trusted text** (`Spec/.../snap/Snapshotter__SaveDBFrom.lean`), the "T-form": one more binder `T : Nat`; the
premise `∀ t, Φ (r0 ++ t) → backend.boltImage t D` becomes `∀ t, Φ (r0 ++ t) → backend.boltImage t D ∧
backend.boltImageLe t T`; the pre gains `⧖ T`; the post is unchanged. It only narrows (the old spec implies the new:
stronger premise, stronger pre). `boltImageLe bs T` (`∀ C, fileImage bs C → C.metaOk → C.txid ≤ T`) is new sealed
vocabulary in bbolt's API, the bound `fileRcpt` already contains; `boltImageRcpt_of_le : ⧖ T ⊢ boltImageRcpt bs` (given
`boltImageLe bs T`) is a proved theorem in bbolt, not an axiom. So the axiom now passes on a receipt its caller has:
the saved bytes `t` satisfy `Φ (r0 ++ t)`, hence `boltImageLe t T`, and `⧖ T` with it is `boltImageRcpt t`.

**The counterexample dies**: `bytes.NewReader(X)` with `X`'s txid `2^61` needs `⧖ T` with `T ≥ 2^61`, which
`preceipt_lt` and `ReceiptBoundLe GF (2^60)` refute. `examples/axiomcx/savedbrcpt` is kept as regression evidence
(`go test` passes: it panics as before, which the new spec no longer contradicts).

**etcd's caller** gets `⧖ T` through proved code, `T` tied to the stream's own predicate all the way: bbolt
`boltTxLe tx γ T` (persistent: the reader's registration and view, `v.txid ≤ T`) and `boltTx_le` (a read transaction
names `T` = its txid with `⧖ T`, from `rdxC`), `Tx.WriteTo` (pre `boltTxLe`, success `boltImageLe bs T`), backend
`snapOpenLe`/`snapOpenQ_le` and `snapshot.WriteTo`, `newSnapshotReaderCloser` (`∃ T, ⧖ T ∗` the pipe's reader at
`fun bs => boltImage bs D ∧ boltImageLe bs T`), `createMergedSnapshotMessage` (`spec`, `specCaughtUp`),
`srvMerged_bundle`, `netSnapBundle`, `snapBundleTo`, `Transport.SendSnapshot`, `snapshotSender.send`, `snapSReq` (the
raft protocol's streamed-request contract: `T` in the same existential as `Φ`'s clause, with `⧖ T`), and the receiver
`snapshotHandler.ServeHTTP`, which passes `T` and `⧖ T` to `SaveDBFrom`.
