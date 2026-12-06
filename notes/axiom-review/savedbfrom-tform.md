# Non-author review: the SaveDBFrom receipt fix (#88, branch `i88-savedb/2026-12-06`, head `cd52e88874`)

Reviewer: non-author subagent, 2026-12-06. Read-only: no commits, no posts, no Lean run. I read the diff
`e18ff6c91c..cd52e88874`, the Go code at the etcd fork pin `a86c6b486` (module cache
`github.com/upamanyus/etcd/server/v3@v3.0.0-20261205215301-a86c6b48653c`) and go1.27.3's `io`/`net/http`,
and I ran Go tests (go1.27.3, the pin, through `examples/go.mod`'s replaces). The programs are in
`examples/axiomcx/savedbwriteto/` (`savedbwriteto.go`, `savedbwriteto_test.go`).

## Verdicts

| Axiom | Verdict |
|---|---|
| `snap.Snapshotter.SaveDBFrom.wp_proof` (restated) | **FALSE (semantically refuted, Go test panics; Lean side not built).** The receipt fix is right as far as it goes. But the axiom is false for another reason that predates the fix: `io.Copy` calls the reader's `WriteTo`, and `streamReaderOk` says nothing about it (F1). The same gap brings back the receipt hole the fix closed. |
| `etcd_dist.Serve_dist.wp_proof` | **Unaffected / OK.** `raftProto` appears only inside transport registries in `memberUpL` (`srvPeerCtl` → `srvNetMember`/`trState`). `Serve`'s own Go code (gRPC only) never sends `POST /raft/snapshot`. The only producer of `snapSReq` is the proved `snapshotSender.send`, and it does tie `⧖ T` to the bytes (Q2). |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | **OK (claim weakened).** `snapSReq` sits only on the hypothesis side of `http.handlerOk` (through `reqBody`), so a stronger `snapSReq` makes the post easier to meet. The real `/raft/snapshot` route is the proved `ServeHTTP`, which calls `SaveDBFrom`. So it inherits F1 only to the extent that the fix for F1 needs a new fact from the HTTP boundary (below). |
| `bootstrap.wp_proof_dist` | **Neutral / OK.** `bootRTOk` is `httpProtoAtG a (raftProto …)`, a registry tag in the pre. Bootstrap's Go code only sends fixed-body GETs (`/members`, `/version`), never a streamed snapshot. `resp` is unchanged. |

## Q1: Is the restated `SaveDBFrom.wp_proof` true of Go? No.

### What the fix gets right

- The new spec is implied by the old one. It adds a binder `T`, a stronger premise and `⧖ T` in the pre, and leaves
  the post unchanged (`Spec/.../snap/Snapshotter__SaveDBFrom.lean:81-94`).
- Suppose the saved bytes really are the stream's rest `t`, with `Φ (r0 ++ t)`. Then `boltImageLe t T` holds, and
  `⧖ T ∗ ⌜boltImageLe t T⌝` is exactly `fileRcpt t`'s right disjunct (`Proof/go_etcd_io/bbolt/Inv/FileImg.lean:104-106`;
  `boltImageLe` in `Spec/go_etcd_io/bbolt/Api.lean:678-679` is the same formula). `boltImageRcpt_of_le` is proved.
- The crafted-stream attack through `Read` dies. `bytes.NewReader(X)` with `Φ := (· = X)` and `X`'s txid at `2^61`
  needs `⧖ T` with `T ≥ 2^61`, and `preceipt_lt` with `ReceiptBoundLe` refutes that.
- `T` cannot be chosen out of line with the stream. The premise quantifies over every `t` with `Φ (r0 ++ t)`. The only
  way out is a vacuous `Φ`, and then the success branch is unreachable, unless the reader can reach EOF without
  `Φ`, which `streamReaderOk` forbids for `Read`.
- The other claims are unchanged from the earlier reviewed versions: durability, `snapSaved`, the kept-file
  (`ErrExist`) arm, and `n ≥ 0`. The kept-file arm's receipt is the one the invariant already holds, placed by an
  earlier save under that save's own `⧖`.

### F1 (new, refutes the axiom): `io.Copy` uses the source's `WriteTo`, not `Read`

**The Go behaviour.**
- `SaveDBFrom` copies with `n, err = io.Copy(f, r)` (`etcdserver/api/snap/db.go:47` at the pin).
- `io.Copy` → `copyBuffer` first checks `if wt, ok := src.(WriterTo); ok { return wt.WriteTo(dst) }`
  (go1.27.3 `io/io.go:410`). That check comes before `dst.(ReaderFrom)` (`:414`).

**What the axiom assumes.**
- The pre's reader contract is `http.streamReaderOk rd Src Pre Φ e` (`Proof/net/http/Boundary.lean:854-864`). It
  specifies `Read` only.
- Nothing excludes a `WriteTo` method. `streamHas` (`:904-906`) does exclude it, for exactly this reason in the
  client transport (review `http-stream-close.md`, "FW"). `SaveDBFrom`'s pre does not.

**The Go programs.** All three tests pass at the pin and go1.27.3: each function panics, deterministically.
1. `RunPanic`: `SaveDBFrom(Panicky{}, 1)`. `Panicky.Read` returns `(0, io.ErrUnexpectedEOF)`; `Panicky.WriteTo`
   panics. Go panics with `WriteTo called by SaveDBFrom`.
   - The Lean side needs no receipt and no bbolt lemma. Take `Φ := fun _ => False`, so the premise is vacuous and `D`
     is arbitrary. Take `Pre := fun _ => True`, `Src := fun _ => True`, `r0 := []`, `img := fun _ _ => True` and
     `T := 0` (`preceipt_zero : ⊢ |==> ⧖ 0`, Perennial `GooseLang/Receipts.lean:203`).
   - `streamReaderOk` for `Panicky`: `Read` returns a non-EOF error, so `err = e → Φ` needs only
     `ErrUnexpectedEOF ≠ EOF`. A `Read` that loops forever (`for {}`) would make the triple hold vacuously.
   - The directory resources come from step 1 of the existing `savedbfrom-rcpt.md` plan: `os.MkdirAll`,
     `snapDir_carve`, `snapDir_init` (`rafthttp/Net.lean:755`) and `snap.New.wp_proof`. That plan disposes of the old
     claim "a standalone counterexample needs `isSnapshotter` and `snapDirInv`, which no other spec makes"
     (`snap-stream.md:228-238`, written before `snapDir_init` existed).
   - `wp_apply` of the axiom then gives `True`, so the theorem says no panic.
2. `RunNeg`: `Neg.WriteTo` returns `(-1, nil)`. `io.Copy` passes it through, and `SaveDBFrom` returns `n = -1`,
   `err = nil`. The post claims `0 ≤ sint.Z n`, so the check `n < 0 → panic` is dead in the logic, and Go takes it.
3. `RunEmpty`: `Writer.Read` returns EOF at once (the stream `[]`, so `Φ := (· = [])`, `D := ∅`, which has
   `boltImage [] ∅` by the spec's own docstring). `Writer.WriteTo` writes arbitrary bytes `X`. The saved file is `X`,
   not the stream.
   - This brings back the receipt hole: the axiom puts the real file bytes into `fileHoldsMDurS id ∅` with
     `boltImage X ∅ ∗ boltImageRcpt X`.
   - With `X` a bbolt image of the empty database whose metas carry txid `2^61`, that is `⧖ 2^61` from
     `T := 0` (`boltImageLe [] 0` is vacuous, since no `C` has `fileImage [] C ∧ C.metaOk`).
   - The Lean side would need the `savedbrcpt` plan's steps 2 and 5. Program 1 is the cheap counterexample.

**Effect on condition C2.** In effect C2 fails: via `WriteTo`, the axiom attaches `boltImageRcpt` to bytes that
`T` does not cover.

**etcd's own caller is not hit.**
- The caller is `rafthttp/http.go:279`, `SaveDBFrom(r.Body, …)`. In go1.27.3 the server-side bodies `*http.body`,
  `*expectContinueReader` and `*maxBytesReader` have no `WriteTo`.
- The only `WriteTo` in `net/http` is `noBody.WriteTo` (`http.go:196`), which writes nothing. That matches its
  `Read` (EOF at `[]`).
- So the gap is in the axiom's generality, not in etcd's use. The axiom is still false as stated.

**Proposed restatement (not applied; a trusted statement, so the owner decides).** Give `SaveDBFrom`'s pre what
`streamHas` has:
- either `⌜∀ ri, rd = GoInterface.ok ri → methodSet ri.ty !! go!"WriteTo" = none⌝`;
- or, since `http.NoBody` has a `WriteTo`, a contract for `WriteTo` when one exists: it writes `t` with
  `Φ (r0 ++ t)` from `Src r0`, and returns `n = |t|` and a nil or `E` error.

The caller `snapshotHandler.ServeHTTP` then needs that fact about the server's request body from the HTTP boundary
(`reqBody`/`bodyStream`). That is a new trusted fact, true of go1.27.3 as listed above. Alternatively,
`ServeHTTP` reaches `SaveDBFrom` only after decoding a non-empty message, so `rd ≠ NoBody` there; it would
still need stating.

`n` also needs care. With `WriteTo` excluded, `n` is `os.File.ReadFrom`'s or `copyBuffer`'s count, which is
non-negative. With a `WriteTo` contract, that contract must give `0 ≤ n`.

## Q2: the axioms that reach `snapSReq` / `raftProto` / `boltImageLe`

**The sending side really gives `⧖ T` tied to the bytes.** Every step is proved; no axiom sits in the chain except
the generic `io.Pipe`/`io.MultiReader`/`RoundTrip` boundary axioms, which are ∀ over Φ and unaffected by Φ's new
conjunct.
1. bbolt `rdTx_le` (`Proof/go_etcd_io/bbolt/Inv/TxLe.lean:65-79`) names `T := C.txid` of the reader's committed
   state, with `⧖ C.txid` from `rdxC`, and `boltTxLeDef` (`reg`, `viewOf`, `v.txid ≤ T`). Both are persistent, and
   they are fixed at `Begin`.
2. `Tx.WriteTo` (`Proof/go_etcd_io/bbolt/Tx__WriteTo.lean:172-175`, `:450-461`) agrees its own `reg`/`viewOf` with
   `boltTxLe` (`boltTxLeDef_agree`). It proves `boltImageLe bs T` of the bytes it wrote from `fileImage_txid_le` and
   `v.txid = C.txid`. `T` is not free.
3. `snapOpenQ_le` (`backend/InvSnapshot.lean:546-560`) names `T` before the goroutine.
   `newSnapshotReaderCloser` (`Proof/.../newSnapshotReaderCloser.lean:475-506`) makes the pipe with
   `Φ_T := boltImage bs D ∧ boltImageLe bs T` and returns `∃ T, ⧖ T ∗ (… -∗ readerStreams rc Φ_T …)`.
4. `createMergedSnapshotMessage` → `srvMerged_bundle` → `netSnapBundle` → `snapBundleTo` → `Transport.SendSnapshot`
   → `snapshotSender.send`. In `send`, `snapSReq` is built with `T := Tb` and Φ = `snapPhi bs Φ_Tb`
   (`snapshotSender__send.lean:421-430`), and the same Φ goes into `http.reqSendOk`'s `.stream` and `hPost`.
5. Receiver: `snapshotHandler.ServeHTTP` (`:383`, `:390-395`) unpacks `Tb` and `⧖ Tb` from the `snapSReq` of the Φ
   that `reqBody` ties to the actual body stream, and passes them to `SaveDBFrom`.

**`Serve_dist`** (`Spec/.../etcd/dist/ServeDist.lean`). `raftProto` is reached only through `memberUpL`'s
`srvPeerCtl γn s id` (`etcdstart/Defs.lean:448`, `InvRaftHandler.lean:47-50`).
- `Serve` (`examples/lib/etcdstart/common.go:217-229`) builds `v3rpc.Server` and runs `gs.Serve`.
- None of its handlers POST `/raft/snapshot`. Lease forwarding and similar requests are fixed-body requests to
  non-streamed paths, for which `snapStreamed` is false and `sreq` is irrelevant.
- Snapshots are sent by the raft/apply goroutines `Start` launched, which use the proved chain above.
- So `Serve_dist` never has to produce `snapSReq`.
- The "mixed polarity" is real in the definitions, but no unverified Go code sits on the producing side.

**`NewPeerHandler_dist`** (post `http.handlerOk (raftHttpNet …)`, `Boundary.lean` `handlerOk`).
- `sreq` occurs only inside `reqBody` in the handler's hypotheses. A stronger `sreq` weakens the post.
- Its `/raft/snapshot` route is the proved `ServeHTTP`.
- OK, modulo F1's fix needing the server body's `WriteTo` fact.

**`bootstrap.wp_proof_dist`.**
- `bootRTOk` (`S5Interim.lean:196-200`) is a `httpProtoAtG` registration in the pre.
- Bootstrap's peer requests are fixed-body GETs, and `raftProto.resp` is unchanged.
- Neutral.

No other axiom statement mentions `boltImageLe`/`boltTxLe` (grep). The generic HTTP axioms quantify over `Proto`.

## Q3: the five receipt-globality conditions

Implementation:
- **C1 (one distributed adequacy):** relies on the earlier review's survey. Nothing in the diff composes per-machine
  adequacies. Met as far as this diff goes.
- **C2 (only counted steps mint `⧖`):** met on etcd's path. `⧖ T` comes from bbolt's `rdxC`, and `SaveDBFrom` only
  consumes it. **Violated in effect by F1**: through `WriteTo` the axiom puts `boltImageRcpt` on bytes `T` does not
  bound.
- **C3 (T tied to the same stream property): met everywhere.**
  - `snapSReq` binds `T` in the same existential as the Φ clause (`Stream.lean:594-601`). `sreq` is indexed by the
    sender's Φ, which `reqBody` ties to the body stream.
  - `netSnapBundle`, `snapBundleTo` and `createMergedSnapshotMessage`'s posts all have `∃ T, ⧖ T ∗ readerStreams rc
    (… boltImageLe bs T)`.
  - `newSnapshotReaderCloser` binds `T` outside the wand that yields `readerStreams rc Φ_T`. Its Φ is fixed at pipe
    creation with `T`.
  - Nowhere is there a free-standing `∃ T, ⧖ T` with the txid relation supplied separately.
- **C4 (persistent form):** met. `fileRcpt` is persistent (`FileImg.lean:108`), and nothing converts `⧖` into `⧗`.
- **C5 (lower bound only):** met. The receiver uses it only for `fileRcpt`, the floor of the snapshot backend's
  invariant.

Docstrings:
- All five conditions are stated in both `SaveDBFrom.spec`'s header (`Snapshotter__SaveDBFrom.lean:34-57`) and
  `snapSReq`'s docstring (`Stream.lean:570-593`).
- C2's wording ("this axiom only consumes `⧖ T`") should also say that the saved bytes are the stream's. That is the
  point F1 breaks.

## Nits

- N1. `SaveDBFrom.spec`'s docstring argues "the saved bytes are the stream's rest `t`, read to its end". That is true
  only through `Read`. State the `WriteTo` assumption, or exclude `WriteTo` (F1).
- N2. `notes/axiom-review/snap-stream.md:228-238` dismissed `WriterTo` for etcd's readers only, and judged a
  standalone counterexample unreachable. That reachability argument is outdated now that `snapDir_init` and
  `snap.New.wp_proof` exist. The audit row for `SaveDBFrom` (`notes/audit.md:569`, `:665-667`) should get F1.
- N3. The diff's axiom docstring (`Proof/.../snap/Snapshotter__SaveDBFrom.lean`) says "A kept file's receipt is the
  invariant's already". Correct, but worth one more clause: the pending arm left by a crash carries the receipt of
  the save that linked it.
- N4. `Spec/go_etcd_io/bbolt/Api.lean` imports `Proof.go_etcd_io.bbolt.Inv.TxLe` (non-public `import`) for a sealed
  definition. That is consistent with how `FileHolds`/`TxSize` are imported. Check that `etc/api-check.py` and
  `etc/tier-check.py` pass (the branch says the gates are green).

## Disposition (2026-12-06, coordinator-E #88 7454061123)

- The T-form lands as is, with F1 recorded as open: the receipt route through `Read` is closed; the axiom
  stays false through `WriteTo` until F1's fix.
- F1: option (a), the `WriteTo`-free premise as `http.streamHas` has it, on its own branch `i88-savedb-f1`,
  with the server request body's fact proved from the verified `net/http` model where possible, a
  `nomention` and a fresh review of the narrowed text.
- Applied in this branch: N1 (both docstrings name the `Read`-only scope and F1), N3 (the pending arm's
  receipt), C2's wording (the saved bytes are the stream's), N2 (the audit rows). N4: the gates pass
  (`etc/api-check.py`, `etc/tier-check.py`).
