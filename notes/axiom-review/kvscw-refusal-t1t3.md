# Independent review: kvscw refusal specs (kvscw-srv/2026-12-05 @ 10f1f4bbb7)

Base of the diff: `git merge-base HEAD origin/lean` = `8e485f2dd4`. Go checked against the fork at
kvscw-srv's pin `d60ae0595` (`.lake/go-src/etcd`, and the module cache copy
`server/v3@...-d60ae05955c4`). Where it matters, I also checked the pin that `origin/lean` and `kvscw-proof` use,
`a86c6b486` (`/root/go/pkg/mod/github.com/upamanyus/etcd/server/v3@v3.0.0-20261205215301-a86c6b48653c`).
protobuf-go is v1.36.12 (`/root/go/pkg/mod/google.golang.org/protobuf@v1.36.12`). Read-only: nothing was
built or edited.

**Verdict.** Every target is **true of the Go code**, and I found no Go bug. Target 3 is the only one that needs a
revision, and that is a preference matter (scope and premises), not soundness. Targets 1, 2 and 4 need only small
fixes to docstrings or margins. Target 5 is true, and its Go test covers the claim apart from a few gaps.

Ranking by need of revision: **3** > **2** > **1** ≈ **4** > **5**.

---

## Target 3: `txnRefusal`, `etcdTxnSpecV`/`txnStOkV`, `etcdMaxTxnOps`, `txn.Commit.spec`'s pre

### Good
- `txnRefusal t` is `v3rpc.txnAllCheck etcdMaxTxnOps t.cmps (map txnReqOp …)`, and `txnAllCheck` rests on **proved**
  specs of the Go checks: `checkTxnRequest.spec` → `txnCheck`, `checkIntervals.spec` → `ivCheck`, and
  `kvServer.Txn.spec` matching on `txnAllCheck`. I found no axiom or `sorry` in those proof files. So the refusal is
  the code's own check, not a restatement of it.
- **Order and content match `key.go`** (fork d60ae0595):
  - `kvServer.Txn` (`key.go:110-131`) runs `checkTxnRequest` first, then `checkIntervals(Success)`, then
    `checkIntervals(Failure)`. `txnAllCheck` (`InvKV.lean:81`) has the same order. The last two fail only with
    `ErrGRPCDuplicateKey`, so the order between them does not show.
  - `checkTxnRequest` (`key.go:191-223`) does the following, and `opCheck` (`Defs.lean:171`) follows it exactly:
    - too-many-ops at `opc = max(|Compare|,|Success|,|Failure|) > n`;
    - then the empty keys of the comparisons;
    - then `Success`, then `Failure`, each operation checked at `n - opc` (`checkRequestOp`, `key.go:325-339`);
    - for a range, `checkRangeRequest`: empty key, then sort order, then sort target;
    - for a put, `checkPutRequest`: empty key, then value-provided, then lease-provided;
    - an empty operation gets `ErrGRPCKeyNotFound`.
- **The client's operations never reach the margin.** `txnAllCheck_refusal` shows the check of the decoded request
  is `txnRefusal t`, or a put's value-provided or lease-provided error, which the builder never sends. Neither of
  those is in `kvRefusalDescs`. `txnRefusal_ne_keyNotFound` shows the check never answers key-not-found, because
  the builder sends no empty operation. That is the reason the key-not-found arm can be the apply's alone.
- **The apply refusal is right.** `txnRefusedAt` is `¬readonly ∧ ¬PathsIgnOk σ.kvs (taken branch)`:
  - Go's `checkTxn` (`txn.go:201-228`) walks the taken branch, with every nested path computed up front at the read
    view (`compareToPath`). It checks each put against that same view (`checkAndGetPrevKV`, `put.go:89-101`).
  - This is the only producer of `errors.ErrKeyNotFound` (grep: `put.go:98`). `togRPCError` maps it by identity
    (`util.go:61`), and `checkTxn` returns it unwrapped.
  - The writing arm requires `txnPlain` (lease `0`, gets at revision `0`). So `checkLease` and `checkRange` cannot
    fail first, and `kvOpStep` (`KVModelDefs.lean:1118-1122`) leaves `σ` exactly when the transaction is refused.
- **The read-only path cannot hit key-not-found.** Go's `IsTxnReadonly` is "every top-level operation is a range",
  which is `txn.txnReadonly`. A read-only transaction has no put, so `txnRefusedAt` correctly needs `readonly = false`.
- **The arms have the right shape.** The `some e` arm takes no update and gives `Ψe e.desc`. The `none` arm offers
  the reply and the key-not-found refusal as alternatives (`∧`), as `etcdRangeSpecV` does. This is a case split on
  the input, not a disjunction of specs.
- **128 is right.** `examples/etcd/dist/server/server.go:124` sets `MaxTxnOps: 128`, and `limits_test.go` ties it to
  `txnwork.MaxTxnOps`. `etcdstart/common.go:105` and `auth.go:37` also use 128. etcd's default is
  `embed.DefaultMaxTxnOps = uint(128)` (`server/embed/config.go:62`). `memberUpL`/`memberUpLK`'s
  `cfg.MaxTxnOps' = W64 128` (`MemberLessor.lean:102,120,224`) is the value `serverConfig` builds, and
  `kvServer.maxTxnOps = s.Cfg.MaxTxnOps` (`key.go:45`).

### Findings
1. **(Preference: do not overspecialize; "a configuration premise no stricter than the code"; "one spec per
   function". Medium.)**
   - **Evidence.** `etcdMaxTxnOps = 128` is baked into `txnRefusal`, so it is baked into the view spec
     `etcdTxnSpecV` and into `isKv`/`kvRegsV`.
   - **Effect.** A cluster run at any other `--max-txn-ops` cannot supply `isKv`. The client's
     `txn.Commit.spec` then silently speaks only of 128-op servers, though nothing in `kv.go` depends on that value.
   - **Callers affected:** every `isKv` producer (the in-process members' `kvRegsV_of_regsAt`, `Serve_dist`'s claim)
     and every `txn.Commit.spec` consumer (callTxn, k8s etcd3, authwork).
   - **Restatement.** Make the budget part of the KV's names, as the retention already is: a field
     `γk.maxTxnOps : Int`, and `txnRefusal (n : Int) t := v3rpc.txnAllCheck n …`. `etcdTxnSpecV γk` and
     `txn.Commit.spec` use `γk.maxTxnOps`. The member's `memberUpL` gives `sint.Z cfg.MaxTxnOps' = γk.maxTxnOps`
     instead of `= W64 128`. `etcdMaxTxnOps` becomes the examples' value of that field (with
     `sint_etcdMaxTxnOps` kept). This also states that all members agree, which the code needs: each member checks
     against its own `Cfg`.
2. **(Preference: no unneeded premise. Medium, after the merge with lean.)**
   - **Evidence.** `txnNestOk` (in `txn.Commit.spec`'s pre on kvscw-proof `c75853b5a5`, and in `etcdTxnSpecV`) is
     `OpsNoCut ∧ txnSibSafeL`. Each conjunct sidesteps a bug that the pin `lean` now carries a fix for (`ca237a842f`,
     fork `a86c6b486`):
     - `b05777695`: `rangeLimit` reads a sort-`NONE`, non-key-target range whole, so `cutEarly` no longer happens;
     - `a86c6b486`: `checkIntervals`' reverse loop over `nestedIntervals` (diffed above). It refuses with
       `ErrGRPCDuplicateKey` exactly the sibling case that `txnSibSafeL` excludes.
   - **Effect.** Once kvscw merges lean, `txnRefusal t = none` (whose `ivCheck` gains `revOk`, `origin/lean`'s
     `Defs.lean`) implies the sibling part. The cut-early part is then no longer a property of the code.
   - **Caller affected.** Every caller of `txn.Commit.spec` that builds nested transactions carries both premises
     for nothing.
   - **Restatement.** After the merge: `⌜txnDepthOk t ∧ (txnRefusal t = none → (txn.txnReadonly t = true →
     txnModelIn t))⌝`, with the sibling premise proved from `revOk` and `OpsNoCut` dropped. The ledger already
     lists this as stage 2. Make sure the T3 text does not land as the "final" one without that note.
     (`TxnRefusal.lean`'s `ivFinish_eq`/`ivNest_eq` will need `revOk` cases on merge. Their statements still hold.)
3. **(Preference: size. Low.)**
   - **Evidence.** In kvscw-proof's `txn.Commit.spec`, two conjuncts depend on the handler check:
     `⌜txnDepthOk ∧ (txnRefusal = none → …)⌝` and `(⌜txnRefusal ≠ none⌝ ∨ □?dup(…))`.
   - **Restatement.** Fold them into one: `⌜txnDepthOk t⌝ ∗ (⌜txnRefusal t ≠ none⌝ ∨ (⌜txnNestOk t ∧ (ro →
     txnModelIn t)⌝ ∗ □?dup(…)))`. This mirrors `etcdTxnSpecV`'s `match`.
   - **Note on branches.** kvscw-srv HEAD still has the older pre, `⌜TxnModel.plain b.model ∧ txnModelIn …⌝`. The
     text in the brief exists only on `kvscw-proof`.
4. **(Know the margin. Low.)**
   - `txn.Commit.spec`'s error post gives `d ∈ {dupKey, tooManyOps} → txnRefusal = some e ∧ e.desc = d`, but not the
     converse ("refused by the check ⇒ the error, if it is the handler's, is `e.desc`"). Only the success arm's
     `txnRefusal = none` gives "refused ⇒ no reply".
   - It is enough for callTxn's Fail 2/3. A sentence would say the code guarantees more.
5. **(Docstring. Low.)**
   - **Evidence.** `etcdTxnSpecV`'s docstring and `txnRefusal`'s say "the handler's check refuses (`txnRefusal`) …
     answered at its error's description". The handler can also fail before the check: gRPC decoding of a request
     deeper than protobuf's limit is grpc's own error.
   - **Effect.** The spec is still true, because `Ψe e.desc` is only the caller's evidence and no description must be
     answered. But "is answered" reads as a promise.
   - **Restatement.** Say "if the handler answers, it answers `e.desc`".

## Target 2: `etcdPutSpecV`, `putStOkV`, `kv.Put.spec`'s error arm

### Good
- **`putRefusedAt` is exactly Go's refusal.** `putRefusedAt o σ = needsPrev o ∧ findKey o.key σ.kvs = none`:
  - `txn.Put` (`put.go:30-46`) runs `checkLease`, then `checkAndGetPrevKV` in the same write transaction it writes
    in. It returns `ErrKeyNotFound` iff `IgnoreValue || IgnoreLease` and the key is missing at the current revision.
  - `kvOpStep (.put o)` leaves `σ` there. The spec's `leaseID = 0` premise rules out the lease error coming first.
- **`¬ putRefusedAt o σ` in `putStOkV`** is true: an applied put found its key when it needed one.
  `putAns_stV` (`KVService.lean`) proves it from `kvs_put_applied_found`.
- **The Put handler never returns dup-key or too-many-ops.** `kvServer.Put` (`key.go:85-97`) runs only
  `checkPutRequest`. Every other error is the apply's or the proposal's, through `togRPCError` (`util.go:98-108`).
  An unmapped error passes through as `Unknown` with its `Error()`, and the branch proves those messages are not
  refusal descriptions (`errMsgUnlisted`, `propErrIs`, `marshalErrMsg`).
  So `□ ∀ d ∉ kvRefusalDescs → Ψe d` (no `Ψe` owed at dup-key or too-many-ops) is the strongest true choice. The
  key-not-found alternative given `∃σ, Q σ ∗ putRefusedAt` linearizes the refusal at the state where the update
  fired.
- **`kv.Put.spec`'s error arm is gated by `dup = false`.** The client does not retry a Put:
  `retryKVClient.Put` uses `nonRepeatable`.

### Findings
1. **(Know the margin. Low.)**
   - **Evidence.** `kv.Put.spec`'s error arm could also state `d ≠ dupKeyDesc ∧ d ≠ tooManyOpsDesc`. The
     implementation can choose that as its `Ψe`, since the view spec never gives `Ψe` at those two.
   - **Effect.** A history checker that sees one of them on a put gets nothing from the spec. This is harmless.
   - **Restatement.** Add the two exclusions, or say in the docstring that the code also excludes them.
2. **(Shape of the closest sibling. Low.)**
   - **Evidence.**
     - `kv.Do.spec` states `ctxErrIs err ∨ (⌜put ∧ dup=false ∧ err≠nil⌝ -∗ ∃ d, …)`.
     - `kv.Put.spec` states `⌜dup=false⌝ -∗ ∃ d, …` with no context disjunct.
     - The two describe the same put.
   - **Reason.** It is documented (`kv.Get` fixes the context message), but `kv.Do`'s caller cannot learn a context
     error's description. That costs a caller of `kv.Do` with a put one case split.
   - **Restatement.** Leave it, or give `kv.Do` the same `∃ d` form, putting `ctxErrIs` inside it.

## Target 1: `handlerDescs` gains the three KV refusal descriptions

### Good
- **The claim behind the list holds for the new entries.** The claim: grpc forwards the server's status unchanged
  and never makes one of these itself, so such an error is the handler's own.
  - The three messages come only from `rpctypes.ErrGRPC{KeyNotFound,DuplicateKey,TooManyOps}`
    (`api/v3rpc/rpctypes/error.go:25,28,29`).
  - Those are returned only by `key.go` (checks) and `util.go:61` (`togRPCError`).
  - No interceptor, lease, auth or watch handler produces them (grep over the server tree), and grpc-go has no such
    strings.
- **The interceptor proofs follow.** `newUnaryInterceptor`'s refusals are re-proved against the longer list
  (`newUnaryInterceptor.lean:61,129`), and `handlerDescs_head` covers the new entries.
- **No consumer loses anything.** Since the list is global over methods, each consumer only gains obligations its
  handler meets: `etcdRangeSpecV` gives `Ψe` at every description but the two read errors, and `etcdDeleteSpecV` at
  every description.

### Findings
1. **(Docstring accuracy. Low.)**
   - **Evidence.** `handlerDescs`' docstring (`InvGrpcBase.lean:170-172`) and `keyNotFoundDesc`'s (`cache/v3/Base.lean`)
     attribute key-not-found only to `togRPCError` of the apply's `ErrKeyNotFound`. `kvServer.Txn`'s check also
     returns `ErrGRPCKeyNotFound` for an empty `RequestOp` (`checkRequestOp`'s `default`, `key.go:337`).
   - **Effect.** The list's claim is unaffected, but the docstring is what a reader of `interface/` sees.
   - **Restatement.** "…`togRPCError`'s of the apply's `ErrKeyNotFound` and `checkRequestOp`'s of an empty
     operation; `kvServer.Txn`'s duplicate-key and too-many-operations checks."
2. **(Uncertain.)** This review did not trace the trust status of the grpc invoke statement that consumes
   `handlerDescs` (it is assumed, not proved, as far as I can tell). Lengthening the list strengthens that trusted
   claim. I found no counterexample, but the change should be listed among the trusted statements it strengthens
   (`watch-auth.md`: list the collections).

## Target 4: `proto.MarshalIRR.spec`'s merged error arm (axiom)

Each conjunct, checked against protobuf-go v1.36.12:

- **`err ≠ nil ∧ ¬ apply.irrUtf8Ok rq`: true.**
  - `proto.Marshal` (`proto/encode.go:105-116`) calls `MarshalOptions{}.marshal`. Its errors come from:
    - the fast path's string codecs, `errInvalidUTF8{}` (`internal/impl/codec_gen.go:5047, …`);
    - the reflective path, `errors.InvalidUTF8` (`proto/encode_gen.go:72`);
    - a size mismatch: `errors.MismatchedSizeCalculation` (`codec_field.go:170, …`, wrapped at `encode.go:198-203`),
      or message-set and invalid-kind errors that etcd's messages cannot reach.
  - `checkInitialized` finds nothing: proto3 has no required fields.
  - `irrStrings` lists every proto3 `string` field the model keeps. I checked it against `raft_internal.proto`,
    `rpc.proto` and `membership.proto`: `RaftAttributes.peer_urls` is not reachable from the IRR, KV fields are
    `bytes`, and `etcdserver.proto` is proto2 (v2 reserved).
  - `DowngradeVersionTestRequest.ver` is the one string the model does not keep. `irrUtf8Ok` requires
    `downgradeVersionTest = false`, so such a request is always `¬ irrUtf8Ok`, which only weakens the arm. Sound.
  - **Margin, pre-existing and uncertain.** The size-mismatch error needs a concurrent mutation of a shared
    sub-message's size cache during `Marshal`. The file header puts the caches outside the model. I found no etcd
    path that sizes the handler's request concurrently: the apply decodes its own copy, and the log interceptor's
    `proto.Size` runs after the handler, on the same goroutine. I did not exhaustively audit grpc stats handlers.
- **`applyErrIs err`:** unchanged.
- **`notCtxTree err`: true.**
  - `errInvalidUTF8` has `Error`, `InvalidUTF8` and `Unwrap` (to `errors.Error`, an `errors.New` pointer)
    (`codec_field.go:17-21`).
  - `*prefixError` has `Error` and `Unwrap` (to the same) (`internal/errors/errors.go:20-42`).
  - None of them has `Is`, and none equals `context.Canceled` or `DeadlineExceeded`.
- **`proto.marshalErrIs err`: true.**
  - The fast-path value is the field-less struct, and it is returned unwrapped: `encode.go:198-205` only wraps a
    `SizeMismatchError`.
  - The reflective one is a `*prefixError`, a pointer to a type other than `*errors.errorString`.
  - The second disjunct (any pointer type but `errorString`) is loose but true.
- **`errMsgP err proto.marshalErrMsg`: true.**
  - `"string field contains invalid UTF-8"` comes from `codec_field.go:19`.
  - The other form is `prefix + "field … contains invalid UTF-8"`, where `prefix` is `"proto: "` or
    `"proto: "` (`errors.go:26-38`). Both start with the bytes `"proto:"`.
  - **Uncertain, a modelling remark.** `errMsgP` is a `{{True}} Error() {{P}}` triple, and for `*prefixError` the
    method reads the heap field `e.s` and the package variable `prefix` with no resource. It is justified only
    because neither is ever written after construction or init. The same pattern is already accepted elsewhere.

**Finding (low).** The docstring could say why the arm needs both `notCtxTree` and `applyErrIs`. As written, it reads
as restating one of `applyErrIs`' alternatives; it is needed so that `togRPCError`'s pass-through branch is refuted
without a case split. That is "no conjunct whose reason you do not know", and the reason is in fact given in the
docstring of the `.spec` but not in the file header. No soundness issue.

## Target 5: `More` in `txn.responseOpIs` and `opRespRel`'s get arm

**Where it is.** The conjunct is not on kvscw-srv: `InvTxn.lean:89-92` and `KVService.lean:94-98` lack it. It is on
`kvscw-proof` (`28534a85df`), as in `more.patch`.

**True of Go.**
- `executeTxn` calls `executeRange` (`txn.go:157`).
- `rangeLimit` (`range.go:86-95`) asks mvcc for `Limit+1` when the ordering is the default and there is no revision
  filter, and for everything otherwise.
- `asembleRangeResponse` (`range.go:156-161`) sets `More` iff `Limit > 0 && len(KVs) > Limit`.

That gives the following cases (`sel` is `rangeSel s o`):

| Case | `More` | `!countOnly && srvMore o sel` |
|---|---|---|
| Count-only | false: mvcc returns no key-values (`kvstore_txn.go:84-88`) | false |
| `Limit ≤ 0` | false: a negative limit reads everything | false |
| Default order, no filters | `min(Limit+1, \|sel\|) > Limit` | `Limit < \|sel\|`, the same |
| Otherwise | the filtered `\|sel\| > Limit` | `Limit < \|sel\|`, the same |
| Sort `NONE` with a non-key target at d60ae0595 (the cut-early bug) | `min(Limit+1, \|sel\|) > Limit` | the same |

So the conjunct holds even without `¬cutEarly`.

At `Limit = 2^63-1` no `+1` is added, and `More` is false while `srvMore` would need `|sel| ≥ 2^63`. So the premise
`limit < 2^63-1` is only slack, as the post says. In a writing transaction, mvcc reads through `txnWrite`, which sees
the transaction's own earlier writes. That matches the model's intermediate state `s`.

**The Go test** (`kvscw-proof:notes/axiom-review/kvscw-txn-more-gotest/`) covers the claim. It ran 275 cases against
fork `a86c6b486`, the pin of kvscw-proof, the branch the change targets, checking the Txn's `More` against a
top-level `Range` and against the model:
- 13 option sets: key and non-key sorts, ascending and descending, `MinModRev`, `MaxCreateRev`, keys-only,
  count-only;
- limits `0, 1, 2, |sel|-1, |sel|, |sel|+1, 1024`;
- depths 1 to 3, plus a get after a put in the same transaction.

Gaps (low):
- **Writing transaction.** The depth cases are read-only transactions, so they take the `EtcdServer.Txn` read path.
  A writing transaction is exercised only at depth 1 (put, then get). The code is shared, so the risk is low; a get
  nested inside a writing transaction would close it.
- **No negative limit.**
- **No `Else` branch, and no get after a delete in the same transaction.**
- **No sort `NONE` with a non-key target.** The conjunct is stated without `¬cutEarly`, so this case is exactly
  where it claims something new.
- **Not run at kvscw-srv's pin `d60ae0595`.** It does not need to be: that pin's `rangeLimit` differs only in the
  cut-early case, and `More` agrees there.

**Principle remark.** `opRespRel` is a trusted part of `etcdTxnSpecV` (`Serve_dist`'s claim), so this strengthens a
trusted post. List it with T1–T3 among the strengthened trusted statements, as the post-more note already says.

## Go bugs
None new. The two bugs that `txnNestOk` sidesteps are already recorded and fixed in the fork:
`issues/etcd-txn-check-intervals-sibling.md` and `issues/etcd-range-sort-none-limit.md`.
