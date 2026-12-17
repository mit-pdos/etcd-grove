# #94 `dyn`: returned errors and returned values (dyn helper "err", 2026-12-15)

Scope: the eight axioms of the dyn lead's "err" batch (`/shared/tmp/ps2/dyn/PROPOSAL.md`, appendix; E's design
7746664961, producer-pins-type 7742502006). Branch `p2-pindyn-err/2026-12-15`, off `lean` `88807eec88b`.
Measured with the type-fact gate (`etc/PinCheck.lean` of `p2-pingate2`, uncommitted, run on the eight axioms'
modules after targeted builds: "before" = `lean`, "after" = this branch). Ledger entry: the dyn lead merges
`/shared/tmp/ps2/dyn/err/ledger.md`.

## Changed

**`fmt.ErrorfStrs.wp_proof`** (G2, `.Error` via `errOk err`, `err : GoInterfaceOk`). The post gains
`⌜err.ty = ptr errors.errorString.ty ∨ err.ty = ptr fmt.wrapError.ty ∨ err.ty = ptr fmt.wrapErrors.ty⌝`.
Go (go1.27.3 `src/fmt/errors.go`): `errors.New(format)` when nothing is formatted (`:31`), `errors.New(s)`
without `%w` (`:46`), `&wrapError{}` with one `%w` (`:48-50`), `&wrapErrors{}` with several (`:64`);
`errors.New` is `&errorString{text}` (`src/errors/errors.go:64-65`). All three are reachable with the
spec's arguments: `doPrintf` appends a `%w` directive's argument to `wrappedErrs` whatever it is
(`src/fmt/print.go:1052`, `:1147`), so `%w` of a `[]string` gives a `*wrapError` with a nil `err`. Classes:
already `fmt.Assumptions` (its `wrapError`/`wrapErrors` type assumptions and its `errors` import pin the
three `Error`s to translated bodies). Not proved instead: Perennial's `fmt.Errorf.spec_bytes` covers lent
`[]string`s but needs `fmtDirectives` to parse the format (and a `FileMode` under a method verb needs its
`String()` spec, `Spec/io/fs/FileMode__String.lean`), while this axiom admits any format; proving it means
restricting its precondition to parsed formats (a spec change for its eight callers): left as a follow-up. Callers unchanged (all destructure `⟨-, -, -⟩`).

**`bcrypt.GenerateFromPassword.wp_proof`** (G2, `.Error`, `ei : GoInterfaceOk`). The error branch's
`IsPointerError ei` becomes `IsPointerError ei ∧ ei.ty = ptr errors.errorString.ty` (bcrypt v0.57.0
`bcrypt.go:87,97`: `ErrPasswordTooLong = errors.New(...)`); the other alternative, `ei.ty =
InvalidCostError.ty` (`:301`), was already there. The axiom takes `[golang_org.x.crypto.bcrypt.Assumptions]`
(its `errors` import pins `*errorString.Error`). Left: `InvalidCostError.Error` is names-only
(`dyn-typed`), and `bcrypt.GenerateFromPassword` itself: N8 owns bcrypt's toml/TrustedCode. Caller:
`EtcdServer__UserAdd.lean` (two `rcases hk with ⟨hp, -⟩ | …`).

**`io.MultiReader.wp_proof`** (G1, `.Read` and the errors of its `Read`). The post's binder
`(mr : GoInterface), RET #mr` becomes `(l : Loc), RET #(interface.mkOk (ptr io.multiReader.ty) #l)`
(go1.27.3 `src/io/multi.go:73-77`, `return &multiReader{r}`). Already takes `io.Assumptions`, which pin
`(*multiReader).Read` to Perennial's translated body. Not proved instead: `MultiReader` and `multiReader.Read`
are translated, but the stream contract over them (`streamReads`, the flattening of a nested `*multiReader`
`rc` that `Read` does by reading its `readers` field) is a proof of its own: left as a follow-up. Caller:
`rafthttp/createSnapBody.lean` (`cases Hmri` for `subst Hmri`). Left: `.Error .Is .Unwrap` of `Read`'s errors
(`http.errStrOk`, below).

**`storage.NewBackendQuota.wp_proof`** (G1, `.Available .Cost`). The post `apply.isQuota q` becomes
`∃ l, (⌜q = mkOk (ptr passthroughQuota.ty) #l⌝ ∗ isQuota (mkOk (ptr passthroughQuota.ty) #l)) ∨ (⌜q = mkOk
(ptr BackendQuota.ty) #l⌝ ∗ isQuota (mkOk (ptr BackendQuota.ty) #l))` (etcd `server/storage/quota.go:86`,
`&passthroughQuota{}` for a negative quota; `:102`, `:123`, `&BackendQuota{...}`). Already takes
`storage.Assumptions`; the four methods are translated (`storage.toml`). Not proved instead: the function is
translated and its callees' specs exist, but `isQuota`'s `Available` answers `true` only by the opaque
workload premise `apply.backendUnderQuota` (#89 rung 1), so no proof can give it. Callers:
`apply/newQuotaApplierV3.lean`, `v3rpc/newBackendQuota.lean` (`isQuota q` recovered from the disjunction).
Left: `.Error` (a `dyn-cb` row in `isPkgInit`'s rpctypes facts, the Dp class: not this batch).

## Unchanged, with the reason

**`transport.NewTimeoutTransport.wp_proof`**: the returned round tripper is already pinned
(`interface.mkOk (ptr http.Transport.ty) #tr`; etcd `client/pkg/transport/timeout_transport.go:27`); the gate
types it (`dyn-typed *net/http.Transport.RoundTrip`). What is left is `(*Transport).RoundTrip` being
names-only in net/http, whose toml/TrustedCode N2b owns: once it is pinned (an opaque `RoundTrip.impl`), the
axiom takes `[net.http.Assumptions]`. The `.Error .Is .Unwrap` rows are `RoundTrip`'s errors under
`http.errStrOk`: net/http's errors, E's (a) list.

**`io.Pipe.wp_proof`**: both ends are already pinned (`mkOk (ptr PipeWriter.ty) #pw`, `mkOk (ptr
PipeReader.ty) #pr`); `(*PipeWriter).Write` and `(*PipeReader).Close` are names-only in Perennial's `io`
(`io.toml` translates neither): a Perennial stdlib item, not this batch. Its `Write` error is always
`ErrClosedPipe` under the spec's contract (go1.27.3 `src/io/pipe.go:76-92`, `:117-123`: `writeCloseError`
returns the reader's close error, which `closeRead` sets to `ErrClosedPipe` for `Close`'s nil, `:67-70`; and
the reader end is closed only through `rcCloseOk`, i.e. `Close`), one `*errors.errorString` value, but it is
not pinnable through the gate (finding 1).

**`proto.MarshalIRR.wp_proof`, `leasehttp.RenewHTTP.wp_proof`**: findings 1-3. `RenewHTTP` returns, besides
its own `errors.New`/`fmt.Errorf` errors and protobuf's, `Client.Do`'s errors (etcd
`server/lease/leasehttp/http.go:192-195`), which wrap `(*http.Transport).RoundTrip`'s: net/http's error set,
not finite in translated types (E's (a) list).

## Findings (rows that cannot be fixed by a type pin, and why)

1. **Type facts on a `GoInterface` binder are not used.** The gate recognizes `x.ty = T`, `x = interface.mk T
   v` and `GoInterface.ok x = interface.mkOk T v` about the `GoInterfaceOk` receiver `x`. Most returned errors
   are bound as `err : GoInterface` and handed to predicates that destructure it with their own binder
   (`http.errStrOk`: `∃ ei, ⌜e = .ok ei⌝ ∗ … methods ei.ty`; `fmtErrorOkOrNil`: a `match`; `applyErrIs`,
   `errKeyMsg`, `srvErrOk`, `errMsgOk`). A sibling fact `err = interface.mkOk T v` is about another binder, so
   it never reaches `ei`. What works is substituting the literal into the predicate (`errStrOk (mkOk T #l)`),
   which needs the post to name the value's type in each case (as done here for `NewBackendQuota`), and is
   impossible where the predicate is shared and generic over the error (`io.writerOk`'s `Write` error,
   `streamReaderOk`'s `Read` error). A gate rule "a fact `e = interface.mkOk T v` (or `e = GoInterface.ok ⟨T,
   v⟩`) on a `GoInterface` binder `e` is substituted into `e`'s scope" would let `io.Pipe` (`ErrClosedPipe`)
   and the errors with a finite set be pinned by a sibling fact. Gate design, for the gate agent / E.
2. **Error trees (`errorWalkTree`) quantify over nodes through an existential `S`.** `.Is`/`.Unwrap` (and the
   tree nodes' `.Error`) rows via `errors.errorWalkNode` come from `□ ∀ ii, ⌜S (.ok ii)⌝ -∗ errorWalkNode … ii`
   with `S` existentially bound (`applyErrIs`, `errTreeOk`). Pinning the root's type says nothing of the other
   nodes, and the gate cannot see `S`. Also, `errorWalkNode` guards each method by `if methodSet ii.ty !! m =
   some sig`, which the gate does not decide even when the type is fixed (`MarshalIRR`'s `dyn-typed
   *errors.errorString.Unwrap names-only`: `errorString` has no `Unwrap`, the branch is dead). Only a
   witness (or a gate rule for `errorWalkTree` with a type fact on `S`) clears these rows.
3. **`proto.MarshalIRR`: protobuf's error types are not translated.** The two errors (`proto.marshalErrIs`) are
   `errInvalidUTF8{}` (`internal/impl/codec_field.go:17-21`, type translated, methods names-only:
   `internal/impl.toml`) and `&prefixError{}` (`internal/errors/errors.go:20-24`, a package not translated
   at all; the post says only `∃ t l, err = mkOk (ptr t) #l ∧ t ≠ errorString`); each `Unwrap`s to
   `errors.Error` (`errors.go:16,40-42`, an `*errors.errorString`). Pinning needs protobuf's
   `internal/errors` translated (its `prefixError`, `Error`) and `errInvalidUTF8`'s three methods, then
   finding 1/2 for the rows through `applyErrIs`. Small, independent: `MarshalIRR` could take
   `[errors.Assumptions]` to pin its `dyn-typed *errors.errorString.Error` (translated, unpinned), but its
   `dyn .Error` line stays (other occurrences), so not done.

## Gate before/after (the eight axioms; `concl` findings not pinned)

Measured (`/shared/tmp/ps2/dyn/err/base.log` before, `build1.log` after):
- cleared: `fmt.ErrorfStrs .Error`; `io.MultiReader .Read`; `storage.NewBackendQuota .Available`, `.Cost`;
- typed but not cleared: `bcrypt.GenerateFromPassword .Error` (`*errorString` now pinned; the
  `InvalidCostError.Error` alternative is names-only, N8);
- unchanged: `MarshalIRR`, `RenewHTTP`, `NewTimeoutTransport`, `Pipe`, and the `.Error/.Is/.Unwrap` of
  `MultiReader`'s `Read` errors, and `NewBackendQuota .Error` (Dp, `isPkgInit`): the findings above.

Targeted build of every changed module and the callers of the changed specs (17 targets, the `apply` and
`wal` Links included): green. Not built here: the `etcdserver` and `v3rpc` Links (their statements are
unchanged; `bcrypt.wp_GenerateFromPassword` finds `bcrypt.Assumptions` through `etcdserver.Assumptions`'
`import_bcrypt_Assumption`), left to the full build.
