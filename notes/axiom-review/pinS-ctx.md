# #94 batch S, helper ctx: the context axioms' residual `.Value`/`.cancel`, `Tracer.Start`, `NewLoggableTxnRequest` (2026-12-16, zeldovich-proving-2)

Rows: `/shared/tmp/ps2/pinS/ctx/rows.txt` (29). Spec changes: ledger entries in
`/shared/tmp/ps2/pinS/ctx/ledger.md` (for the lead to merge into `notes/specs-only/ledger.md`).

## Where the residual occurrences sat

- **`.cancel`** (WithValue, WithCancelValCtx, WithRequireLeader, withVersion, Tracer.Start, ReqContext): every post
  that states `context.isContext` reaches Perennial's `context.childCancelSpec` (`Perennial/Proof/context/Base.lean`)
  through `isContextDef` -> the `Value` continuation -> `isCancelCtxAny` -> `isCancelCtxOf` -> `cancelCtxLockInv`
  (a `sync.isMutex` lock invariant, which the gate does not treat as two-way) -> `childrenInv` -> `childCancelSpec`,
  whose `.ok ki` case claims `methods ki.ty "cancel"` for a child of no fixed type.
- **`.Value`** (WithValue, WithCancelValCtx, WithRequireLeader, withVersion, WithTimeout_weak): the root case of
  Perennial's `ctxChain` (`Perennial/Proof/context/CtxValue.lean:76`, a root of a non-special type with its own
  `Value` spec), reached through `metadata.ctxInMD`/`outMD`/`outgoingCtxOkC`/`context.ctxValueFrom` claims about the
  new context that only pass the parent's chain on.

Neither is a hypothesis pass-through the gate can see; the honest fix is to state the new context's type and fields
(what the code builds) and derive the chain facts as theorems.

## Per axiom

| axiom | class | rows | outcome | Go evidence |
|---|---|---|---|---|
| `v3rpc.wp_WithTimeout_weak` | trust-boundary axiom | `.Value` | post restated: the child is a `*timerCtx` or `*cancelCtx` whose parent field `↦□ parent` (ty facts, a disjunction); `ctxValueFrom` is the theorem `v3rpc.withTimeoutWeak_valueFrom`; caller `EtcdServer__LeaseRenew` applies it. Row should clear. | go1.27.3 `context.go:637-657`, `:278-279`, `:477` |
| `context.WithValue.wp_proof` | was an axiom, now a **theorem** from `context.WithValue.wp_core` | `.Value`, `.cancel` | `wp_core`'s post states `c' = *valueCtx q` and its three fields in place of the metadata transfer; `wp_proof` derives it (`metadata.ctxInMD_valueCtx`, `WithValue.key_ne_mdIncoming`). `.Value` should clear; `.cancel` clears with the Perennial change. Not fully provable: `isContext`'s transfer needs `innerCancelCtx parent` (Perennial `isContext_valueCtx_of`). | `context.go:728-739` (`:738`) |
| `context.WithCancelValCtx.wp_proof` | **theorem** from `context.WithCancelValCtx.wp_core` | `.Value`, `.cancel`, dyn-cb `.Error` | `wp_core`'s post states `ctx' = *cancelCtx c`, `c.Context ↦□ *valCtx p`; the theorem derives `outMD`/`outgoingCtxOkC` (`context.valCtx_outMD` over the translated promoted `valCtx.Value`, Perennial `ctxValue_cancel`). `.Value` should clear, `.cancel` with Perennial. **Finding**: dyn-cb `.Error` (the package facts' error variables) stays: needs a witness or the facts pinned; not done. Not fully provable: `propagateCancel`'s goroutine branch is not modelled by Perennial. | `context.go:274-281`, `:477`; client/v3 `ctx.go` |
| `WithRequireLeader.implOk` | N-batch implOk | `.Value`, `.cancel`, dyn-cb `.Error` | `.cancel` clears with Perennial. **Finding** `.Value`: same route as WithCancelValCtx (state the `*cancelCtx` over the `*valCtx`/metadata context, derive via `outMD_ownKey`, `builtRawMDRaw`); not done (cost vs. one row; the dyn-cb `.Error` would remain). | client/v3 `ctx.go` |
| `withVersion.implOk` | N-batch implOk | `.Error`, `.Value`, `.cancel`, dyn-cb `.Is` | `.cancel` clears with Perennial. **Finding** `.Error`/`.Is`: `ctxErrs` passes the parent's error methods on (a pass-through the gate has no rule for); `.Value` as WithRequireLeader. | client/v3 `ctx.go` |
| `v3rpc.logUnaryRequestStats.implOk` | N-batch implOk | dyn-cb `.Error` | not changed: the file already has `implOk_witness`; the lead should check with `etc/pin-check.py -v` whether the row is already cleared (if not, the witness is not recognised and that is a gate question). | — |
| `traceutil.Tracer.Start.wp_proof` | was an axiom over any tracer; now a **theorem** from `traceutil.Tracer.Start.implOk` over the opaque `noop.Tracer.Start.impl`, **with a witness** | 12 | the spec quantifies `t : noop.Tracer` (the variable holds `interface.mk noop.Tracer.ty #t`); the facts (`traceutilInit`, `srvReqInit`'s and `watchPkgVars`' copies) carry the type, proved by the translated initializer; noop's toml translates the no-op `Span`'s six methods (bodies) and trusts `Tracer.Start`. The witness (model: return `ctx` and `Span{}`) proves `isSpan` over the translated methods. All 12 should clear (the witness clears the post's dyn claims; `Start` is the pinned key). | etcd `pkg/traceutil/trace.go:32`; otel v1.47.0 `trace/noop/noop.go:36-43`, `:54-73`, `:87-103`; `trace/context.go:13-15` |
| `NewLoggableTxnRequest.wp_proof` | was an axiom over a names-only function; now a **theorem** over the translated body, from `txnRequestStringer.String.implOk` **with a witness** | unpinned fn, `.String` | etcdserverpb's toml translates `NewLoggableTxnRequest` and trusts `txnRequestStringer.String`; `implOk` takes the stringer's `↦□` and `txnRequestIs` (String panics on a nil request); witness `λ p _, ""`. Both rows should clear. | etcd `api/etcdserverpb/raft_internal_stringer.go:81-83`, `:85-121` |
| `http.ReqContext_implOk` | — | `.cancel` | not changed (`srvReqCtxOk` already pins `*cancelCtx`); clears with the Perennial change. | — |

## The Perennial change (needs landing and a pin bump)

Perennial branch `ctx-childcancel-type` (`da2030983`, off the pin `4ff4a82b6`; local clone
`/shared/tmp/ps2/pinS/ctx/pkgs/perennial`, not pushed): `childCancelSpec`'s `.ok ki` case gains
`⌜ki.ty = ptr cancelCtx ∨ ki.ty = ptr timerCtx ∨ ki.ty = ptr afterFuncCtx⌝`. Go: `canceler` (go1.27.3
`context.go:418-421`) has the unexported `cancel`; `p.children[child]` is set only at `:502`, in `propagateCancel`,
called only from `withCancel` (`:279`), `WithDeadlineCause` (`:644`) and `AfterFunc` (`:330`). Proofs only;
`Perennial.Proof.context` and etcd-grove's `v3rpc.WrapperMd` (the one etcd-grove module unfolding the lock
invariant) build against it. Rows clearing after the bump: the six `.cancel` rows.

## NEW trusted entries (for E)

- `go_opentelemetry_io.otel.trace.noop.Tracer.Start.impl` (`TrustedCode/go_opentelemetry_io/otel/trace/noop.lean`),
  otel v1.47.0 `trace/noop/noop.go:54-73`; axiom `traceutil.Tracer.Start.implOk`, witness `..._witness`.
- `go_etcd_io.etcd.api.v3.etcdserverpb.txnRequestStringer.String.impl`
  (`TrustedCode/go_etcd_io/etcd/api/v3/etcdserverpb.lean`), etcd `api/etcdserverpb/raft_internal_stringer.go:85-121`;
  axiom `txnRequestStringer.String.implOk`, witness `..._witness`.
- New axioms that are restatements: `context.WithValue.wp_core`, `context.WithCancelValCtx.wp_core` (replacing the
  `wp_proof` axioms, posts stronger in the stated type/fields, weaker by nothing).
- Translated (not trusted): client/v3 `valCtx.Value` (promoted wrapper), noop's `Span.{End, AddEvent, RecordError,
  IsRecording, SetAttributes, SetStatus}`, etcdserverpb's `NewLoggableTxnRequest`.

`etc/axiom-tok-allow.txt`: `trunc WithValue.wp_proof` -> `wp_core`; `trunc`/`entry Tracer.Start.wp_proof` ->
`implOk`. `etc/tcb-baseline.txt` and the collections are the lead's to update.
