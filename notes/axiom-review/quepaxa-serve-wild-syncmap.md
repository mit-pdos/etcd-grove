# Review: `Serve`'s wildcard form and `sync.Map`'s axioms (quepaxa-plain plan §9 axioms 10-17, 2026-12-01)

**The author's self-review** (helper h40 of i76, who wrote the axioms on branch `quepaxa-qp-srv/2026-12-01`,
commits `f79b913d27`, `74b86c7dc2`). It is not the independent review the `axiom` skill asks for: one is
still needed before Upamanyu's approval. No counterexample program was built (the skill's evidence); the
attacks below were tried on paper against the statements and the pinned Go code (go1.27.3, grpc-go
v1.84.0, `models/grpc`).

## Targets

- **10 (changed): `grpc.Server.Serve.wp_proof`** (`Proof/google_golang_org/grpc/Server__Serve.lean`), text
  unchanged; its premise `grpcServeTok` (`InvGrpcRun.lean`) is now `grpcServeTokAt ∨ grpcServeTokOn`:
  `grpcServeTokAt` is the former body, verbatim; `grpcServeTokOn gs lis la Svc` = Go's server being built
  (`grpcSrvNew`), `netListenerOpenOn lis la` (the node's listener open at `la`, a valid address or a wildcard,
  `netLisOn`), `grpcSrvNodup`, `grpcRepliesBounded Svc` (no `grpcRepliesFit` branch), `grpcLisAt la Svc`
  (sealed in `InvGrpcWire.lean`: `lisProto la (grpcCliPI Svc) (grpcSrvPI Svc) ∗ depSlotsCtx`), `grpcServes`.
- **11, 12: `syncMapHtm_tp`, `syncMapHtm_ivt`** (`Proof/sync/MapDefs.lean`): a `TypedPointsto` and an
  `IntoValTypedUnderlying` of `internal/sync.HashTrieMap[any, any]`, high-priority instances.
- **13, 14: `syncMapOwn_timeless`, `syncMap_own_zero`** over the opaque `syncMapOwn m M`.
- **15-17: `sync.Map.{Load,Store,Delete}.wp_proof`** (`Spec/sync/Map__*.lean`): logically atomic over
  `syncMapOwn`, string keys `strKey k`, with `isPkgInit sync`.

## Verdict (self-review)

- **10: survives the attacks tried.** The new form adds no claim about a connection that the old form
  did not make about some address: every connection a wildcard listener accepts was dialed to an address
  it takes, and each such address serves `Svc` exactly as `grpcAddrAt` says (`grpcLisAt_addr`). It inherits
  every condition of the 2026-11-24 review of the old form (`s2-interface.md`: opaque protocols, C3's
  clause, no retry policy).
- **11, 12: Perennial's own `sorry` statements, at one instantiation.** They add nothing that Perennial
  does not already assert. Their consistency is Perennial's: 11 alone has a model (a points-to that is
  always `False` meets its three laws), but 12 needs a points-to that allocation can produce, which
  needs a model of the opaque type (`HashTrieMap.underlying`). Not checkable here.
- **13-17: survive the attacks tried.** 13-14 hold of `own := True` (`MapWitness.lean`). 15-17 have no
  in-logic model; their evidence is Go's documentation, the code, and `examples/stdlib/syncmap`.

## Claims and attacks

### 10, the wildcard form

Claims: (a) `Serve` on a listener at `la` serves, on every connection it accepts, the table `Svc`; (b) every
such connection was dialed to an address whose protocols are `Svc`'s; (c) the old form is unchanged.

- *A connection to an address that does not serve `Svc`.* Net's `Accept` on a listener at `la` returns only
  connections dialed to an `a` with `lisAccepts la a` (`Impl.lean:716`); `grpcLisAt la Svc` holds the
  `addrProto a (grpcCliPI Svc) (grpcSrvPI Svc)` of every valid such `a`. No gap.
- *Two tables for one address* (a wildcard at `:p` serving `Svc` and a specific `127.0.0.1:p` serving
  `Svc'`). `grpcLisAt` comes only from `lisUnset la` (`grpc_lis_set`), which holds the pending set and listening
  token of every address `la` takes; `grpcAddrAt a Svc'` comes from `addrUnset a` or from `lisTokInv a`, both
  of which need the same exclusive resources (or the invariant `lis_set_proto` put them in, whose protocols
  are already fixed). An address's protocol invariant is allocated once. No gap.
- *Listener and table at different strings* (a listener at `127.0.0.1:p`, the table at `0.0.0.0:p`). Both
  halves of `grpcServeTokOn` are stated at the same `la`, and `netListenerOpenOn` ties the Go value `lis` to
  the extension's listener at `la` (`lisAt`, `netLis`, `netLisOn`), as `netListenerOpen` does. No gap.
- *grpc acting on the local address.* grpc-go's and the model's `Serve` serve whatever `lis.Accept()`
  returns. They record the local address only in the handler's `peer.LocalAddr` and in channelz's listener
  name, and never dispatch on it. The Go test `examples/stdlib/grpcwild` dials three loopback addresses at
  the wildcard's port against both grpc-go and the model: each call is served by the table's handler, and
  an unregistered method gets `Unimplemented`.
- *The model's wildcard vs Linux's.* D21 (a wildcard takes every valid address with its port, on any
  machine) is the net extension's trusted semantics, reviewed with it; it is coarser than Linux, which
  makes the model's claims stronger premises, not weaker conclusions. Out of this axiom's scope.
- *The size branch.* The wildcard form has only `grpcRepliesBounded` (registered reply models below
  `grpcMsgMax`), not the workload premise `grpcRepliesFit`, so it opens no new path to grpc's
  marshalling panic (`issues/grpc-codec-alloc-before-size-check.md`).
- *Old callers.* `grpcServeTokAt` is the former body verbatim; the full build re-proves every use.
- *The axiom-tok gate.* With the second disjunct the walk of `Serve` reports one rule-7 finding it did not
  before: `∃ P : IProp` inside `isCancelCtxOf`. This is the Done proposition of the context the axiom hands
  each handler's run (`grpcRunOkMd`), part of the run contract both forms carry. It is neutral for the
  reason the client axioms' entries give (only the context's mutex and invariant hold `P`; no post
  mentions it), and is accepted as key `7:P:IPropGF` on `Serve`'s entry. No new token or resource finding.

### 11-17, `sync.Map`

Claims: (a) a zero `sync.Map` is empty; (b) `Load`/`Store`/`Delete` of a string key never panic and take
effect atomically; (c) the memory instances are Perennial's missing ones.

- *An unhashable key* (Go panics `hash of unhashable type`). The specs take `strKey k` only: a `string`.
- *A value comparison.* `Store` is `Swap` and `Delete` is `LoadAndDelete` (`internal/sync/hashtriemap.go:199,
  359`); neither compares values (only `CompareAndSwap`/`CompareAndDelete` do, and they have no spec). The Go
  test stores non-comparable values (`[]byte`, a map).
- *A nil receiver* (`(*sync.Map)(nil).Load` panics). `syncMapOwn nil M` would come only from `syncMap_own_zero`,
  which needs `typedPointsto nil (zero_val Map) 1`, whose `m` field is a points-to of the axiomatized
  instance 11: no law produces it but allocation (12's `wp_alloc_def`), which returns a fresh location.
  This relies on 11's points-to being unproducible otherwise (it is an opaque axiom constant).
- *Two owners of one map.* `syncMap_own_zero` consumes the whole points-to (fraction 1). A second
  ownership needs a second one at the same location, which `typedPointsto_agree` and exclusivity rule out.
- *Copy after first use* (`go vet`'s copylocks; Go's "must not be copied after first use"). A copy needs to
  load the struct, whose points-to `syncMap_own_zero` consumed. Not reachable through the specs.
- *HashTrieMap's internal panics* (`ran out of hash bits`): invariant violations, unreachable without
  `unsafe`, cgo, or a race on the map's memory (a full-hash collision goes to an overflow list, `expand`).
- *Non-atomicity.* The documentation states the synchronizes-before order; the test's concurrent part
  (under `-race`) checks consequences of atomicity (own keys read back as the last write; another
  goroutine's keys read only that goroutine's values). It is not a full linearizability check: a gap in the
  evidence, not a known counterexample.
- *11/12 and the generated instances.* `#print axioms` of the restated `syncMap_typed_pointsto` and
  `syncMap_into_val_typed` shows only 11/12 (no `sorryAx`). The witness shows Perennial's `sorry` instances
  inhabit 11's and 12's types.

## Open

- An independent `axiom`-skill review of 10 (the PLAN's question: can a wildcard listener accept a
  connection dialed to an address that does not serve `Svc`?) and of 11-17. Its counterexample attempts
  should be programs and proofs, as the skill requires.
- A linearizability check (porcupine over a map model) for 15-17's test, if the reviewer wants more than
  the consequences tested.
