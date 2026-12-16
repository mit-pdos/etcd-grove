# pinC helper "gate": the named-interface rule, chains and generic interfaces (2026-12-16)

etcd-grove#94, pinC (zeldovich-proving-2). Helper grpc (`notes/axiom-review/pinC-grpc.md`, "Not fixed
here") found 11 `closure` rows that are calls through an interface: the gate's named-interface rule
(`etc/PinCheck.lean`, "Named interface types", coordinator-E #94 7757960341 item 4) took only an
underlying-type fact whose right side is an interface type written out, with no `?` in its left side.

## The change (`etc/PinCheck.lean`, the rule only)

`ulyIfaceFact?` now returns a `UlyFact`:

- `iface key`: as before (`t ≤ InterfaceType …`, `t`'s key without `?`);
- `edge t u` (**chains**): no binder, `go.UnderlyingDirectedEq t u` or `go.UnderlyingEq t u` (both say
  `underlying t = underlying u`; `IsUnderlying t u` says `underlying t = u` and is no edge), both keys
  without `?`, `u` not an interface type. `resolveUly` (at the end of `pinSet`) adds to `PinSet.ifaces`
  every edge source whose chain of edges (breadth-first, at most `maxUlyChain` = 16 steps, never
  revisiting a key) reaches an `iface` key or an instance of a `gen` fact. Each step is an equation of
  underlying types, so the chain proves `underlying t = underlying (InterfaceType …)`, what
  `go.InterfaceSemantics.method_interface_ok` needs (`[t ≤u go.InterfaceType elems]`). A chain ending at a
  non-interface type or at a type no fact describes adds nothing.
  Case: `type DepthLoggerV2 internal.DepthLoggerV2` (`models/grpc/grpclog/loggerv2.go:97`): goose's
  `grpclog.DepthLoggerV2.TypeAssumptions.underlying : DepthLoggerV2.ty <u internal.DepthLoggerV2.ty`
  (`Code/google_golang_org/grpc/grpclog.lean:484`), and `internal.DepthLoggerV2.TypeAssumptions.underlying`
  (`Code/google_golang_org/grpc/grpclog/internal.lean:221`) the interface; `grpclog.Assumptions` holds
  `internal.Assumptions` (`grpclog.lean:500`), so both come from the class the axioms take.
- `gen n k` (**generic interfaces**): `∀ (x₁ … xₖ : go.GoType), t' ≤ u` where every binder is a
  `go.GoType` (a hypothesis binder refuses the fact), `t'` unfolds to `go.GoType.Named n [xᵢ…]` with the
  arguments distinct variables of that `∀` (so `n[T₁, …, Tₖ]` is an instance for every `Tᵢ`), and `u` an
  interface type. Kept in `PinSet.ifaces` as `genIfaceKey n k` = `n[∀k]` (no rendered key holds `∀`);
  `isUlyIface` matches a call's receiver type `Named n [T₁, …, Tₖ]` (via `namedArgs?`, arguments as
  written, rendered or not), and `resolveUly` a chain's rendered key (`genKeyOf?`, top-level arguments
  counted). Case: `grpc.BidiStreamingClient.TypeAssumptions.underlying : ∀ Req Res, BidiStreamingClient.ty
  Req Res <u BidiStreamingClient.underlying Req Res` (`Code/google_golang_org/grpc/chunk3.lean:720`, the
  interface at `chunk0.lean:27249`); the call `wc.Send`/`wc.Recv` on `wc pb.Watch_WatchClient`
  (`client/v3/watch.go:518`, `:781`; `type Watch_WatchClient = grpc.BidiStreamingClient[WatchRequest,
  WatchResponse]`, `api/etcdserverpb/rpc_grpc.pb.go:391`).

The `PinSet.ifaces` set stays the cache fingerprint of `bodyDeps`/the axiom cache, so nothing else in the
`Ctx` changed (`main` untouched: pinB's gate helper edits it). `--no-uly-iface` turns all three off.

## Tests (`etc/pin-tests/PinCheckTests.lean`, "Chains of named types, and generic interface types")

Positive (`flag_<M>_ul_*`, controls with `--no-uly-iface`: unpinned, no dyn): `flag_Elem_ul_chain` (one
step), `flag_Elem_ul_chain2` (two steps, one by `UnderlyingEq`), `flag_Send_ul_gen` (generic),
`flag_Send_ul_genvar` (type argument a bound variable), `flag_Recv_ul_genchain` (chain ending at a generic
instance). Negative (`unpin_ul_*`): `chain_notiface` (ends at a slice), `chain_open` (ends at a type no
fact describes), `chain_isu` (an `IsUnderlying` step), `chain_cycle` (a cycle, no interface: terminates),
`gen_partial` (a fixed second argument), `gen_diag` (`G[a, a]`), `gen_notiface`, `gen_cond` (a hypothesis
binder).

## Result

Selftest (VM, 2026-12-16): `etc/pin-check.py --selftest` 119/119 (all old tests, the 14 new ones and their
5 `--no-uly-iface` controls). (`unpin_ul_gen_cond` first had a hypothesis `a = b`, which Lean refuses as a
local instance; it is `[go.NotNamed a] →` now.)

Full VM run on the branch (base p2-pinC 28278cdd244, which already holds p2-pinC-grpc b51d886dff7):
`lake build` green (78413 jobs); `etc/pin-check.py --check -v`: **0 new findings**, 55 stale lines =
helper grpc's run 3 stale lines (`/shared/tmp/ps2/pinC/grpc/full3.out`) plus exactly the 11 rows:

    closure etcd_dist.RequestProgress_dist.wp_proof google.golang.org/grpc.BidiStreamingClient[…WatchRequest, …WatchResponse].{Recv,Send}
    closure etcd_dist.Watch_dist.wp_proof           (same two)
    closure etcd_dist.authd.WatchOn_dist.wp_proof   (same two)
    closure etcd_dist.Serve_dist.wp_proof google.golang.org/grpc/grpclog.DepthLoggerV2.{Error,Infof,Warningf}
    closure grpc.Server.Serve.wp_proof google.golang.org/grpc/grpclog.DepthLoggerV2.Warningf
    closure grpc.WithKeepaliveParams.wp_proof google.golang.org/grpc/grpclog.DepthLoggerV2.Warningf

**No `dyn` line appears for them**, pinned or not: the 11 were findings of the translate-closure rule, inside
translated bodies, where a call through an interface is not an entry (`bodyDeps` keeps only `func`/`method`
dependencies, "The translate-closure rule": "calls through an interface (`dyn`) are not entries"). So the rows
simply go stale (`--check --update` removes them) and the `RECLASSIFIED` path of `etc/pin-check.py` (which
renames `unpinned AX T.M` to `dyn AX .M`, for a statement's own `MethodResolve`) does not apply. No axiom
statement's own walk changed either: the raw output's `ulyType` dependencies are the old ones only
(`grpc.ServerStream` 12, `internal/reflectlite.Type` 14). Whether the interface calls in a pinned body should
themselves be reported (`dyn` lines of the closure) is the closure rule's design, not this change: for E.
