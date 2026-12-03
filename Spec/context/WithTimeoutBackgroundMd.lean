/-
`context.WithTimeout(context.Background(), d)` with its outgoing metadata (the auth-mode merge's 5b,
2026-10-29): `WithTimeoutBackground`'s, and the context carries no outgoing gRPC metadata
(`metadata.outMD`, a per-run relation: grpc's `metadata` is names-only, `Outgoing.lean`). What a caller
needs to know that an attempt of a client with no credentials carries no token
(`clientTokAt … (fun _ => False)`'s second disjunct: the context's own). Lean-first (no Rocq
counterpart).
-/
module

public import Spec.context.WithTimeoutBackground
public import Proof.google_golang_org.grpc.metadata.Outgoing
public import Proof.context.LibKeysChain
public import Perennial.Proof.context.ValueCtxContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `context.WithTimeout(context.Background(), d)`: `WithTimeoutBackground.spec`'s post, and the
context's outgoing metadata is none. Go: grpc stores outgoing metadata under its own unexported key
(`mdOutgoingKey{}`, `metadata.NewOutgoingContext`/`AppendToOutgoingContext`), `Background()` holds
no value, and `WithTimeout` adds none (a `*timerCtx` whose `Value` defers to its parent), so
`FromOutgoingContext` of it finds nothing. (premise-fixes-7) Its library values are well formed
(`context.libCtxOk ctx'`): it answers every library key with `Background()`'s `nil`.
(premise-fixes-8, C1) So does Perennial's chain (`metadata.outgoingCtxOkC ctx'`): `context.value`
walks from the `*timerCtx` to its parent `Background()`, never written, which answers `nil`.
(errdesc stage 1, 2026-11-20) "No outgoing metadata" is the per-run relation `metadata.outMD ctx' none`
(until then the pure `metadata.outgoingOf ctx' = none`, of a context the call allocates).
(#81, 2026-12-03) Its innermost `*cancelCtx` is known (`innerCancelCtx ctx' cd`: the `*timerCtx`'s
embedded one, Perennial's `wp_WithTimeout_Background`), so that a `*valueCtx` built on it
(`metadata.AppendToOutgoingContext`, `context.WithValue`) is a context (`isContext_valueCtx`). -/
abbrev context.WithTimeoutBackgroundMd.spec : Prop :=
  ∀ (d : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.isClosedchanInit }}
    (App (App (Val (@! _root_.Perennial.context.WithTimeout))
      (Val #(interface.ok context.backgroundCtxVal))) (Val #d))
  {{ (ctx' : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (cancel : GoFunc),
      RET (PairV #(interface.ok ctx') #cancel);
      □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
        WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
      context.isContext ctx' cd ∗ metadata.outMD ctx' none ∗
      context.libCtxOk ctx' ∗ metadata.outgoingCtxOkC ctx' ∗
      _root_.Perennial.context.innerCancelCtx ctx' cd }}

end spec

end EtcdGrove
end Perennial
