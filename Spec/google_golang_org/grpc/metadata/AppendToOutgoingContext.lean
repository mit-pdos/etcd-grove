/-
`metadata.AppendToOutgoingContext` (grpc, `metadata/metadata.go`; the auth plan's E2f, contract C3 of
`examples/lib/authwork`): proved over grpc's translated body since 2026-12-03 (#81), until then the trust
boundary.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.metadata.Outgoing
public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.context.LibKeysChain
public import Perennial.Proof.context.ValueCtxContext

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.grpc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `metadata.AppendToOutgoingContext(ctx, k, v)` (one pair, `kv` the slice `[k, v]` read) on a
context with the context model (`isContext`) returns a context derived from `ctx` by a value
(grpc's code: `context.WithValue(ctx, mdOutgoingKey{}, rawMD{md: md, added: added})`, the pair
appended to `added`): the same `Deadline`, `Done` and `Err`, and `Value` at the context package's
own key (a `valueCtx` delegates them to its parent: `isContext` with `ctx`'s descriptor, its values
changed, as `withVersion`'s), and outgoing metadata `ctx`'s with `v` appended to the values of `k`
(a key with no upper-case letter: grpc lower-cases it, and `FromOutgoingContext` and the transport
merge `added` after `md`). Its panic on an odd number of arguments is unreachable (two).
(premise-fixes-7) It reads `ctx.Value(mdOutgoingKey{})` (`metadata.go:254`), so it takes
`metadata.outgoingCtxOk ctx`, and the context it returns has it too: its `Value` at that key is the
new `rawMD` (`builtRawMDRaw`). (premise-fixes-8, C1) So does Perennial's chain
(`metadata.outgoingCtxOkC ci`): `ci` is the `*valueCtx` `WithValue` made (fields never written),
whose key is grpc's `mdOutgoingKey{}` and whose value is that `rawMD`; the chain stops there, so
it holds whatever `ctx` is.
(errdesc stage 1, 2026-11-20) The metadata is a per-run relation (`metadata.outMD`): of a context whose
outgoing metadata is `md` (a parameter, `outMD ctx md` in the precondition), the result's is
`mdAdd md k v`. Until then the post equated the pure `metadata.outgoingOf` of the fresh context with
its parent's, which no implementation can meet (`notes/errdesc-ghost-plan.md`).
(#81, 2026-12-03; ledger) It takes `ctx`'s innermost `*cancelCtx` (`innerCancelCtx ctx cd`), without
which the new `*valueCtx` is not known to be a context (its `Value(&cancelCtxKey)` and
`parentCancelCtx` run `context.value(ctx, &cancelCtxKey)`, which `isContext` does not describe;
Perennial `isContext_valueCtx`), and gives the result's, the same (for a caller that appends again). -/
abbrev metadata.AppendToOutgoingContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice) (dq : DFrac)
    (k v : GoString) (md : Option (GoString → Option (List GoString))),
  metadata.lowerKey k →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗
      context.isContext ctx cd ∗ _root_.Perennial.context.innerCancelCtx ctx cd ∗
      metadata.outgoingCtxOk ctx ∗ metadata.outMD ctx md ∗
      sl ↦*{dq} [k, v] }}
    (App (App (Val (@! google_golang_org.grpc.metadata.AppendToOutgoingContext))
      (Val #(GoInterface.ok ctx))) (Val #sl))
  {{ (c' : GoInterface), RET #c'; ∃ (ci : GoInterfaceOk) (vs : GMap GoInterface GoInterface),
      ⌜c' = GoInterface.ok ci⌝ ∗ context.isContext ci { cd with Values := vs } ∗
      _root_.Perennial.context.innerCancelCtx ci cd ∗ metadata.outgoingCtxOk ci ∗ metadata.outgoingCtxOkC ci ∗
      metadata.outMD ci (metadata.mdAdd md k v) ∗
      sl ↦*{dq} [k, v] }}

end spec

end EtcdGrove
end Perennial
