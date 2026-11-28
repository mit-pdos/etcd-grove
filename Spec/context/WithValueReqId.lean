/-
`context.WithValue` at etcd's request-id key (etcd#21401, pr-nocrash follow-up 3): the trust boundary
(Perennial translates `context` without `WithValue`'s body), as `requestid.NewContext` calls it:
`context.WithValue(ctx, requestIDKey{}, requestID)`, the key an empty struct of an unexported type of
`server/v3/etcdserver/requestid`, the value a `uint64`. A second spec of `WithValue`, beside
`Spec/context/WithValue.lean` (whose keys it does not cover), so that the latter's importers are not
rebuilt. Lean-first.
-/
module

public import Proof.context.ReqIdChild

@[expose] public section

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

/-- **`context.WithValue(parent, requestIDKey{}, x)`** (`x` a `uint64`, as `any`): a context `c'`,
not nil (a `*valueCtx` over `parent`; `WithValue` panics only on a nil or incomparable key, and an
empty struct is comparable). As for `Spec/context/WithValue.lean`'s keys:
* its `Deadline`, `Done` and `Err` are its parent's, so a context description of the parent describes
  it, with other values (`isContext`);
* its incoming gRPC metadata is its parent's (`metadata.ctxInMD`: grpc's key is of another type);
* its `Value(k)` (Go's `valueCtx.Value`): `x` at the key itself (`k == key`: the same type, and an
  empty struct's values are all equal), and the parent's answer at `nil` or a key of another type;
  stated for any pure property `R`, as `WithValue.spec`'s wand.
And (this spec's own) its causes are its parent's (`v3rpc.ctxCauseOk`): `context.Cause(c')` reads
`c'.Value(&cancelCtxKey)`, a key of another type, so the parent's `*cancelCtx`, and `c'.Err()` is the
parent's; a `valueCtx` stores no cause. -/
abbrev context.WithValueReqId.spec : Prop :=
  ∀ (parent : GoInterfaceOk) (x : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
    (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
      (Val #(GoInterface.ok requestIdKeyOk))) (Val #(interface.mkOk go.uint64 #x : GoInterface)))
  {{ (c : GoInterface), RET #c;
      ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
        context.reqIdChild parent c' x vs }}

end spec

end EtcdGrove
end Perennial
