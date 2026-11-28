/-
**A context made by `context.WithValue(parent, requestIDKey{}, x)`** (etcd#21401, pr-nocrash follow-up
3): what `Spec/context/WithValueReqId.lean` and `requestid.NewContext` say of it. Lean-first.
-/
module

public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The key `requestid.requestIDKey{}`, as a non-nil interface value. -/
abbrev requestIdKeyOk : GoInterfaceOk :=
  ⟨go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey.ty,
    #(zero_val go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey)⟩

/-- **`c'` is `parent` with the request id `x` at `requestIDKey{}`** (persistent): the context
`WithValue(parent, requestIDKey{}, x)` returns, at the values `vs` of its description (see
`context.WithValueReqId.spec`). -/
def context.reqIdChild (parent c' : GoInterfaceOk) (x : w64) (vs : GMap GoInterface GoInterface) :
    IProp GF :=
  iprop(□ (∀ md, metadata.ctxInMD parent md -∗ metadata.ctxInMD c' md) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
          context.isContext c' { cd with Values := vs }) ∗
        □ (v3rpc.ctxCauseOk parent -∗ v3rpc.ctxCauseOk c') ∗
        □ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜k = GoInterface.ok requestIdKeyOk ∨
            ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ requestIdKeyOk.ty⌝ -∗
          ⌜k = GoInterface.ok requestIdKeyOk → R (interface.mkOk go.uint64 #x)⌝ -∗
          (⌜k ≠ GoInterface.ok requestIdKeyOk⌝ -∗
            {{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
            {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
          {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }}))

instance context.reqIdChild_persistent (parent c' : GoInterfaceOk) (x : w64)
    (vs : GMap GoInterface GoInterface) : Persistent (context.reqIdChild (GF := GF) parent c' x vs) := by
  unfold context.reqIdChild; infer_instance

end defs

end EtcdGrove
end Perennial
