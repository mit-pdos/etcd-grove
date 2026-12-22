/-
`(*endpointManager).Update(ctx, updates)` (`client/v3/naming/endpoints/endpoints_impl.go`; #102 item 7). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

/-- **`m.Update(ctx, updates)`**, of the updates `us`: one transaction of their puts and deletes
(`upsTxnOk`), run by the caller's update of etcd's state (`upsAU`): `nil` when it committed (`Q σ`), or a
client error, the transaction having run or not. -/
abbrev endpointManager.Update.spec : Prop :=
  ∀ (m cl api : Loc) (target : GoString) (γ : KVNames) (dup : Bool) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (sl : GoSlice) (us : List UpM) (ops : List TxnOp)
    (Q : KVState → IProp GF),
  upsTxnOk target us ops →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints ∗ levelTok 0 ∗ isEM m cl target ∗
      namingCli cl api γ dup ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ upsAt sl us ∗
      upsAU γ dup (txnWireOf (opsTxn ops)) Q }}
    (App (App (Val (m @!! go.GoType.PointerType endpoints.endpointManager.ty @!! go!"Update"))
      (Val #(GoInterface.ok ci))) (Val #sl))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ upsOut (txnWireOf (opsTxn ops)) Q err }}

end spec

end naming
end EtcdGrove
end Perennial
