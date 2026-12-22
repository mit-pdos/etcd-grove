/-
`(*endpointManager).DeleteEndpoint(ctx, key, opts...)` (`client/v3/naming/endpoints/endpoints_impl.go`;
#102 item 7). Lean-first (no Rocq counterpart).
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

/-- **`m.DeleteEndpoint(ctx, key, opts...)`**: `Update` of the one deletion. -/
abbrev endpointManager.DeleteEndpoint.spec : Prop :=
  ∀ (m cl api : Loc) (target : GoString) (γ : KVNames) (dup : Bool) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString) (osl : GoSlice)
    (gs : List (OpFull → OpFull)) (ops : List TxnOp) (Q : KVState → IProp GF),
  upsTxnOk target [⟨W8 1, key, [], gs⟩] ops →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints ∗ levelTok 0 ∗ isEM m cl target ∗
      namingCli cl api γ dup ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt osl gs ∗
      upsAU γ dup (txnWireOf (opsTxn ops)) Q }}
    (App (App (App (Val (m @!! go.GoType.PointerType endpoints.endpointManager.ty @!! go!"DeleteEndpoint"))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #osl))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ upsOut (txnWireOf (opsTxn ops)) Q err }}

end spec

end naming
end EtcdGrove
end Perennial
