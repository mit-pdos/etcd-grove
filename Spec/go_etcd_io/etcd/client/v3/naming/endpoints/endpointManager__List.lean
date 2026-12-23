/-
`(*endpointManager).List(ctx)` (`client/v3/naming/endpoints/endpoints_impl.go`; #102 item 7). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.EpDefs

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

/-- **`m.List(ctx)`**: the service's endpoints at a state `σ` etcd has been in (the get is serializable:
`nonissues/etcd-naming-list-serializable.md`), given that the service's keys hold registrations (`epLaw`;
on another value `List` leaves the key out); or a client error. -/
abbrev endpointManager.List.spec : Prop :=
  ∀ (m cl api : Loc) (target : GoString) (γ : KVNames) (dup : Bool) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)),
  epSizeOk target →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints ∗ levelTok 0 ∗ isEM m cl target ∗
      namingCli cl api γ dup ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ epLaw γ target }}
    (App (Val (m @!! go.GoType.PointerType endpoints.endpointManager.ty @!! go!"List")) (Val #(GoInterface.ok ci)))
  {{ (mref : Loc) (err : GoInterface), RET (PairV #mref #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, kvPast γ σ ∗ ⌜kvLogOk σ ∧ epPast target σ⌝ ∗
          mref ↦$ epMap (epKvs target σ.kvs)) ∨
        ⌜err ≠ GoInterface.nil ∧ mref = null⌝) }}

end spec

end naming
end EtcdGrove
end Perennial
