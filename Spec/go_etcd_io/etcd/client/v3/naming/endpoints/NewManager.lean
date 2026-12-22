/-
`endpoints.NewManager(client, target)` (`client/v3/naming/endpoints/endpoints_impl.go`; #102 item 7). Lean-first (no Rocq counterpart).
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

/-- A client and a nonempty target: a new manager of the service `target` over the client. -/
abbrev NewManager.spec : Prop :=
  ∀ (cl : Loc) (target : GoString), cl ≠ null → target ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.naming.endpoints.NewManager)) (Val #cl)) (Val #target))
  {{ (m : Loc), RET (PairV #(emIface m) #GoInterface.nil); isEM m cl target }}

end spec

end naming
end EtcdGrove
end Perennial
