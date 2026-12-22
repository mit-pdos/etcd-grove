/-
`endpoints.NewDeleteUpdateOpts(key, opts...)` (`client/v3/naming/endpoints/endpoints.go`; #102 item 7). Lean-first (no Rocq counterpart).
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

/-- The removal of the endpoint at `key`, with the options `gs`. -/
abbrev NewDeleteUpdateOpts.spec : Prop :=
  ∀ (key : GoString) (osl : GoSlice) (gs : List (OpFull → OpFull)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints ∗ optsAt osl gs }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.naming.endpoints.NewDeleteUpdateOpts)) (Val #key)) (Val #osl))
  {{ (l : Loc), RET #l; isUp l ⟨W8 1, key, [], gs⟩ }}

end spec

end naming
end EtcdGrove
end Perennial
