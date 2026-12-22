/-
`endpoints.NewAddUpdateOpts(key, endpoint, opts...)` (`client/v3/naming/endpoints/endpoints.go`; #102 item 7). Lean-first (no Rocq counterpart).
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

/-- The registration of the address `addr` (nil metadata) at `key`, with the options `gs`. -/
abbrev NewAddUpdateOpts.spec : Prop :=
  ∀ (key addr : GoString) (osl : GoSlice) (gs : List (OpFull → OpFull)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints ∗ optsAt osl gs }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.naming.endpoints.NewAddUpdateOpts)) (Val #key))
      (Val #({ Addr' := addr, Metadata' := GoInterface.nil } : endpoints.Endpoint))) (Val #osl))
  {{ (l : Loc), RET #l; isUp l ⟨W8 0, key, addr, gs⟩ }}

end spec

end naming
end EtcdGrove
end Perennial
