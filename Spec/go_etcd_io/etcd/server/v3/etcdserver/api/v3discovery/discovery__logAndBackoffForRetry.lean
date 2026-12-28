/-
`d.logAndBackoffForRetry(step)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`d.logAndBackoffForRetry(step)`** counts a retry and sleeps: the back-off doubles until the eighth. -/
abbrev discovery.logAndBackoffForRetry.spec : Prop :=
  ∀ (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) (step : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ ownDisc d dc dq t tok id γ dup }}
    (App (Val (d @!! go.GoType.PointerType discovery.ty @!! go!"logAndBackoffForRetry")) (Val #step))
  {{ RET #(); ownDisc d dc dq t tok id γ dup }}
end spec

end v3discovery
end EtcdGrove
end Perennial
