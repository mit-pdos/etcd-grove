/-
`v3rpc.FiltersFromRequest` (`watch.go`). Lean-first (no Rocq counterpart); the
vocabulary is `v3rpc/InvWatchStream.lean` and `v3rpc/InvWatch.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`FiltersFromRequest(creq)`**: a fresh slice of the filter functions of the request's filter
types (`v3rpc.filterFuncs`: `filterNoPut` for `NOPUT`, `filterNoDelete` for `NODELETE`, nothing for
another value; SpecPlan's statement, #101 item 11, 2026-12-21: until then a length bound). -/
abbrev v3rpc.FiltersFromRequest.spec : Prop :=
  ∀ (cr : Loc) (fs : GoSlice) (filters : List w32) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      structFieldRef etcdserverpb.WatchCreateRequest go!"Filters" cr ↦{dq} fs ∗ fs ↦*□ filters }}
    (App (Val (@! v3rpc.FiltersFromRequest)) (Val #cr))
  {{ (sl : GoSlice), RET #sl;
      structFieldRef etcdserverpb.WatchCreateRequest go!"Filters" cr ↦{dq} fs ∗
      sl ↦* v3rpc.filterFuncs filters }}

end spec

end EtcdGrove
end Perennial
