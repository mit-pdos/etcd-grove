/-
`migrationStep.unsafeExecute(lg, tx)` (`migration.go`): the step's actions, then the storage version set to its target, unless
that is below 3.6 (which had no storage version).
Lean-first (no Rocq counterpart). #102 item 11 stage 2, 2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MigrateDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `st.unsafeExecute(lg, tx)`, `st` a step of a plan (`migStepOk`): given the caller's triples of the batch transaction at the
storage version's key, it puts there the empty string (the `3.6` step's action) and its target printed, or deletes it, and
returns no error (none of the actions fails). -/
abbrev schema.migrationStep.unsafeExecute.spec : Prop :=
  ∀ (lg : Loc) (tx : GoInterfaceOk) (st : migrationStep) (SV : GoString → Prop) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ schema.migStepOk st ∗
      □ schema.svRangeSpecIn tx SV Tok ∗ schema.svPutSpec tx (fun s => s = [] ∨ s = semver.render st.target') Tok ∗
      schema.svDeleteSpec tx Tok ∗ Tok }}
    (App (App (Val (st @!! migrationStep.ty @!! go!"unsafeExecute")) (Val #lg)) (Val #(GoInterface.ok tx)))
  {{ RET #(GoInterface.nil); Tok }}

end spec

end EtcdGrove
end Perennial
