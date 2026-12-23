/-
`migrationPlan.unsafeExecute(lg, tx)` (`migration.go`): the plan's steps in order, each logged.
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

/-- `p.unsafeExecute(lg, tx)`, `p` a plan (`newPlan`'s: each step `migStepOk`): given the caller's triples of the batch
transaction at the storage version's key, it puts there only `svWritten` values (the empty string, and `major.minor.0`
printed), and returns no error. -/
abbrev schema.migrationPlan.unsafeExecute.spec : Prop :=
  ∀ (lg : Loc) (tx : GoInterfaceOk) (p : GoSlice) (sts : List migrationStep) (SV : GoString → Prop) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ zapLoggerOk lg ∗
      p ↦*□ sts ∗ □ (∀ st, ⌜st ∈ sts⌝ -∗ schema.migStepOk st) ∗
      □ schema.svRangeSpecIn tx SV Tok ∗ schema.svPutSpec tx schema.svWritten Tok ∗ schema.svDeleteSpec tx Tok ∗ Tok }}
    (App (App (Val (p @!! migrationPlan.ty @!! go!"unsafeExecute")) (Val #lg)) (Val #(GoInterface.ok tx)))
  {{ RET #(GoInterface.nil); Tok }}

end spec

end EtcdGrove
end Perennial
