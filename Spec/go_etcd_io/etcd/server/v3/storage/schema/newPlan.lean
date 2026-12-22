/-
`newPlan(lg, current, target)` (`migration.go`): the migration plan from `current` to `target`
(both trimmed to their minor): an error on a major change (logged) or a minor with no `schemaChanges` entry,
else one step per minor.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MigrateDefs
public import Spec.fmt.ErrorOk
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.schema
public import Spec.go_uber_org.zap.Defs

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

/-- `newPlan(lg, current, target)`: it returns (a plan and an error, either). The loop moves `current`'s minor
one toward `target`'s per step, or returns `schemaChangesForVersion`'s error; termination is not claimed
(nor needed: partial correctness). The plan's steps are `newMigrationStep`'s (`migStepOk`), read-only; the error is one `fmt`
can format; without an error, `current` and `target` are `planAccepts` (#102 item 11 stage 2, 2026-12-22: until then it only
returned). -/
abbrev schema.newPlan.spec : Prop :=
  ∀ (lg : Loc) (current target : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ zapLoggerOk lg }}
    (App (App (App (Val (@! newPlan)) (Val #lg)) (Val #current)) (Val #target))
  {{ (p : GoSlice) (err : GoInterface), RET (PairV #p #err); (∃ sts : List migrationStep, p ↦*□ sts ∗
        □ ∀ st, ⌜st ∈ sts⌝ -∗ schema.migStepOk st) ∗
      fmtErrorOkOrNil err ∗ ⌜err = GoInterface.nil → schema.planAccepts current target⌝ }}

end spec

end EtcdGrove
end Perennial
