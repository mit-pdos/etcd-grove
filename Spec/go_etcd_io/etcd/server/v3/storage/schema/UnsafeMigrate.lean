/-
`UnsafeMigrate(lg, tx, w, target)` (`schema.go`): detects the storage version, plans the migration to `target` and runs it on
the batch transaction `tx`.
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

/-- `UnsafeMigrate(lg, tx, w, target)`, holding the caller's `Tok` (the batch lock), given its triples of the batch transaction
at the keys used: the reads of the consistent index's two keys (`metaReaderAny`), and at the storage version's key the read
(its value in `SV`), the put of `svWritten` values only (the empty string, by the `3.6` step's action, and `major.minor.0`
printed, by the steps) and the delete. It returns an error (no storage version found, or no plan: nothing written) or
none (the plan's steps done: no action fails, so nothing is rolled back).

The pure premise: a version it can detect (`svDetects`) and plan from (`planAccepts`) is not above `target`. It rules out the
downgrade branch, `w.MinimalEtcdVersion()`, which panics on some WALs
(`issues/etcd-wal-minversion-unknown-enum-panic.md`) and has no spec: `w` is any value, `nil` included. `newPlan` compares
`major.minor` only and that branch's test the whole versions, so `target` 3.8.0 over a stored `3.8.1` is excluded by the
premise, not by the code. A target below the stored minor version is a caller's own to rule out: a downgrade has no spec
here.

`SV` describes the key's value throughout, after the migration's own puts too: `Tok` does not record the value. -/
abbrev schema.UnsafeMigrate.spec : Prop :=
  ∀ (lg : Loc) (tx : GoInterfaceOk) (w : GoInterface) (target : github_com.Masterminds.semver.v3.Version)
    (SV : GoString → Prop) (Tok : IProp GF),
  (∀ v, schema.svDetects SV v → schema.planAccepts v target → ¬ semver.lessThan target v) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ zapLoggerOk lg ∗
      metaReaderAny tx Tok ∗ □ schema.svRangeSpecIn tx SV Tok ∗ schema.svPutSpec tx schema.svWritten Tok ∗
      schema.svDeleteSpec tx Tok ∗ Tok }}
    (App (App (App (App (Val (@! UnsafeMigrate)) (Val #lg)) (Val #(GoInterface.ok tx))) (Val #w)) (Val #target))
  {{ (err : GoInterface), RET #err; Tok }}

end spec

end EtcdGrove
end Perennial
