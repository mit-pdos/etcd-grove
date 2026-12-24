/-
`schema.Validate(lg, tx)` (`server/storage/schema/schema.go`), `bootstrapBackend`'s schema check of an
existing backend (`bootstrap.go:345`: `schema.Validate(cfg.Logger, be.ReadTx())`, its error returned).
Proved (b1-schema, 2026-12-04) over its callees in `schema` (`unsafeValidate`, `UnsafeDetectSchemaVersion`,
`UnsafeReadStorageVersion`, `localBinaryVersion`, `newPlan`, `trimToMinor`, `newMigrationStep`,
`schemaChangesForVersion`, `simpleSchemaChange.upgradeAction`/`downgradeAction`, each its own spec).

The Go (etcd fork):

    func Validate(lg, tx) error { tx.RLock(); defer tx.RUnlock(); return unsafeValidate(lg, tx) }
    func unsafeValidate(lg, tx) error {
      current, err := UnsafeDetectSchemaVersion(lg, tx)   // Meta's `storageVersion`, else v3.5 if a term
      if err != nil { lg.Warn(...); return nil }
      _, err = newPlan(lg, current, localBinaryVersion())
      return err
    }

What the restart needs (`bootstrapBackend`): that it returns, with any error (`nil` or not; a non-`nil`
one is propagated), and that the reader's token comes back. So the post says nothing of `err`.

**The reader is view-based** (ledger 2026-12-04; coordinator-E #50 7399376491). With no `storageVersion`
key, `UnsafeDetectSchemaVersion` reads the consistent index's two keys and decodes them with
`binary.BigEndian.Uint64`, which panics on a value shorter than 8 bytes: over the raw backend (`isBackend`,
which bounds no `Meta` value) the spec was false. The reads are `metaReadTx`'s (`isMetaBackend`'s `ReadTx`,
what `bootMetaAt` gives at the restart), whose `RLock` also gives the raw `storageVersion` read
(`svRangeSpec`) under its token.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `schema.Validate(lg, rt)` on a `ReadTx` `rt` whose meta reads are the view `View` for the reader's token
`RT` (`metaReadTx`: `RLock` takes `RT` and gives a token under which the consistent-index reads are the
view's, `metaReader`, and the raw read of `storageVersion`, `svRangeSpec`; `RUnlock` gives `RT` back), the
view having a persistent opener (`metaViewOpen`; a pure view's, `pureMeta`): it returns some error (`nil` or
not), the token given back. (b1-schema, 2026-12-04, coordinator-E #50 7399376491: until then over the raw
backend's `readTx`, false: ledger 2026-12-04.) -/
abbrev schema.Validate.spec : Prop :=
  ∀ (lg : Loc) (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ zapLoggerOk lg ∗
      metaReadTx rt E View RT ∗ metaViewOpen E View ∗ RT }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.Validate)) (Val #lg))
      (Val #(GoInterface.ok rt)))
  {{ (err : GoInterface), RET #err; RT }}

/-- `spec` with the error `nil` or one `Er` holds of (`Spec/errors/ErrOf.lean`) (p2-su-err). -/
abbrev schema.Validate.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (lg : Loc) (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ zapLoggerOk lg ∗
      metaReadTx rt E View RT ∗ metaViewOpen E View ∗ RT }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.Validate)) (Val #lg))
      (Val #(GoInterface.ok rt)))
  {{ (err : GoInterface), RET #err; RT ∗ errOrNil Er err }}

/-- At `errNe`, the variant says no more than `spec`. -/
theorem schema.Validate.specErr_errNe (h : schema.Validate.spec (GF := GF) (hG := hG)) :
    schema.Validate.specErr errNe (GF := GF) (hG := hG) := by
  intro lg rt E View RT
  iintro %Φ Hpre HΦ
  wp_apply (h lg rt E View RT) $$ Hpre as %err H
  iapply HΦ
  iframe H
  iapply errOrNil_errNe

end spec

end EtcdGrove
end Perennial
