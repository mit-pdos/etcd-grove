/-
`schema.Validate(lg, tx)` (`server/storage/schema/schema.go`), `bootstrapBackend`'s schema check of an
existing backend (`bootstrap.go:345`: `schema.Validate(cfg.Logger, be.ReadTx())`, its error returned).
**PROPOSED, not proved** (bootstrap restart S4-A, 2026-12-02, #34). Translated with its body and its
callees' in `schema` (`Code/go_etcd_io/etcd/server/v3/storage/schema.toml`: `unsafeValidate`,
`UnsafeDetectSchemaVersion`, `UnsafeReadStorageVersion`, `localBinaryVersion`, `newPlan`, `trimToMinor`,
`newMigrationStep`, `schemaChangesForVersion`; semver's `Version.Equal`), so a proof can be written; no
`Link` entry names it yet.

The Go (etcd fork):

    func Validate(lg, tx) error { tx.RLock(); defer tx.RUnlock(); return unsafeValidate(lg, tx) }
    func unsafeValidate(lg, tx) error {
      current, err := UnsafeDetectSchemaVersion(lg, tx)   // Meta's `storageVersion`, else v3.5 if a term
      if err != nil { lg.Warn(...); return nil }
      _, err = newPlan(lg, current, localBinaryVersion())
      return err
    }

What the restart needs (`bootstrapBackend`): that it returns, with any error (`nil` or not; a non-`nil`
one is propagated), and that the reader's resources come back. So the post says nothing of `err`.

Why it holds of the Go code (the proof to write): `RLock`/`RUnlock` are `readTx.RLock.spec`/`RUnlock.spec`
at the reader's token (`rdTok`) and an open share; the reads are `readTx.UnsafeRange.spec` on the `Meta`
bucket (`P.has` its info; limit 1, so a safe range need not hold) of `storageVersion`, `consistent_index`
and `term`; `semver.NewVersion` (the trust boundary) of a stored string returns a version or an error;
`localBinaryVersion` is `semver.MustParse(version.Version)` (needs `NewVersion`'s success on the constant:
`apply.semverValid`), then `New`; `newPlan` loops while `current ≠ target`, each step moving `current`'s
minor one toward the target's (`Minor() < target.Minor()` so `+1` does not overflow, `-1` only above it) or
returning `schemaChangesForVersion`'s error, so it terminates; a major mismatch logs (`lg.Error`, its
`String`s) and returns an error.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **PROPOSED, not proved** (see the file header). `schema.Validate(lg, tx)` on the backend `b`'s shared
read transaction `rt` (`b.ReadTx()`, as `backend.ReadTx.spec` returns it), whose parameters `P` hold the
`Meta` bucket, with a reader's token (`rdTok`, its reader slot) and an open share of the backend: it
returns some error (`nil` or not), the token and the share given back. -/
abbrev schema.Validate.spec : Prop :=
  ∀ (lg : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b rt : Loc) (qo : Qp),
  P.has ⟨W64 2, go_etcd_io.etcd.server.v3.storage.schema.metaName, false⟩ →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ zapLoggerOk lg ∗
      isBackend γ P W Pk b ∗ bF go!"readTx" b ↦□ rt ∗ rdTok γ P b ∗ bOpen γ qo }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.Validate)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType readTx.ty) #rt)))
  {{ (err : GoInterface), RET #err; rdTok γ P b ∗ bOpen γ qo }}

end spec

end EtcdGrove
end Perennial
