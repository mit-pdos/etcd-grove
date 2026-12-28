/-
`schemaChangesForVersion(v, isUpgrade)` (`schema.go`): `schemaChanges`' entry of `v` (of the next minor
when upgrading), or an error.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MigrateDefs
public import Spec.fmt.ErrorOk
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.schema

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

/-- `schemaChangesForVersion(v, isUpgrade)`: a slice of `schemaChanges`' (`scSlice`: of `simpleSchemaChange`s) or
`nil`, and an error (one `fmt` can format) or `nil`; without an error, `schemaChanges` has an entry (`scKey`) of `v`, or of
the next minor when upgrading (#102 item 11 stage 2, 2026-12-22: until then the slice only). -/
abbrev schema.schemaChangesForVersion.spec : Prop :=
  ∀ (v : github_com.Masterminds.semver.v3.Version) (isUpgrade : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema }}
    (App (App (Val (@! schemaChangesForVersion)) (Val #v)) (Val #isUpgrade))
  {{ (cs : GoSlice) (err : GoInterface), RET (PairV #cs #err); scSlice cs ∗ fmtErrorOkOrNil err ∗
      ⌜err = GoInterface.nil → scKey (go_etcd_io.etcd.api.v3.version.verOf v.major' (if isUpgrade then v.minor' + W64 1 else v.minor') go!"")⌝ }}

/-- `spec` with the error `nil` or one `Er` holds of (`Spec/errors/ErrOf.lean`) (p2-su-err). -/
abbrev schema.schemaChangesForVersion.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (v : github_com.Masterminds.semver.v3.Version) (isUpgrade : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema }}
    (App (App (Val (@! schemaChangesForVersion)) (Val #v)) (Val #isUpgrade))
  {{ (cs : GoSlice) (err : GoInterface), RET (PairV #cs #err); scSlice cs ∗ errOrNil Er err ∗
      ⌜err = GoInterface.nil → scKey (go_etcd_io.etcd.api.v3.version.verOf v.major' (if isUpgrade then v.minor' + W64 1 else v.minor') go!"")⌝ }}

/-- At `errNe`, the variant says no more than `spec`. -/
theorem schema.schemaChangesForVersion.specErr_errNe (h : schema.schemaChangesForVersion.spec (GF := GF) (hG := hG)) :
    schema.schemaChangesForVersion.specErr errNe (GF := GF) (hG := hG) := by
  intro v isUpgrade
  iintro %Φ Hpre HΦ
  wp_apply (h v isUpgrade) $$ Hpre as %cs %err ⟨H, -, Hk⟩
  iapply HΦ
  iframe H Hk
  iapply errOrNil_errNe

end spec

end EtcdGrove
end Perennial
