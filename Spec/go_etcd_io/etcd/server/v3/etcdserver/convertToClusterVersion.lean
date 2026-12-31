/-
`convertToClusterVersion` (`server/etcdserver/cluster_util.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvDowngrade

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`convertToClusterVersion(v)`** (`cluster_util.go:435`) of any string: the version `major.minor.0` that `v` names
(`version.dgVersion`), read-only; or, if it names none, no version and `ErrWrongDowngradeVersionFormat`. -/
abbrev convertToClusterVersion.spec : Prop :=
  ∀ (v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (Val (@! convertToClusterVersion)) (Val #v))
  {{ (t : Loc) (err : GoInterface), RET (PairV #t #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (ma mi : w64) (o : GoString), ⌜version.dgVersion v = some (ma, mi)⌝ ∗
        t ↦□ github_com.Masterminds.semver.v3.Version.mk ma mi (W64 0) go!"" go!"" o) ∨
      (⌜t = null ∧ err ≠ GoInterface.nil ∧ version.dgVersion v = none⌝ ∗ applyErrIs err ∗
        globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrWrongDowngradeVersionFormat ↦□ err) }}

end spec

end EtcdGrove
end Perennial
