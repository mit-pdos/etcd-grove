/-
`schema.DetectSchemaVersion(lg, tx)` (`server/storage/schema/schema.go:85-89`): `UnsafeDetectSchemaVersion`
under the read transaction's `RLock`. `(*EtcdServer).StorageVersion`'s call (the `/version` handler's, #85).
Lean-first (no Rocq counterpart).

The Go (etcd fork):

    func DetectSchemaVersion(lg, tx) (v semver.Version, err error) {
      tx.RLock(); defer tx.RUnlock()
      return UnsafeDetectSchemaVersion(lg, tx)
    }

Stated as `schema.Validate` is (the same reader, `metaReadTx`; the same opener, `metaViewOpen`): with no
`storageVersion` key, `UnsafeDetectSchemaVersion` decodes the consistent index's two keys with
`binary.BigEndian.Uint64`, so the reads must be the view's (8-byte values), not the raw backend's.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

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

/-- `schema.DetectSchemaVersion(lg, rt)` on a `ReadTx` `rt` whose meta reads are the view `View` for the
reader's token `RT` (`metaReadTx`), the view having a persistent opener (`metaViewOpen`): some version and
error, the token given back. -/
abbrev schema.DetectSchemaVersion.spec : Prop :=
  ∀ (lg : Loc) (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      metaReadTx rt E View RT ∗ metaViewOpen E View ∗ RT }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.DetectSchemaVersion)) (Val #lg))
      (Val #(GoInterface.ok rt)))
  {{ (v : github_com.Masterminds.semver.v3.Version) (err : GoInterface), RET (PairV #v #err); RT }}

end spec

end EtcdGrove
end Perennial
