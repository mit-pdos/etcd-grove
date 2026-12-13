/-
`schema.DetectSchemaVersion(lg, tx)` (`server/storage/schema/schema.go:85-89`): `UnsafeDetectSchemaVersion`
under the read transaction's `RLock`. `(*EtcdServer).StorageVersion`'s call (the `/version` handler's, #85).
Lean-first (no Rocq counterpart).

The Go (etcd fork):

    func DetectSchemaVersion(lg, tx) (v semver.Version, err error) {
      tx.RLock(); defer tx.RUnlock()
      return UnsafeDetectSchemaVersion(lg, tx)
    }

With no `storageVersion` key, `UnsafeDetectSchemaVersion` decodes the consistent index's two keys with
`binary.BigEndian.Uint64` (which panics on a value shorter than 8 bytes) and discards them but for the test
`term == 0`, so the reads need only return no value or an 8-byte one, any (`metaReadTxAny`, `InvCindexAny.lean`;
#85, h25, 2026-12-04, ledger, coordinator-E #85 7426660907: until then, as `schema.Validate`, a view with an
opener, `metaReadTx` and `metaViewOpen`; since 2026-12-07 `metaReadTxAny` also holds the lease-primary claim's
read, `claimRangeSpec`, which this function does not use).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny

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

/-- `schema.DetectSchemaVersion(lg, rt)` on a `ReadTx` `rt` for the reader's token `RT` whose reads of the
consistent index and term return no value or an 8-byte one (`metaReadTxAny`): some version and error, the
token given back. -/
abbrev schema.DetectSchemaVersion.spec : Prop :=
  ∀ (lg : Loc) (rt : GoInterfaceOk) (RT : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      metaReadTxAny rt RT ∗ RT }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.DetectSchemaVersion)) (Val #lg))
      (Val #(GoInterface.ok rt)))
  {{ (v : github_com.Masterminds.semver.v3.Version) (err : GoInterface), RET (PairV #v #err); RT }}

end spec

end EtcdGrove
end Perennial
