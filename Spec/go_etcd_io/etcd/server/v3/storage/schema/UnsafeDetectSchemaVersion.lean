/-
`UnsafeDetectSchemaVersion(lg, tx)` (`version.go`): the storage version (`UnsafeReadStorageVersion`),
else `version.V3_5` if the consistent index's term is set (`UnsafeReadConsistentIndex`), else an error.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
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

/-- `UnsafeDetectSchemaVersion(lg, r)` of a reader whose `storageVersion` read and consistent-index reads
(at the view `View`, which has a persistent opener: `metaViewOpen`) hold the token `Tok`: some version and
error; the token back. The consistent-index reads are the view's (`metaReader`), so their values are
8-byte encodings: `binary.BigEndian.Uint64` does not panic (ledger 2026-12-04). -/
abbrev schema.UnsafeDetectSchemaVersion.spec : Prop :=
  ∀ (lg : Loc) (r : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ □ svRangeSpec r Tok ∗ metaReader r E View (fun _ => iprop(True)) Tok ∗
      metaViewOpen E View ∗ Tok }}
    (App (App (Val (@! UnsafeDetectSchemaVersion)) (Val #lg)) (Val #(GoInterface.ok r)))
  {{ (v : github_com.Masterminds.semver.v3.Version) (err : GoInterface), RET (PairV #v #err); Tok }}

end spec

end EtcdGrove
end Perennial
