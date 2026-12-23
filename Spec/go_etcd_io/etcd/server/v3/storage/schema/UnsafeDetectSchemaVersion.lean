/-
`UnsafeDetectSchemaVersion(lg, tx)` (`version.go`): the storage version (`UnsafeReadStorageVersion`),
else `version.V3_5` if the consistent index's term is set (`UnsafeReadConsistentIndex`), else an error.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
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

/-- `UnsafeDetectSchemaVersion(lg, r)` of a reader whose `storageVersion` read and consistent-index reads
(at the view `View`, which has a persistent opener: `metaViewOpen`) hold the token `Tok`: without an error, a
version it detects over a value in `SV` (`schema.svDetects`), else an error `fmt` can format; the token back (#102 item 11
stage 2, 2026-12-22: until then some version and error, of any value). The consistent-index reads are the view's (`metaReader`), so their values are
8-byte encodings: `binary.BigEndian.Uint64` does not panic (ledger 2026-12-04). -/
abbrev schema.UnsafeDetectSchemaVersion.spec : Prop :=
  ∀ (lg : Loc) (r : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (SV : GoString → Prop) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ □ schema.svRangeSpecIn r SV Tok ∗ metaReader r E View (fun _ => iprop(True)) Tok ∗
      metaViewOpen E View ∗ Tok }}
    (App (App (Val (@! UnsafeDetectSchemaVersion)) (Val #lg)) (Val #(GoInterface.ok r)))
  {{ (v : github_com.Masterminds.semver.v3.Version) (err : GoInterface), RET (PairV #v #err); Tok ∗ fmtErrorOkOrNil err ∗ ⌜err = GoInterface.nil → schema.svDetects SV v⌝ }}

end spec

end EtcdGrove
end Perennial
