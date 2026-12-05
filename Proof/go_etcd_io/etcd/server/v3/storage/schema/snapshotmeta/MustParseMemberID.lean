/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/snapshotmeta/MustParseMemberID.lean` (mrm-noax,
2026-12-05): `string(key)`, `types.IDFromString` of a member id's hex string gives the id and no error, so the
`lg.Panic` branch is unreachable.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.MustParseMemberID

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [snap_sem : go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.Assumptions]

theorem snapshotmeta.MustParseMemberID.wp_proof
    (hID : types.IDFromString.spec (GF := GF) (hG := hG)) :
    snapshotmeta.MustParseMemberID.spec (GF := GF) (hG := hG) := by
  intro lg ks dq id
  wp_start as Hks
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_bytes_to_string $$ Hks as Hks
  wp_apply (hID (types.idStr id)) $$ [$Htpkg] as %id' %err ⟨-, %Hok⟩
  obtain ⟨rfl, rfl⟩ := Hok id rfl
  wp_auto
  iapply HΦ
  iframe Hks

end proof

end EtcdGrove
end Perennial
