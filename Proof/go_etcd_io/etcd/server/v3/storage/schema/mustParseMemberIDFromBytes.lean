/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/mustParseMemberIDFromBytes.lean` (mrm-noax, 2026-12-05):
`snapshotmeta.MustParseMemberID`'s spec.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.mustParseMemberIDFromBytes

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
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.mustParseMemberIDFromBytes.wp_proof
    (hP : snapshotmeta.MustParseMemberID.spec (GF := GF) (hG := hG)) :
    schema.mustParseMemberIDFromBytes.spec (GF := GF) (hG := hG) := by
  intro lg ks dq id
  wp_start as Hks
  ihave #Hspkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta $$ []
  · iPkgInit
  wp_auto
  wp_apply (hP lg ks dq id) $$ [$Hspkg $Hks] as Hks
  iapply HΦ
  iframe Hks

end proof

end EtcdGrove
end Perennial
