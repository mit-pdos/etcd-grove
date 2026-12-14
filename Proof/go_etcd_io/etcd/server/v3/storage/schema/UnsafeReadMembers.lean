/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/UnsafeReadMembers.lean` (mrm-noax, 2026-12-05): the global
`Members` is the `members` bucket (`schema.members_isBucket`), then `snapshotmeta.ReadMembers`'s spec.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadMembers
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.UnsafeReadMembers.wp_proof
    (hRM : snapshotmeta.ReadMembers.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.UnsafeReadMembers.spec (GF := GF) (hG := hG) := by
  intro lg γ P W Pk Pr b rt rtx rv p bk hhas hwf hrv hdec
  wp_start as ⟨#HB, #Hrt, Hh⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bm, #HM, -⟩, -, -, -⟩
  ihave #Hbm := schema.members_isBucket hID hName hSafe bm $$ [$Hpkg $HM]
  wp_auto
  wp_apply (hRM lg γ P W Pk Pr b rt rtx rv p bm bk hhas hwf hrv hdec) $$ [$Hspkg $HB $Hrt $Hh $Hbm]
    as %mp %err ⟨%Herr, Hh, Hmr⟩
  iapply HΦ
  iframe Hh Hmr
  ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
