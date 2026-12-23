/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/UnsafeSetStorageVersion.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeSetStorageVersion
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.Version__String

public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.UnsafeSetStorageVersion.wp_proof
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG)) :
    schema.UnsafeSetStorageVersion.spec (GF := GF) (hG := hG) := by
  intro tx v dq x Tok
  wp_start as ⟨Hv, HT, #Hput⟩
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%mb, #Hmb, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%svk, #Hsvk, #Hsvkb⟩, -⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_take_receipt as Hrc
  (try wp_auto)
  wp_apply hMaj
  (try wp_auto)
  wp_apply hMin
  (try wp_auto)
  wp_apply hNew as %n ⟨-, %o, #Hn⟩
  (try wp_auto)
  wp_apply hStr
  (try wp_auto)
  (try wp_auto)
  wp_apply wp_string_to_bytes as %bs ⟨Hbs, -⟩
  (try wp_auto)
  ipersist Hbs
  iunfold schema.svPutSpec at Hput
  wp_apply Hput $$ %mb %svk %bs %(semver.render (github_com.Masterminds.semver.v3.Version.mk x.major' x.minor' (W64 0) go!"" go!"" o)) %rfl [$HT $Hrc] as HT
  · iframe Hmb Hsvkb; iexact Hbs
  (try wp_auto)
  iapply HΦ
  iframe Hv HT

end proof

end EtcdGrove
end Perennial
