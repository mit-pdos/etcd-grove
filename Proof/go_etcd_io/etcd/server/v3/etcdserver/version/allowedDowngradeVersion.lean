/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/allowedDowngradeVersion.lean` (recover-proof,
2026-12-03). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.allowedDowngradeVersion
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

theorem version.allowedDowngradeVersion.wp_proof
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hNew : semver.New.spec (GF := GF) (hG := hG)) :
    version.allowedDowngradeVersion.spec (GF := GF) (hG := hG) := by
  intro ver dq x
  wp_start as Hv
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply (hMaj ver dq x) $$ [$Hsp $Hv] as Hv
  (try wp_auto)
  wp_apply (hMin ver dq x) $$ [$Hsp $Hv] as Hv
  (try wp_auto)
  wp_apply (hNew _ _ _ _ _) $$ [$Hsp] as %nv ⟨%Hnv, %orig, #Hnx⟩
  (try wp_auto)
  iapply HΦ
  iframe Hv
  isplitr
  · ipureintro; exact Hnv
  iexists orig
  iexact Hnx

end proof

end EtcdGrove
end Perennial
