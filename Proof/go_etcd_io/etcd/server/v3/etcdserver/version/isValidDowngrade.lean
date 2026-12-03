/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/isValidDowngrade.lean` (recover-proof,
2026-12-03). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.isValidDowngrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.allowedDowngradeVersion
public import Spec.github_com.Masterminds.semver.v3.Version__Equal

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

theorem version.isValidDowngrade.wp_proof
    (hADV : version.allowedDowngradeVersion.spec (GF := GF) (hG := hG))
    (hEq : semver.Version.Equal.spec (GF := GF) (hG := hG)) :
    version.isValidDowngrade.spec (GF := GF) (hG := hG) := by
  intro vf vt df dt x y
  wp_start as ⟨Hf, Ht⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply (hADV vf df x) $$ [$Hf] as %r ⟨%Hrn, Hf, %orig, #Hr⟩
  (try wp_auto)
  wp_apply (hEq vt r dt DFrac.discard y _) $$ [$Hsp $Ht $Hr] as %b ⟨-, Ht, -⟩
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
