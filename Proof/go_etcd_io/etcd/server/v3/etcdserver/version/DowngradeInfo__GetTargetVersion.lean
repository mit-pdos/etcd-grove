/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/DowngradeInfo__GetTargetVersion.lean` (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo__GetTargetVersion
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Proof.github_com.Masterminds.semver.v3.MustParsePure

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

theorem version.DowngradeInfo.GetTargetVersion.wp_proof
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG)) :
    version.DowngradeInfo.GetTargetVersion.spec (GF := GF) (hG := hG) := by
  intro d tv en x hx
  wp_start as #Hd
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  iStructNamed Hd
  wp_auto
  wp_apply (hMP tv) $$ [$Hsp] as %r Hr
  icases Hr with (⟨%v, %x', %hr, #Hv, %hx'⟩ | %hn)
  · obtain ⟨rfl, hv⟩ := hr
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    (try wp_auto)
    iapply HΦ
    iframe Hv
    ipureintro; exact hv
  · exact absurd (hx.symm.trans hn.1) (by simp)

end proof

end EtcdGrove
end Perennial
