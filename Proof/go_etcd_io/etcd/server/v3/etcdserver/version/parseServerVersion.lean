/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/parseServerVersion.lean` (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.parseServerVersion
public import Spec.github_com.Masterminds.semver.v3.StrictNewVersion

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

theorem version.parseServerVersion.wp_proof
    (hTP : strings.TrimPrefix.spec (GF := GF) (hG := hG))
    (hS : semver.StrictNewVersion.spec (GF := GF) (hG := hG)) :
    version.parseServerVersion.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_apply (hTP s go!"v") $$ [$Hstr]
  (try wp_auto)
  wp_apply (hS _) $$ [$Hsp] as %v %err Hr
  (try wp_auto)
  iapply HΦ
  iexact Hr

end proof

end EtcdGrove
end Perennial
