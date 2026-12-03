/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/IsValidClusterVersionChange.lean`
(recover-proof, 2026-12-03). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.IsValidClusterVersionChange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.isValidDowngrade
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan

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

theorem version.IsValidClusterVersionChange.wp_proof
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hLt : semver.Version.LessThan.spec (GF := GF) (hG := hG))
    (hIVD : version.isValidDowngrade.spec (GF := GF) (hG := hG)) :
    version.IsValidClusterVersionChange.spec (GF := GF) (hG := hG) := by
  intro vf vt df dt x y
  wp_start as ⟨Hf, Ht⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply (hMaj vf df x) $$ [$Hsp $Hf] as Hf
  (try wp_auto)
  wp_apply (hMin vf df x) $$ [$Hsp $Hf] as Hf
  (try wp_auto)
  wp_apply (hNew _ _ _ _ _) $$ [$Hsp] as %nf ⟨%Hnf, %origf, #Hnfx⟩
  (try wp_auto)
  wp_apply (hMaj vt dt y) $$ [$Hsp $Ht] as Ht
  (try wp_auto)
  wp_apply (hMin vt dt y) $$ [$Hsp $Ht] as Ht
  (try wp_auto)
  wp_apply (hNew _ _ _ _ _) $$ [$Hsp] as %nt ⟨%Hnt, %origt, #Hntx⟩
  (try wp_auto)
  wp_apply (hIVD nf nt DFrac.discard DFrac.discard _ _) $$ [$Hnfx $Hntx] as %b ⟨-, -⟩
  (try wp_auto)
  wp_if_destruct
  all_goals (try (iapply HΦ; iframe; done))
  wp_apply (hMaj nf DFrac.discard _) $$ [$Hsp $Hnfx] as -
  (try wp_auto)
  wp_apply (hMaj nt DFrac.discard _) $$ [$Hsp $Hntx] as -
  (try wp_auto)
  wp_if_destruct
  all_goals (try (iapply HΦ; iframe; done))
  wp_apply (hLt nf nt DFrac.discard DFrac.discard _ _) $$ [$Hsp $Hnfx $Hntx] as ⟨-, -⟩
  (try wp_auto)
  wp_if_destruct <;> (iapply HΦ; iframe)

end proof

end EtcdGrove
end Perennial
