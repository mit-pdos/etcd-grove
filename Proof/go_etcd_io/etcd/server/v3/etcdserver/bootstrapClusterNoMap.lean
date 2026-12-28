/-
Proof of the nil-map variants of `bootstrapNewClusterNoWAL` and `bootstrapCluster` (`p2-su-mlaw`, 2026-12-24): `VerifyBootstrap`'s
error, returned.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__VerifyBootstrapNoMap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterNoMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrapNewClusterNoWAL.wp_proofNoMapErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hVB : config.ServerConfig.VerifyBootstrap.specNoMapErr Er (GF := GF) (hG := hG)) :
    bootstrapNewClusterNoWAL.specNoMapErr Er (GF := GF) (hG := hG) := by
  intro cfg prt hm
  wp_start
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply hVB cfg_ptr cfg hm $$ [] as %err He
  · iframe #
  ihave %Hne := hA.ne _ $$ He
  obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei => exact ⟨ei, rfl⟩
  wp_auto
  iapply HΦ
  iexact He

theorem bootstrapCluster.wp_proofNoMapErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hNew : bootstrapNewClusterNoWAL.specNoMapErr Er (GF := GF) (hG := hG)) :
    bootstrapCluster.specNoMapErr Er (GF := GF) (hG := hG) := by
  intro cfg prt hnc hm
  wp_start
  wp_auto
  rw [show decide (true = !cfg.NewCluster') = false by simp [hnc]]
  wp_auto
  rw [show decide (true = cfg.NewCluster') = true by simp [hnc]]
  wp_auto
  wp_apply (hNew cfg prt hm) as %c %err He
  ihave %Hne := hA.ne _ $$ He
  obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei => exact ⟨ei, rfl⟩
  wp_auto
  iapply HΦ
  iexact He

end proof

end EtcdGrove
end Perennial
