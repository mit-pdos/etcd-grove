/-
`MainDiscoveryLogger(d, i, lg)` and `MainDiscovery(d, i)`, generic in the `MainDeploymentLogger` call, as `MainDeploymentRun.lean` for the
members: the no-crash proof and the crash one hand it different resources. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__DiscoveryService
public import Spec.go_uber_org.zap.NewNop
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentRun

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- A well-formed deployment's discovery service is a well-formed deployment of its own, with no discovery service. -/
theorem _root_.Perennial.EtcdGrove.etcd_dist.Deployment.WellFormed.discoveryService {d : Deployment} (h : d.WellFormed)
    (hd : d.discovery ≠ []) : d.discoveryService.WellFormed := ⟨(h.2 hd).1, fun h => absurd rfl h⟩

/-- **`MainDiscoveryLogger(d, i, lg)`, generic in its `MainDeploymentLogger` call** `hMDL`, at the discovery service's cluster. -/
theorem MainDiscoveryLogger.wp_proofRunR
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_DS : Deployment.DiscoveryService.spec (GF := GF) (hG := hG))
    (R : IProp GF) (g : GoString → IProp GF) (σ0 : GMap GoString Bool)
    (v : deployment.Deployment) (d : Deployment) (i : Nat) (lg : Loc) (Hfips : crypto.fips140.GodebugFips140Off)
    (hMDL : ∀ v' : deployment.Deployment, d.WellFormed →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v' d.discoveryService ∗ ownInitLb g σ0 ∗ R }}
        (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
          (Val #v')) (Val #(W64 i))) (Val #lg))
      {{ RET #(); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗ ownInitLb g σ0 ∗ R }}
      (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDiscoveryLogger))
        (Val #v)) (Val #(W64 i))) (Val #lg))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hzlg, Htok, #Hrepr, Hown, HR⟩
  ihave #Pdep : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (wp_WellFormed v d Hfips) $$ [] as %err %Herr
  · iframe #
  cases err with
  | ok ei => wp_auto; iapply HΦ; itrivial
  | nil =>
  (try wp_auto)
  wp_apply (wp_DS v d) $$ [] as %v' #Hrepr'
  · iframe #
  (try wp_auto)
  wp_apply (hMDL v' (Herr rfl)) $$ [Htok Hown HR]
  · iframe; iframe #
  (try wp_auto)
  iapply HΦ; itrivial

/-- **`MainDiscovery(d, i)`, generic in the `MainDiscoveryLogger` call**, at `zap.NewNop()`'s logger. -/
theorem MainDiscovery.wp_proofRunR
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (R : IProp GF) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) (v : deployment.Deployment) (d : Deployment) (i : Nat)
    (hMDL : ∀ lg : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗ ownInitLb g σ0 ∗ R }}
        (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDiscoveryLogger))
          (Val #v)) (Val #(W64 i))) (Val #lg))
      {{ RET #(); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        threadTok ∗ deploymentRepr (GF := GF) v d ∗ ownInitLb g σ0 ∗ R }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDiscovery)) (Val #v))
        (Val #(W64 i)))
    {{ RET #(); True }} := by
  wp_start as ⟨Htok, #Hrepr, Hown, HR⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlgz
  (try wp_auto)
  wp_apply (hMDL lg) $$ [Htok Hown HR]
  · iframe; iframe #
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
