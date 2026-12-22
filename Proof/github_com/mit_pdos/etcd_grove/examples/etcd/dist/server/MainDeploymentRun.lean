/-
`MainDeploymentLogger`'s and `MainDeployment`'s runs, generic in what member `i`'s `MainLogger` call is given (P4-12):
the start's resources an abstract `R`, available once the deployment is well formed, and the `MainLogger` call a
hypothesis at every configuration `cv`. `MainDeploymentLogger.wp_proof` and `MainDeployment.wp_proof` are their
instances at the start's share; the member's crash boot (P4, `crash/MemberCrashBoot.lean`) their instances at a
generation's resources, the call by `MainLogger.wp_proofRunC` at `K = true`. A defs module (no `wp_proof`), so that the
defs-tier crash boot can use them.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeployment
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ConfigOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Spec.go_uber_org.zap.NewNop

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

/-- **`MainDeploymentLogger(d, i, lg)`, generic in the `MainLogger` call** (P4-12): as
`MainDeploymentLogger.wp_proof`, the start's resources `R` (given once `d` is well formed) handed to the call
`hML`. -/
theorem MainDeploymentLogger.wp_proofRunR
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_ConfigOf : ConfigOf.spec (GF := GF) (hG := hG))
    (R : IProp GF) (v : deployment.Deployment) (d : Deployment) (i : Nat) (m : Member) (lg : Loc)
    (Hm : d.members[i]? = some m) (Hfips : crypto.fips140.GodebugFips140Off)
    (hML : ∀ cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config, d.WellFormed →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗ R }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
          (Val #lg))
      {{ RET #(); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗ (⌜d.WellFormed⌝ -∗ R) }}
      (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
        (Val #v)) (Val #(W64 i))) (Val #lg))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hzlg, Htok, #Hrepr, HR⟩
  ihave #Pdep : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (wp_WellFormed v d Hfips) $$ [] as %err %Herr
  · iframe #
  cases err with
  | ok ei =>
    -- the check failed: return
    repeat' (first
      | wp_if_destruct
      | wp_auto)
    iapply HΦ; itrivial
  | nil =>
  have Hd : d.WellFormed := Herr rfl
  obtain ⟨-, -, -, hlen, -⟩ := Hd.members
  have hi : i < d.members.length := (List.getElem?_eq_some_iff.1 Hm).1
  have hlen64 : d.members.length ≤ typed.maxMembers := hlen
  have hlen1000 : d.members.length ≤ 1000 := by unfold typed.maxMembers at hlen; exact hlen
  iunfold deploymentRepr at Hrepr
  icases Hrepr with ⟨#Hmem, %Htok', %Hcfg, #Hwl, %ss, #Hnd, #Hns⟩
  ihave %Hsl := ownSlice_len $$ Hmem
  have hsl := Hsl.1
  rw [List.length_map] at hsl
  repeat' (first
    | wp_if_destruct
    | wp_auto)
  -- `i < 0` and `i >= len(d.Members)` are false: `i` is a member's index, below `typed.maxMembers`
  · exfalso; word
  · exfalso; word
  -- `MainLogger(ConfigOf(d, i), lg)`
  wp_apply (wp_ConfigOf v d i m Hm hlen64) $$ [] as %cv #Hcv
  · iunfold deploymentRepr
    isplitr; · iexact Hmem
    isplitr; · ipureintro; exact Htok'
    isplitr; · ipureintro; exact Hcfg
    isplitr; · iexact Hwl
    iexists ss
    isplitr; · iexact Hnd
    iexact Hns
  (try wp_auto)
  ihave HR' := HR $$ %Hd
  wp_apply (hML cv Hd) $$ [Htok HR']
  · iframe; iframe #
  (try wp_auto)
  iapply HΦ; itrivial

/-- **`MainDeployment(d, i)`, generic in the `MainDeploymentLogger` call** (P4-12): as `MainDeployment.wp_proof`,
the resources `R` handed to the call `hMDL` at `zap.NewNop()`'s logger. -/
theorem MainDeployment.wp_proofRunR
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (R : IProp GF) (v : deployment.Deployment) (d : Deployment) (i : Nat)
    (hMDL : ∀ lg : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗ R }}
        (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
          (Val #v)) (Val #(W64 i))) (Val #lg))
      {{ RET #(); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        threadTok ∗ deploymentRepr (GF := GF) v d ∗ R }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeployment)) (Val #v))
        (Val #(W64 i)))
    {{ RET #(); True }} := by
  wp_start as ⟨Htok, #Hrepr, HR⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlgz
  (try wp_auto)
  wp_apply (hMDL lg) $$ [Htok HR]
  · iframe; iframe #
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
