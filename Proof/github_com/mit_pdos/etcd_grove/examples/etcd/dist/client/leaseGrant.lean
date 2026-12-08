/-
Proofs of `leaseGrant.spec`/`specMono`: the request timeout's context, `cli.Lease.Grant` at the member at
another machine (the drafts `etcd_dist.view.Lease_GrantLive_dist`, `Lease_Grant_dist`), the cancel.
Lean-first (no Rocq counterpart); #50 N9b (`notes/etcd-dist-n9b.md`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leaseGrant
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]

set_option maxHeartbeats 800000 in
theorem leaseGrant.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Grant_dist : Lease_GrantLive_dist.spec (GF := GF) (hG := hG)) :
    leaseGrant.spec (GF := GF) (hG := hG) := by
  intro π cl ep V Γ mid ttl hAs hauth hlm hinj
  wp_start as ⟨Hlt, #Hmc⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  icases leaseClientV_of_memberCli cl ep V Γ mid $$ Hmc with ⟨%lp, #Hlc⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAt at Hlc'
  icases Hlc' with ⟨-, -, #Hlf, -⟩
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  ihave #HlcL := leaseClientAtL_of_one cl lp ep V Γ mid $$ Hlc
  -- (#90) the auth-off grant's caller hands in its lease right at the view's KV names
  ihave #HKR : kvLeaseRight Γ.kv $$ []
  · sorry -- KV-DEP: Grant ripple
  wp_apply (wp_Grant_dist cl lp [ep] V Γ (· = mid) ctx cd ttl hlm hauth hinj) $$ [$Hlt]
    as %resp %err ⟨Hlt, Hres⟩
  · iframe #
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  icases Hres with (⟨%He, %m, #Hid, #Httl, %hm, %mid', %hmid, Hg⟩ | %He)
  · subst hmid
    ileft
    isplitl []
    · ipureintro
      exact He
    iexists m
    iframe Hid Httl Hg
    ipureintro
    exact hm
  · iright
    ipureintro
    exact He

set_option maxHeartbeats 800000 in
theorem leaseGrant.wp_proofMono
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Grant_dist : Lease_Grant_dist.spec (GF := GF) (hG := hG)) :
    leaseGrant.specMono (GF := GF) (hG := hG) := by
  intro π cl ep V Γ mid ttl hAs hauth hlm hinj
  wp_start as ⟨Hlt, #Hmc⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  icases leaseClientV_of_memberCli cl ep V Γ mid $$ Hmc with ⟨%lp, #Hlc⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAt at Hlc'
  icases Hlc' with ⟨-, -, #Hlf, -⟩
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  -- (#90) the auth-off grant's caller hands in its lease right at the view's KV names
  ihave #HKR : kvLeaseRight Γ.kv $$ []
  · sorry -- KV-DEP: Grant ripple
  wp_apply (wp_Grant_dist cl lp ep V Γ mid ctx cd ttl hlm hauth hinj) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  iexact Hres

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
