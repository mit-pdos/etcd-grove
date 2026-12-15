/-
The member that receives the fresh grant must omit the revoked lease in the subsequent listing.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.catchupMissing
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.listed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leaseList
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

set_option maxHeartbeats 1300000 in
theorem catchupMissing.wp_proof
    (hgone : grantMissingLaw (GF := GF) (hG := hG))
    (wp_barrier : leaseGrant.specBarrier (GF := GF) (hG := hG))
    (wp_leaseList : leaseList.specLive (GF := GF) (hG := hG))
    (wp_listed : listed.spec (GF := GF) (hG := hG)) :
    catchupMissing.spec (GF := GF) (hG := hG) := by
  intro π cl ep V Γ mid id P hAs hauth hlm hinj hg ha
  wp_start as ⟨Hlt, #Hmc, #HKR, #HP⟩
  (try wp_auto)
  wp_apply (wp_barrier cl ep V Γ mid (W64 1) P hAs hauth hlm hinj) $$ [$Hlt]
    as %g %gerr ⟨Hlt,Hg⟩
  · iframe #
  icases Hg with (⟨%Hgerr, %m, -, Hpast⟩ | %Hfail)
  rotate_left
  · cases gerr with
    | nil => exact absurd rfl Hfail
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hgerr
  icases hgone _ _ hlm P id m.id hg ha $$ Hpast with ⟨%j, #Hlb, #Hgone⟩
  (try wp_auto)
  wp_apply (wp_leaseList cl ep V Γ mid j hAs hauth hlm hinj) $$ [$Hlt]
    as %ls %lerr ⟨Hlt,Hls⟩
  · iframe #
  icases Hls with (⟨%Hlerr, %ids, %sl, %k, #Hslf, Hsl, %Hjk, #Hids⟩ | %Hfail)
  · subst Hlerr
    imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
    imod Hgone $$ %k %ids %Hjk Hids with %hout
    (try wp_auto)
    wp_apply (wp_listed ls sl ids id) $$ []
    · iframe #
    rw [decide_eq_false hout]
    (try wp_auto)
    iapply HΦ; iframe Hlt
  · cases lerr with
    | nil => exact absurd rfl Hfail.1
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
