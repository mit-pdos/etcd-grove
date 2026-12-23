/-
A new grant through the first member orders a subsequent local listing after a
revocation seen by the final member. The same lower bound is available on each
attempt, including retries after a lost response.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.catchupMissing
public import Spec.go_etcd_io.etcd.client.v3.lessor__Grant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec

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
open etcd_dist etcd_dist.view go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]


set_option maxHeartbeats 1400000 in
theorem leaseGrant.wp_proofBarrier
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Grant : lessor.Grant.spec (GF := GF) (hG := hG))
    (hentry : grantBarrierEntry (GF := GF) (hG := hG)) :
    leaseGrant.specBarrier (GF := GF) (hG := hG) := by
  intro π cl ep V Γ mid ttl P hAs hauth hlm hinj
  wp_start as ⟨Hlt, #Hmc, #HKR, #HP⟩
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
  icases view.lessorRemote_of_leaseClientAt cl lp ep V Γ mid $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
    (view.etcdSvc_leaseGrant_live Γ mid hauth hlm) $$ Hlc
  icases view.outMD_of_ctxOk ctx cd $$ Hctx with ⟨%om, #Hom⟩
  wp_apply (wp_Grant lp conn [ep]
      (GrpcSpec.md (Req := pbLeaseGrantRequestU) (Rep := pbLeaseGrantResponse)
        (etcdLeaseGrantSpecLiveV (Gg := hG.goose_globalGS) (Γ.ls mid) Γ.kv))
      (fun m => grantPast (Γ.ls mid) Γ.kv P m.id) ctx om cd ttl) $$ [$Hlt]
    as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iintro !>
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    · iapply hentry
      iunfold leaseGrantBarrierV
      iframe HKR
      isplitr
      · ipureintro; rfl
      iexists P; iframe HP
      iintro %m Hg; iexact Hg
    · iintro !> %_
      itrivial
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  icases Hres with (⟨%He, %m, %h, -, -, #Hid, -, Hfloor⟩ | ⟨%He, -⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iexists m; iframe Hid Hfloor
  · iright
    ipureintro; exact He.1

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
