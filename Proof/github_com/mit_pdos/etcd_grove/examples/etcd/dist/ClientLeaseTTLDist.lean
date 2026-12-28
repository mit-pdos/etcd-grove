/-
`(*lessor).TimeToLive(ctx, id)` (no options) at a member (view-free), by a client of a member at another machine, at the cluster view: an interim trust-boundary axiom
(`notes/etcd-dist-plan.md` §18.4). The real Go is translated; the cross-machine proof needs #24's S2 client
side, which retires it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__TimeToLive
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientLeaseTTLDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace view

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- No lease option (as `etcd_authlease.leaseOptsAt_nil`). -/
private theorem leaseOptsAt_nil_v : ⊢ leaseOptsAt (GF := GF) slice.nil [] := by
  iunfold leaseOptsAt
  iexists ([] : List GoFunc)
  isplitl
  · iapply ownSlice_nil
  isplitl
  · ipureintro; rfl
  imodintro
  iintro %i %f %g %Hf %Hg
  simp at Hf

/-- **`(*lessor).TimeToLive(ctx, id)` at a member of an auth-off view, any lease mode** (#84 part 2, group
L, 2026-12-04: a theorem; until then an interim trust-boundary axiom). The in-process
`lessor.TimeToLive.spec` at the table's entry `etcdLeaseTTLSpecV` (`etcdSvc_leaseTTL`): the reply is about
the asked lease. -/
theorem Client_LeaseTimeToLive_dist.wp_proof
    (wp_TimeToLive : lessor.TimeToLive.spec (GF := GF) (hG := hG)) :
    Client_LeaseTimeToLive_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid ci cd id hauth
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce⟩ HΦ
  icases view.lessorRemote_of_leaseClientAt cl lp ep V Γ mid $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
    (view.etcdSvc_leaseTTL Γ mid hauth) $$ Hlc
  icases view.outMD_of_ctxOk ci cd $$ Hctx with ⟨%om, #Hom⟩
  ihave Hopts := leaseOptsAt_nil_v (GF := GF)
  wp_apply (wp_TimeToLive lp conn [ep]
      (GrpcSpec.md (Req := pbLeaseTimeToLiveRequestU) (Rep := pbLeaseTimeToLiveResponse)
        (etcdLeaseTTLSpecV (GF := GF)))
      (fun (m : LeaseTTLRespM) => (iprop(⌜m.id = id⌝) : IProp GF))
      ci om cd id slice.nil []) $$ [$Hlt $Hopts] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iintro !>
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    · unfold etcdLeaseTTLSpecV
      iintro %m %hm
      ipureintro
      exact hm
    · iintro !> %_
      itrivial
  icases Hres with (⟨%He, %m, %h, %ks, -, -, #Hid, -, -, -, %hm⟩ | ⟨%He, -⟩)
  · iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro
      exact He
    rw [← hm]
    iexact Hid
  · iapply HΦ
    iframe Hlt
    iright
    ipureintro
    exact ⟨He.1, He.2.2⟩

end proof

end view
end etcd_dist
end EtcdGrove
end Perennial
