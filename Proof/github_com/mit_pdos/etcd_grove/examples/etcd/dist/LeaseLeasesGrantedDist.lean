/-
`(*lessor).Leases(ctx)` at a member, monotone lease mode, by a client of a member at another machine, at the cluster view: an interim trust-boundary axiom
(`notes/etcd-dist-plan.md` §18.4). The real Go is translated; the cross-machine proof needs #24's S2 client
side, which retires it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__Leases
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseLeasesGrantedDist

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

/-- **`(*lessor).Leases(ctx)` at a member of an auth-off view, monotone lease mode, with grants handed in**
(#84 part 2, group L, 2026-12-04: a theorem; until then an interim trust-boundary axiom). The in-process
`lessor.Leases.spec` at the table's entry, the member's `etcdLeaseLeasesSpecW (Γ.ls mid)`
(`etcdSvc_leaseLeases_mono`), with the caller's grants `G`. -/
theorem Lease_LeasesGranted_dist.wp_proof (wp_Leases : lessor.Leases.spec (GF := GF) (hG := hG)) :
    Lease_LeasesGranted_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid ctx cd G hlm hauth _
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, #HG⟩ HΦ
  icases view.lessorRemote_of_leaseClientAt cl lp ep V Γ mid $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
    (view.etcdSvc_leaseLeases_mono Γ mid hauth (by rw [hlm]; decide)) $$ Hlc
  icases view.outMD_of_ctxOk ctx cd $$ Hctx with ⟨%om, #Hom⟩
  wp_apply (wp_Leases lp conn [ep]
      (GrpcSpec.md (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse)
        (etcdLeaseLeasesSpecW (Γ.ls mid)))
      (fun (m : LeaseLeasesRespM) => (iprop(⌜m.ids.Nodup ∧ ∀ id ∈ G, id ∈ m.ids⌝) : IProp GF))
      ctx om cd) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iintro !>
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    · unfold etcdLeaseLeasesSpecW
      iexists G
      iframe HG
      iintro %m %hm
      ipureintro
      exact hm
    · iintro !> %_
      itrivial
  icases Hres with (⟨%He, %m, %h, %sl, -, -, #Hls, Hsl, %hm⟩ | ⟨%He, -⟩)
  · iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro
      exact He
    iexists m.ids, sl
    iframe Hls Hsl
    ipureintro
    exact hm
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
