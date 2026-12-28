/-
`(*lessor).Leases(ctx)` at a member, revocable lease mode, by a client of a member at another machine, at the cluster view: an interim trust-boundary axiom
(`notes/etcd-dist-plan.md` §18.4). The real Go is translated; the cross-machine proof needs #24's S2 client
side, which retires it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__Leases
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseLeasesLiveDist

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

/-- **`(*lessor).Leases(ctx)` at a member of an auth-off view, revocable lease mode, at a lower bound of
the lessor's history** (#84 part 2, group L, 2026-12-04: a theorem; until then an interim trust-boundary
axiom). The in-process `lessor.Leases.spec` at the table's entry `etcdLeaseLeasesSpecLiveV (Γ.ls mid)`
(`etcdSvc_leaseLeases_live`), its first arm, the member's live spec, at the caller's bound. -/
theorem Lease_LeasesLive_dist.wp_proof (wp_Leases : lessor.Leases.spec (GF := GF) (hG := hG)) :
    Lease_LeasesLive_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid ctx cd n hlm hauth _
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, #Hlb⟩ HΦ
  icases view.lessorRemote_of_leaseClientAt cl lp ep V Γ mid $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
    (view.etcdSvc_leaseLeases_live Γ mid hauth hlm) $$ Hlc
  icases view.outMD_of_ctxOk ctx cd $$ Hctx with ⟨%om, #Hom⟩
  wp_apply (wp_Leases lp conn [ep]
      (GrpcSpec.md (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse)
        (etcdLeaseLeasesSpecLiveV (Gg := hG.goose_globalGS) (Γ.ls mid)))
      (fun (m : LeaseLeasesRespM) =>
        (iprop(∃ j : Nat, ⌜n ≤ j⌝ ∗ lease.leaseIdsAt (Γ.ls mid) j m.ids) : IProp GF))
      ctx om cd) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iintro !>
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    · unfold etcdLeaseLeasesSpecLiveV
      ileft
      unfold etcdLeaseLeasesSpecLiveW
      iexists n
      iframe Hlb
      iintro %m Hm
      iexact Hm
    · iintro !> %_
      itrivial
  icases Hres with (⟨%He, %m, %h, %sl, -, -, #Hls, Hsl, ⟨%j, %hj, Hids⟩⟩ | ⟨%He, -⟩)
  · iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro
      exact He
    iexists m.ids, sl, j
    iframe Hls Hsl Hids
    ipureintro
    exact hj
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
