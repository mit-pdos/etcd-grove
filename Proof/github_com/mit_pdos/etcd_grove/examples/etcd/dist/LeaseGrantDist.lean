/-
`(*lessor).Grant(ctx, ttl)` at a member, monotone lease mode, by a client of a member at another machine, at the cluster view: an interim trust-boundary axiom
(`notes/etcd-dist-plan.md` §18.4). The real Go is translated; the cross-machine proof needs #24's S2 client
side, which retires it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__Grant
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantDist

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

/-- **`(*lessor).Grant(ctx, ttl)` at a member of an auth-off view, monotone lease mode** (#84 part 2,
group L, 2026-12-04: a theorem; until then an interim trust-boundary axiom). The in-process
`lessor.Grant.spec` at the table's entry: `leaseClientAt`'s `etcdAddrAt` gives the registration of
`LeaseGrant` at the view spec `etcdLeaseGrantSpecV (Γ.ls mid)` (`etcdSvc_leaseGrant_mono`), whose
caller's continuation is the success post. -/
theorem Lease_Grant_dist.wp_proof (wp_Grant : lessor.Grant.spec (GF := GF) (hG := hG)) :
    Lease_Grant_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid ctx cd ttl hlm hauth _ hcap
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, #HKR⟩ HΦ
  icases view.lessorRemote_of_leaseClientAt cl lp ep V Γ mid $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
    (view.etcdSvc_leaseGrant_mono Γ mid hauth hlm) $$ Hlc
  icases view.outMD_of_ctxOk ctx cd $$ Hctx with ⟨%om, #Hom⟩
  wp_apply (wp_Grant lp conn [ep]
      (GrpcSpec.md (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
        (etcdLeaseGrantSpecV (Gg := hG.goose_globalGS) (Γ.ls mid) Γ.kv))
      (fun (m : LeaseGrantRespM) =>
        (iprop(⌜m.id ≠ W64 0⌝ ∗ ∃ i : Nat, lease.leaseGrantedAt (Γ.ls mid) i m.id) : IProp GF))
      ctx om cd ttl) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iintro !>
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    · unfold etcdLeaseGrantSpecV
      iframe HKR
      isplitr
      · ipureintro; intro h; simp only; rw [hcap h]; unfold leaseTTLCapNs; first | rfl | decide | simp
      iintro %m %hm Hg
      isplitl []
      · ipureintro
        exact hm
      · iexact Hg
    · iintro !> %_
      itrivial
  icases Hres with (⟨%He, %m, %h, -, -, #Hid, #Httl, %hm, Hg⟩ | ⟨%He, -⟩)
  · iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro
      exact He
    iexists m
    iframe Hid Httl Hg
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
