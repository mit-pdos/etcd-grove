/-
`(*lessor).Grant(ctx, ttl)` at a member, revocable lease mode, by a client of a member at another machine, at the cluster view: an interim trust-boundary axiom
(`notes/etcd-dist-plan.md` §18.4). The real Go is translated; the cross-machine proof needs #24's S2 client
side, which retires it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__Grant
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantLiveDist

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

/-- **`(*lessor).Grant(ctx, ttl)` by a client of members' endpoints, auth-off view, revocable lease
mode** (#84 part 2, group L, 2026-12-04: a theorem; until then an interim trust-boundary axiom;
2026-12-07: of several endpoints). The in-process `lessor.Grant.spec` at `leaseGrantLiveM Γ M`, which
every admitted member's table entry `etcdLeaseGrantSpecLiveV (Γ.ls mid)` (`etcdSvc_leaseGrant_live`) is
weaker than (`leaseGrantLiveM_le`, `leaseRegs_of_members`). -/
theorem Lease_GrantLive_dist.wp_proof (wp_Grant : lessor.Grant.spec (GF := GF) (hG := hG)) :
    Lease_GrantLive_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp eps V Γ M ctx cd ttl oτ hlm hauth _ hcap
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, #HKR, #Hτ⟩ HΦ
  icases view.lessorRemote_of_leaseClientAtL cl lp eps V Γ M $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, -, #Hms⟩
  ihave #Hreg := view.leaseRegs_of_members (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
    eps Γ M go!"/etcdserverpb.Lease/LeaseGrant"
    (fun mid => etcdLeaseGrantSpecLiveV (Gg := hG.goose_globalGS) (Γ.ls mid) Γ.kv)
    (view.leaseGrantLiveM (hG := hG) Γ M)
    (fun mid _ => view.etcdSvc_leaseGrant_live Γ mid hauth hlm)
    (fun mid hM req Φ' => view.leaseGrantLiveM_le Γ M mid hM req Φ') $$ Hms
  icases view.outMD_of_ctxOk ctx cd $$ Hctx with ⟨%om, #Hom⟩
  wp_apply (wp_Grant lp conn eps
      (GrpcSpec.md (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) (view.leaseGrantLiveM Γ M))
      (fun (m : LeaseGrantRespM) =>
        (iprop(⌜m.id ≠ W64 0⌝ ∗ ∃ mid : w64, ⌜M mid⌝ ∗ ∃ (i : Nat) (l : Loc),
          lease.leaseLiveFrom (Γ.ls mid) i m.id l ∗ lease.leaseReqIs (Γ.ls mid) m.id ttl ∗
          grantedOnceK Γ.kv m.id ∗ revokeTokK Γ.kv m.id ∗
          (∀ τ0 : Nat, ⌜oτ = some τ0⌝ -∗ validUntilK Γ.kv m.id (promiseUntilK ((τ0 : Nat) : Rat) m.ttl))) : IProp GF))
      ctx om cd ttl) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iintro !>
    inext
    unfold attemptPre
    iintro %md -
    simp only [GrpcSpec.md]
    isplitr
    · unfold view.leaseGrantLiveM
      iframe HKR
      isplitl []
      · ipureintro
        exact hcap
      isplitl []
      · ipureintro
        rfl
      iexists oτ
      iframe Hτ
      iintro %m %hm Hg Hgo Hrt Hv
      isplitl []
      · ipureintro
        exact hm
      · icases Hg with ⟨%mid, %hM, %i, %l, HA, HB⟩
        iexists mid
        isplitl []
        · ipureintro
          exact hM
        iexists i, l
        iframe HA HB Hgo Hrt Hv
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
