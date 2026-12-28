/-
`(*lessor).Leases(ctx)` at a member, any lease mode (view-free), by a client of a member at another machine, at the cluster view: an interim trust-boundary axiom
(`notes/etcd-dist-plan.md` §18.4). The real Go is translated; the cross-machine proof needs #24's S2 client
side, which retires it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__Leases
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientLeaseLeasesDist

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

/-- **`(*lessor).Leases(ctx)` at a member of an auth-off view, any lease mode** (#84 part 2, group L,
2026-12-04: a theorem; until then an interim trust-boundary axiom). The in-process `lessor.Leases.spec` at
the table's entry: in the revocable mode `etcdLeaseLeasesSpecLiveV (Γ.ls mid)`'s second arm (no bound
handed in, ids distinct), in the monotone mode the member's `etcdLeaseLeasesSpecW (Γ.ls mid)` with no grant handed in, in mode `none`
`etcdLeaseLeasesSpecAnyW` (#84 part 2 T2). -/
theorem Client_LeaseLeases_dist.wp_proof (wp_Leases : lessor.Leases.spec (GF := GF) (hG := hG)) :
    Client_LeaseLeases_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid ci cd hauth
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce⟩ HΦ
  icases view.lessorRemote_of_leaseClientAt cl lp ep V Γ mid $$ Hlc with ⟨%conn, #Hrem⟩
  icases view.outMD_of_ctxOk ci cd $$ Hctx with ⟨%om, #Hom⟩
  by_cases hlm : Γ.kv.lm = .revocable
  · ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
      (view.etcdSvc_leaseLeases_live Γ mid hauth hlm) $$ Hlc
    wp_apply (wp_Leases lp conn [ep]
        (GrpcSpec.md (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse)
          (etcdLeaseLeasesSpecLiveV (Gg := hG.goose_globalGS) (Γ.ls mid)))
        (fun (m : LeaseLeasesRespM) => (iprop(⌜m.ids.Nodup⌝) : IProp GF))
        ci om cd) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
    · iframe #
      iintro !>
      inext
      unfold attemptPre
      iintro %md -
      simp only [GrpcSpec.md]
      isplitr
      · unfold etcdLeaseLeasesSpecLiveV
        iright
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
  · by_cases hmono : Γ.kv.lm = .mono
    · ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
        (view.etcdSvc_leaseLeases_mono Γ mid hauth hmono) $$ Hlc
      wp_apply (wp_Leases lp conn [ep]
          (GrpcSpec.md (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse)
            (etcdLeaseLeasesSpecW (Γ.ls mid)))
          (fun (m : LeaseLeasesRespM) => (iprop(⌜m.ids.Nodup⌝) : IProp GF))
          ci om cd) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
      · iframe #
        iintro !>
        inext
        unfold attemptPre
        iintro %md -
        simp only [GrpcSpec.md]
        isplitr
        · unfold etcdLeaseLeasesSpecW
          iexists ([] : List w64)
          isplitl []
          · iapply BigSepL.bigSepL_nil.2
            iempintro
          iintro %m %hm
          ipureintro
          exact hm.1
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
    · have hnone : Γ.kv.lm = .none := by
        cases h : Γ.kv.lm <;> simp_all
      ihave #Hreg := view.leaseReg_of_leaseClientAt cl lp ep V Γ mid _ _
        (view.etcdSvc_leaseLeases_none Γ mid hauth hnone) $$ Hlc
      wp_apply (wp_Leases lp conn [ep]
          (GrpcSpec.md (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse)
            (etcdLeaseLeasesSpecAnyW (GF := GF)))
          (fun (m : LeaseLeasesRespM) => (iprop(⌜m.ids.Nodup⌝) : IProp GF))
          ci om cd) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
      · iframe #
        iintro !>
        inext
        unfold attemptPre
        iintro %md -
        simp only [GrpcSpec.md]
        isplitr
        · unfold etcdLeaseLeasesSpecAnyW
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
