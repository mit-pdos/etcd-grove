/-
`(*lessor).Leases(ctx)` at member `mid`, auth on, revocable mode, at the cluster view (F7, `notes/etcd-dist-f7.md`):
proved over the client's generic `lessor.Leases.spec` (#98, 2026-12-19; until then an interim trust-boundary axiom).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseLeasesOnDist
public import Spec.go_etcd_io.etcd.client.v3.lessor__Leases
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientLeaseR

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode authon in
/-- **`Lease_LeasesOn_dist`** (#98, 2026-12-19; until then an interim axiom, reviewed `f7-c.md`, `f7-rerev-c.md`):
the client's generic `Leases` (`lessor.Leases.spec`) over the connection `leaseUserAt`'s token fact names
(`leaseUserAt_connR`), at member `mid`'s entry `etcdLeaseLeasesSpecVOn` (the auth-on table's in the revocable mode,
`etcdSvcOn_leaseLeasesR`), each attempt's precondition the entry's `_D` direction with the attempt's token fact
taken in the reply's continuation (`etcdLeaseLeasesSpecVOn_Datt`), which is under `|={⊤}=>` and eliminated after
the call. The member names' injectivity is not used. -/
theorem Lease_LeasesOn_dist.wp_proof (wp_Leases : lessor.Leases.spec (GF := GF) (hG := hG)) :
    Lease_LeasesOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid cfg n₀ ctx cd om _ _ hauth hlm ho
  iintro %Φ ⟨#Pc, Hlt, Huc, Hom, Hctx, Hce, #Hn⟩ HΦ
  iunfold callerSupplied at Huc
  ihave ⟨%conn, #Hrem, #Hat, #Ha⟩ := leaseUserAt_connR cl lp ep V Γ mid cfg hauth $$ Huc
  ihave #Hreg := isGrpcRpcMd_on_of_addr (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse) ep
    go!"/etcdserverpb.Lease/LeaseLeases" Γ mid hauth (etcdLeaseLeasesSpecVOn (GF := GF) Γ mid) false
    (etcdSvcOn_leaseLeasesR Γ mid hlm) $$ Ha
  iapply wp_fupd
  wp_apply (wp_Leases lp conn [ep] (etcdLeaseLeasesSpecVOn (GF := GF) Γ mid)
      (fun r => iprop(|={⊤}=> leasesPostD Γ mid (principalOf cfg) n₀ r)) ctx om cd)
    $$ [Hlt Hom Hctx Hce] as %resp %err ⟨Hlt, Hres⟩
  · iframe Hlt Hom Hctx Hce
    iframe #
    imodintro
    inext
    unfold attemptPre
    iintro %md #Hmd
    iapply (etcdLeaseLeasesSpecVOn_Datt Γ mid (principalOf cfg) om ho conn md n₀ (fun _ => iprop(True)))
    isplitl []
    · imodintro; iintro %_; itrivial
    isplitl []
    · iunfold attTokV; iframe Hat Hmd
    iexact Hn
  icases Hres with (⟨%He, %m, %h, %sl, -, -, #Hls, Hsl, Hq⟩ | ⟨%He, -⟩)
  · imod Hq with Hq
    iunfold leasesPostD at Hq
    icases Hq with ⟨%n, %hn, #Hpub, Hc⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m.ids, sl, n
    iframe Hls Hsl Hpub Hc
    ipureintro; exact hn
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact ⟨He.1, He.2.2⟩

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
