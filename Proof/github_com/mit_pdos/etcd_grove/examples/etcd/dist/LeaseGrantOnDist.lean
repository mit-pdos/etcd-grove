/-
`(*lessor).Grant(ctx, ttl)` at member `mid`, auth on, revocable mode, at the cluster view (F7, `notes/etcd-dist-f7.md`):
proved over the client's generic `lessor.Grant.spec` (#98, 2026-12-19; until then an interim trust-boundary axiom).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantOnDist
public import Spec.go_etcd_io.etcd.client.v3.lessor__Grant
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientLeaseW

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
/-- **`Lease_GrantOn_dist`** (#98, 2026-12-19; until then an interim axiom, reviewed `f7-c.md`, `f7-rerev-c.md`):
the client's generic `Grant` (`lessor.Grant.spec`) at the one endpoint's registration of `etcdSvcOn`'s `LeaseGrant`
entry at member `mid` (`isGrpcRpcsMd_oneW`), each attempt's precondition the entry's `_D` direction with the attempt's
token fact (C1's `userTokAt`, `leaseUserAt_connW`) taken in the update and in the reply's continuation
(`etcdLeaseGrantSpecVOn_Datt`), which is under `|={⊤}=>` and eliminated after the call. -/
theorem Lease_GrantOn_dist.wp_proof (wp_Grant : lessor.Grant.spec (GF := GF) (hG := hG)) :
    Lease_GrantOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid cfg γR L₀ n₀ ctx cd om ttl Q _hau _hls hauth hlm hr ho
  iintro %Φ ⟨#Pc, Hlt, Huc, Hom, Hctx, Hce, #HL0, #Hn, #Hau⟩ HΦ
  ihave Huc := callerSupplied_elim (leaseUserAt cl lp ep V Γ mid cfg) $$ Huc
  ihave ⟨%conn, #Hrem, #Hat, #Ha⟩ := leaseUserAt_connW cl lp ep V Γ mid cfg hauth $$ Huc
  iapply wp_fupd
  wp_apply (wp_Grant lp conn [ep] (etcdLeaseGrantSpecVOn (GF := GF) Γ mid)
      (fun m => iprop(|={⊤}=> grantPostD Γ mid (principalOf cfg) n₀ ttl Q m)) ctx om cd ttl)
      $$ [Hlt Hom Hctx Hce] as %resp %err ⟨Hlt, Hres⟩
  · iframe Hlt Hrem Hom Hctx Hce
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_oneW (Req := pbLeaseGrantRequestU) (Rep := pbLeaseGrantResponse) ep
        go!"/etcdserverpb.Lease/LeaseGrant" Γ mid hauth _ false (etcdSvcOn_leaseGrantW Γ mid hlm))
      iexact Ha
    imodintro
    inext
    unfold attemptPre
    iintro %md #Hmd
    iapply (etcdLeaseGrantSpecVOn_Datt Γ mid γR hr (principalOf cfg) om ho conn md ttl L₀ n₀ Q
      (fun _ => iprop(True)))
    isplitl []
    · imodintro; iintro %_; itrivial
    isplitl []
    · iunfold attTokV; iframe Hat Hmd
    iframe HL0 Hn Hau
  icases Hres with (⟨%He, %m, %h, -, -, #Hid, #Httl, Hg⟩ | ⟨%He, -⟩)
  · imod Hg with Hg
    iunfold grantPostD at Hg
    icases Hg with ⟨%Hz, HQ, Hc⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hid Httl HQ Hc
    ipureintro; exact Hz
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
