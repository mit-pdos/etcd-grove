/-
`(*lessor).Revoke(ctx, id)` at member `mid`, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`): proved over
the client's generic `lessor.Revoke.spec` (#98, 2026-12-19; until then an interim trust-boundary axiom). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseRevokeOnDist
public import Spec.go_etcd_io.etcd.client.v3.lessor__Revoke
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
/-- **`Lease_RevokeOn_dist`** (#98, 2026-12-19; until then an interim axiom, reviewed `f7-c.md`, `f7-rerev-c.md`):
the client's generic `Revoke` (`lessor.Revoke.spec`) at the one endpoint's registration of `etcdSvcOn`'s
`LeaseRevoke` entry at member `mid` (`isGrpcRpcsMd_oneW`), each attempt's precondition the entry's `_D` direction
with the attempt's token fact (C1's `userTokAt`, `leaseUserAt_connW`) taken in the update and in the reply's
continuation (`etcdLeaseRevokeSpecVOn_Datt`), which is under `|={⊤}=>` and eliminated after the call; the write
check at the endpoint's member (`servedBy_oneW`). -/
theorem Lease_RevokeOn_dist.wp_proof (wp_Revoke : lessor.Revoke.spec (GF := GF) (hG := hG)) :
    Lease_RevokeOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl lp ep V Γ mid cfg γR L₀ n₀ ctx cd om id Q _hau hauth hlm hr ho
  iintro %Φ ⟨#Pc, Hlt, Huc, Hom, Hctx, Hce, #HL0, #Hn, #Hau⟩ HΦ
  ihave Huc := callerSupplied_elim (leaseUserAt cl lp ep V Γ mid cfg) $$ Huc
  ihave ⟨%conn, #Hrem, #Hat, #Ha⟩ := leaseUserAt_connW cl lp ep V Γ mid cfg hauth $$ Huc
  ihave #Hs := servedBy_oneW ep Γ mid $$ Ha
  iapply wp_fupd
  wp_apply (wp_Revoke lp conn [ep] (etcdLeaseRevokeSpecVOn (GF := GF) Γ mid)
      (fun m => iprop(|={⊤}=> revokePostD [ep] Γ γR mid (principalOf cfg) n₀ id L₀ Q m)) ctx om cd id)
      $$ [Hlt Hom Hctx Hce] as %resp %err ⟨Hlt, Hres⟩
  · iframe Hlt Hrem Hom Hctx Hce
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_oneW (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse) ep
        go!"/etcdserverpb.Lease/LeaseRevoke" Γ mid hauth _ false (etcdSvcOn_leaseRevokeW Γ mid hlm))
      iexact Ha
    imodintro
    inext
    unfold attemptPre
    iintro %md #Hmd
    iapply (etcdLeaseRevokeSpecVOn_Datt [ep] Γ mid γR hr (principalOf cfg) om ho conn md id L₀ n₀ Q
      (fun _ => iprop(True)))
    isplitl []
    · imodintro; iintro %_; itrivial
    isplitl []
    · iunfold attTokV; iframe Hat Hmd
    iframe HL0 Hn Hau
  icases Hres with (⟨%He, %m, Hm, Hg⟩ | ⟨%He, -⟩)
  · imod Hg with Hg
    iunfold revokePostD at Hg
    ispecialize Hg $$ Hs
    icases Hg with ⟨HQ, Hc, Hk⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm HQ Hc Hk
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
