/-
`(*authClient).RoleDelete(ctx, role)` across machines, auth on, at the cluster view (#101 item 6, the `authAdmin` workload,
2026-12-21): proved over the client's `authClient.RoleDelete.spec`, as `AuthRoleAddDist.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleDeleteDist
public import Spec.go_etcd_io.etcd.client.v3.authClient__RoleDelete
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientAdmin6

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
/-- **`Auth_RoleDelete_dist`** (#101 item 6): the client's `authClient.RoleDelete` at the members' conjunction of `etcdSvcOn`'s
`RoleDelete` entry (`isGrpcRpcsMd_on_any`), each attempt's precondition the entry with the attempt's token fact taken in
the history update and in the reply's update (`etcdRoleDeleteSpecV_Datt`), the reply told the member that served it
(`adminAttemptPre`), its update eliminated after the call. -/
theorem Auth_RoleDelete_dist.wp_proof (wp_RoleDelete : authClient.RoleDelete.spec (GF := GF) (hG := hG)) :
    Auth_RoleDelete_dist.spec (GF := GF) (hG := hG) := by
  intro π cl ap eps V Γ cfg γR ctx cd om role Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Hac, Hom, Hctx, Hce, %Hp, #Hau⟩ HΦ
  -- (#101 item 6, S2) no lower bound of the requested log is known: the empty one
  imod (srvReqLogLb_nil (GF := GF) γR) with #HL0
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := authClientAt_conn cl ap eps V Γ cfg $$ Hac
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_RoleDelete ap conn (ms.map Prod.fst) ctx om cd role
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdRoleDeleteSpecV (GF := GF) Γ))
    (fun _ => iprop(|={⊤}=> adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleDelete role) Q))) $$ [Hlt Hom Hctx Hce]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbAuthRoleDeleteRequest) (Rep := pbAuthRoleDeleteResponse)
        go!"/etcdserverpb.Auth/RoleDelete" Γ hauth (fun _ => etcdRoleDeleteSpecV (GF := GF) Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl []
    · iapply adminPre_box
      imodintro
      inext
      iapply (adminAttemptPre (Req := pbAuthRoleDeleteRequest) (Rep := pbAuthRoleDeleteResponse) Γ conn (principalOf cfg)
        om ms (etcdRoleDeleteSpecV (GF := GF) Γ) (etcdRoleDeleteSpecV_mono Γ) (⟨role, []⟩ : EtcdPb.AuthRoleDeleteReqC)
        (fun (_ : (pbAuthRoleDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleDelete role) Q))
        (fun (_ : (pbAuthRoleDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy (ms.map Prod.fst) Γ mid -∗ adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleDelete role) Q)) (fun _ => iprop(True)))
      isplitl []
      · iexact Hat
      isplitl []
      · imodintro
        iintro %md #Hmd
        iapply (etcdRoleDeleteSpecV_Datt (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn md role Q [] (fun _ => iprop(True)))
        isplitl []
        · imodintro; iintro %_; itrivial
        isplitl []
        · iexact Hmd
        isplitl []
        · iexact HL0
        iexact Hau
      isplitl []
      · imodintro
        iintro %mid %_ #Hs H
        imod H with H
        imodintro
        iapply H
        iexact Hs
      iexact Hmids
    ipureintro; exact Hp
  iunfold authCallOut at Hout
  icases Hout with (⟨%Herr, HQ⟩ | ⟨%Herr, -, -⟩)
  · imod HQ with Hr
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    iframe Hr
    ipureintro; exact Herr
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact ⟨Herr.1, Herr.2.2⟩

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
