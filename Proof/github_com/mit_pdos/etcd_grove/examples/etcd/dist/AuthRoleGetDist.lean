/-
`(*authClient).RoleGet` across machines, auth on (`Auth_RoleGet_dist.spec`, #102 item 5): the client's `authClient.RoleGet` at
the members' entries of the service table (`authQuery_attemptPre`), its reply above the caller's `L₀`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleGetDist
public import Spec.go_etcd_io.etcd.client.v3.authClient__RoleGet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnQueryV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthQueryReply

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
theorem Auth_RoleGet_dist.wp_proof (wp_RoleGet : authClient.RoleGet.spec (GF := GF) (hG := hG)) :
    Auth_RoleGet_dist.spec (GF := GF) (hG := hG) := by
  intro π cl ap eps V Γ cfg γR ctx cd om role L₀ hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Hac, #Hom, #Hctx, #Hce, #HL0, %Hsz⟩ HΦ
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := authClientAt_conn cl ap eps V Γ cfg $$ Hac
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_RoleGet ap conn (ms.map Prod.fst) ctx om cd role
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdAuthQuerySpecV (GF := GF) authQRoleGet Γ))
    (fun c => iprop(|={⊤}=> authAnsweredD (ms.map Prod.fst) Γ γR (principalOf cfg) (authQRoleGet.q (⟨role, []⟩ : EtcdPb.AuthRoleGetReqC))
      (authQRoleGet.ans (⟨role, []⟩ : EtcdPb.AuthRoleGetReqC) c) L₀))) $$ [Hlt] as %resp %err ⟨Hlt, Hout⟩
  · iframe # Hlt
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbAuthRoleGetRequest) (Rep := pbAuthRoleGetResponse)
        go!"/etcdserverpb.Auth/RoleGet" Γ hauth (fun _ => etcdAuthQuerySpecV (GF := GF) authQRoleGet Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl []
    · iapply (authQuery_attemptPre (Req := pbAuthRoleGetRequest) (Rep := pbAuthRoleGetResponse) authQRoleGet Γ γR hr (principalOf cfg) om ho
        conn ms (⟨role, []⟩ : EtcdPb.AuthRoleGetReqC) L₀)
      iframe #
    ipureintro; exact Hsz
  iunfold authReadOut at Hout
  icases Hout with (⟨%Herr, %c, #Hrep, HQ⟩ | ⟨%Herr, -, -⟩)
  · imod HQ with #Hr
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; exact Herr
    iexists (authQRoleGet.ans (⟨role, []⟩ : EtcdPb.AuthRoleGetReqC) c)
    iframe Hr
    iapply (authReplyAt_roleGet resp role c) $$ Hrep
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
