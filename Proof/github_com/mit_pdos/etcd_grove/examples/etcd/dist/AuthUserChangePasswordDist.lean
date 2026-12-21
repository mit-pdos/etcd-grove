/-
`(*authClient).UserChangePassword(ctx, name, pw)` across machines, auth on, at the cluster view (#101 item 6, the `authAdmin` workload,
2026-12-21): proved over the client's `authClient.UserChangePassword.spec`, as `AuthRoleAddDist.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserChangePasswordDist
public import Spec.go_etcd_io.etcd.client.v3.authClient__UserChangePassword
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
/-- **`Auth_UserChangePassword_dist`** (#101 item 6; as `Auth_UserAdd_dist`): the client's
`authClient.UserChangePassword` at the members' conjunction of `etcdSvcOn`'s `UserChangePassword` entry
(`isGrpcRpcsMd_on_any`), each attempt's precondition the entry with the attempt's token fact taken in the history
update and in the reply's update (`etcdUserChangePasswordSpecV_Datt`), the reply told the member that served it
(`adminAttemptPre`), its update eliminated after the call. -/
theorem Auth_UserChangePassword_dist.wp_proof (wp_UserChangePassword : authClient.UserChangePassword.spec (GF := GF) (hG := hG)) :
    Auth_UserChangePassword_dist.spec (GF := GF) (hG := hG) := by
  intro π cl ap eps V Γ cfg γR ctx cd om name pw Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Hac, Hom, Hctx, Hce, %Hp, #Hau⟩ HΦ
  -- (#101 item 6, S2) no lower bound of the requested log is known: the empty one
  imod (srvReqLogLb_nil (GF := GF) γR) with #HL0
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := authClientAt_conn cl ap eps V Γ cfg $$ Hac
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_UserChangePassword ap conn (ms.map Prod.fst) ctx om cd name pw
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdUserChangePasswordSpecV (GF := GF) Γ))
    (fun _ => iprop(|={⊤}=> ∃ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ ∗
      adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrUserChangePassword cm) Q))) $$ [Hlt Hom Hctx Hce]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbAuthUserChangePasswordRequest) (Rep := pbAuthUserChangePasswordResponse)
        go!"/etcdserverpb.Auth/UserChangePassword" Γ hauth (fun _ => etcdUserChangePasswordSpecV (GF := GF) Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl []
    · iapply adminPre_box
      imodintro
      inext
      iapply (adminAttemptPre (Req := pbAuthUserChangePasswordRequest) (Rep := pbAuthUserChangePasswordResponse) Γ conn
        (principalOf cfg) om ms (etcdUserChangePasswordSpecV (GF := GF) Γ) (etcdUserChangePasswordSpecV_mono Γ)
        (⟨name, pw, [], []⟩ : EtcdPb.AuthUserChangePasswordReqC)
        (fun (_ : (pbAuthUserChangePasswordResponse (GF := GF)).M) => iprop(|={⊤}=> ∃ cm : apply.ChangePasswordModel,
          ⌜changePwProposed name pw [] cm⌝ ∗
          adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrUserChangePassword cm) Q))
        (fun (_ : (pbAuthUserChangePasswordResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy (ms.map Prod.fst) Γ mid -∗
          ∃ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ ∗
          adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrUserChangePassword cm) Q)) (fun _ => iprop(True)))
      isplitl []
      · iexact Hat
      isplitl []
      · imodintro
        iintro %md #Hmd
        iapply (etcdUserChangePasswordSpecV_Datt (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn md
          name pw Q [] (fun _ => iprop(True)))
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
  · imod HQ with ⟨%cm, %Hcm, Hr⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists cm
    iframe Hr
    ipureintro; exact Hcm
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
