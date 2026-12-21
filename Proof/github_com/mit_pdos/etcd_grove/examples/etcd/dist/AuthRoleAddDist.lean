/-
`(*authClient).RoleAdd(ctx, name)` across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`):
proved over the client's `authClient.RoleAdd.spec` (#92 authd G2, 2026-12-10; until then an interim trust-boundary
axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleAddDist
public import Spec.go_etcd_io.etcd.client.v3.authClient__RoleAdd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientAdmin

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
/-- **`Auth_RoleAdd_dist`** (#92 authd G2, 2026-12-10; until then an interim axiom): the client's
`authClient.RoleAdd` at the members' conjunction of `etcdSvcOn`'s `RoleAdd` entry (`isGrpcRpcsMd_on_any`), each
attempt's precondition the entry's `_D` direction with the attempt's token fact taken in the history update and
in the reply's update (`etcdRoleAddSpecV_Datt`, C1's `userTokAt`), the reply told the member that served it
(`adminAttemptPre`), its update eliminated after the call. -/
theorem Auth_RoleAdd_dist.wp_proof (wp_RoleAdd : authClient.RoleAdd.spec (GF := GF) (hG := hG)) :
    Auth_RoleAdd_dist.spec (GF := GF) (hG := hG) := by
  intro π cl ap eps V Γ cfg γR ctx cd om name Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Hac, Hom, Hctx, Hce, %Hp, #Hau⟩ HΦ
  -- (#101 item 6, S2) no lower bound of the requested log is known: the empty one
  imod (srvReqLogLb_nil (GF := GF) γR) with #HL0
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := authClientAt_conn cl ap eps V Γ cfg $$ Hac
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_RoleAdd ap conn (ms.map Prod.fst) ctx om cd name
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdRoleAddSpecV (GF := GF) Γ))
    (fun _ => iprop(|={⊤}=> adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleAdd name) Q))) $$ [Hlt Hom Hctx Hce]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbAuthRoleAddRequest) (Rep := pbAuthRoleAddResponse)
        go!"/etcdserverpb.Auth/RoleAdd" Γ hauth (fun _ => etcdRoleAddSpecV (GF := GF) Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl []
    · iapply adminPre_box
      imodintro
      inext
      iapply (adminAttemptPre (Req := pbAuthRoleAddRequest) (Rep := pbAuthRoleAddResponse) Γ conn (principalOf cfg)
        om ms (etcdRoleAddSpecV (GF := GF) Γ) (etcdRoleAddSpecV_mono Γ) name
        (fun (_ : Unit) => iprop(|={⊤}=> adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleAdd name) Q))
        (fun (_ : Unit) => iprop(|={⊤}=> ∀ mid : w64, servedBy (ms.map Prod.fst) Γ mid -∗ adminRepliedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleAdd name) Q)) (fun _ => iprop(True)))
      isplitl []
      · iexact Hat
      isplitl []
      · imodintro
        iintro %md #Hmd
        iapply (etcdRoleAddSpecV_Datt (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn md name Q [] (fun _ => iprop(True)) Hp.2)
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
    ipureintro; exact Hp.1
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
