/-
`(*authClient).RoleAdd` across machines, auth on, its history update persistent or fired at most once on a one-attempt
client (`Auth_RoleAdd_dist.specO`, #101 item 6, option 2, stage (D), 2026-12-21): proved over the client's
`authClient.RoleAdd.spec`, as `AuthRoleAddDist.lean` for the persistent form, the update's once arm the call's ordinary
precondition on the client's one-attempt connection (`adminPre_of_au`, `authClientAt_connO`), the reply above the
caller's `L₀` (`etcdRoleAddSpecV_DattL`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleAddDistO
public import Spec.go_etcd_io.etcd.client.v3.authClient__RoleAdd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientAdminO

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
/-- **`Auth_RoleAdd_dist.specO`** (#101 item 6 D): the client's `authClient.RoleAdd` at the members' conjunction of
`etcdSvcOn`'s `RoleAdd` entry, its precondition from the update (`adminPre_of_au`: persistent, or ordinary on the
one-attempt connection `onceClient cl` gives), each attempt's entry the `_DattL` direction (the reply above `L₀`). -/
theorem Auth_RoleAdd_dist.wp_proofO (wp_RoleAdd : authClient.RoleAdd.spec (GF := GF) (hG := hG)) :
    Auth_RoleAdd_dist.specO (GF := GF) (hG := hG) := by
  intro π cl ap eps V Γ cfg γR ctx cd om name Q L₀ hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Hac, Hom, Hctx, Hce, #HL0, %Hp, Hau⟩ HΦ
  ihave ⟨%conn, #Hobj, #Hat, #Hms, Hau⟩ := authClientAt_connO cl ap eps V Γ cfg
    (iprop(histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
        (irrRoleAdd name) Q))
    (iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
        (irrRoleAdd name) Q)) $$ [Hau]
  · iframe Hac Hau
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_RoleAdd ap conn (ms.map Prod.fst) ctx om cd name
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdRoleAddSpecV (GF := GF) Γ))
    (fun _ => iprop(|={⊤}=> adminRepliedDL (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleAdd name) Q L₀))) $$ [Hlt Hom Hctx Hce Hau]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbAuthRoleAddRequest) (Rep := pbAuthRoleAddResponse)
        go!"/etcdserverpb.Auth/RoleAdd" Γ hauth (fun _ => etcdRoleAddSpecV (GF := GF) Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl [Hau]
    · iapply (adminPre_of_au (Req := pbAuthRoleAddRequest) (Rep := pbAuthRoleAddResponse) Γ conn (principalOf cfg) om ms
        (etcdRoleAddSpecV (GF := GF) Γ) (etcdRoleAddSpecV_mono Γ) name
        (fun (_ : Unit) => iprop(|={⊤}=> adminRepliedDL (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleAdd name) Q L₀))
        (fun (_ : Unit) => iprop(|={⊤}=> ∀ mid : w64, servedBy (ms.map Prod.fst) Γ mid -∗ adminRepliedDL (ms.map Prod.fst) Γ γR (principalOf cfg) (irrRoleAdd name) Q L₀))
        (iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
              (irrRoleAdd name) Q))
        (iprop(histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
              (irrRoleAdd name) Q))
        (histAu1_of_histAu _ _ _ _ _))
      isplitl []
      · iexact Hat
      isplitl []
      · iintro !> %md #Hmd HR
        iapply (etcdRoleAddSpecV_DattL (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn md name Q L₀
          (fun _ => iprop(True)) Hp.2)
        isplitl []
        · iintro !> %_; itrivial
        isplitl []
        · iexact Hmd
        isplitl []
        · iexact HL0
        iexact HR
      isplitl []
      · iintro !> %mid %_ #Hs H
        imod H with H
        imodintro
        iapply H
        iexact Hs
      isplitl []
      · iexact Hmids
      iexact Hau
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
