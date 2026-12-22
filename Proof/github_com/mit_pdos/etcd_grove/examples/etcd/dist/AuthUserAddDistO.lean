/-
`(*authClient).UserAdd` across machines, auth on, its history update persistent or fired at most once on a one-attempt
client (`Auth_UserAdd_dist.specO`, #101 item 6, option 2, stage (D), 2026-12-21): proved over the client's
`authClient.UserAdd.spec`, as `AuthUserAddDist.lean` for the persistent form, the update's once arm the call's ordinary
precondition on the client's one-attempt connection (`adminPre_of_au`, `authClientAt_connO`), the reply above the
caller's `L₀` (`etcdUserAddSpecV_DattL`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserAddDistO
public import Spec.go_etcd_io.etcd.client.v3.authClient__UserAdd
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
/-- **`Auth_UserAdd_dist.specO`** (#101 item 6 D): the client's `authClient.UserAdd` at the members' conjunction of
`etcdSvcOn`'s `UserAdd` entry, its precondition from the update (`adminPre_of_au`: persistent, or ordinary on the
one-attempt connection `onceClient cl` gives), each attempt's entry the `_DattL` direction (the reply above `L₀`). -/
theorem Auth_UserAdd_dist.wp_proofO (wp_UserAdd : authClient.UserAdd.spec (GF := GF) (hG := hG)) :
    Auth_UserAdd_dist.specO (GF := GF) (hG := hG) := by
  intro π cl ap eps V Γ cfg γR ctx cd om name pw Q L₀ hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Hac, Hom, Hctx, Hce, #HL0, %Hp, Hau⟩ HΦ
  ihave ⟨%conn, #Hobj, #Hat, #Hms, Hau⟩ := authClientAt_connO cl ap eps V Γ cfg
    (iprop(□ (∀ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false⌝ →
        histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
          (irrUserAdd um) Q)))
    (iprop(∀ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false⌝ →
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
          (irrUserAdd um) Q)) $$ [Hau]
  · iframe Hac Hau
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_UserAdd ap conn (ms.map Prod.fst) ctx om cd name pw
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdUserAddSpecV (GF := GF) Γ))
    (fun _ => iprop(|={⊤}=> ∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
          adminRepliedDL (ms.map Prod.fst) Γ γR (principalOf cfg) (irrUserAdd um) Q L₀))) $$ [Hlt Hom Hctx Hce Hau]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbAuthUserAddRequest) (Rep := pbAuthUserAddResponse)
        go!"/etcdserverpb.Auth/UserAdd" Γ hauth (fun _ => etcdUserAddSpecV (GF := GF) Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl [Hau]
    · iapply (adminPre_of_au (Req := pbAuthUserAddRequest) (Rep := pbAuthUserAddResponse) Γ conn (principalOf cfg) om ms
        (etcdUserAddSpecV (GF := GF) Γ) (etcdUserAddSpecV_mono Γ) (⟨name, pw⟩ : UserAddW)
        (fun (_ : Unit) => iprop(|={⊤}=> ∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
                adminRepliedDL (ms.map Prod.fst) Γ γR (principalOf cfg) (irrUserAdd um) Q L₀))
        (fun (_ : Unit) => iprop(|={⊤}=> ∀ mid : w64, servedBy (ms.map Prod.fst) Γ mid -∗ ∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
                adminRepliedDL (ms.map Prod.fst) Γ γR (principalOf cfg) (irrUserAdd um) Q L₀))
        (iprop(∀ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false⌝ →
              histAu1 γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
                (irrUserAdd um) Q))
        (iprop(□ (∀ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false⌝ →
              histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
                (irrUserAdd um) Q)))
        (by iintro #H %um %hum; iapply histAu1_of_histAu; iapply H; ipureintro; exact hum))
      isplitl []
      · iexact Hat
      isplitl []
      · iintro !> %md #Hmd HR
        iapply (etcdUserAddSpecV_DattL (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn md (⟨name, pw⟩ : UserAddW) Q L₀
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
  · imod HQ with ⟨%um, %Hum, Hr⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists um
    iframe Hr
    ipureintro; exact Hum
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
