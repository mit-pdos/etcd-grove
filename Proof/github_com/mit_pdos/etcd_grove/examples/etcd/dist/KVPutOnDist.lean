/-
`(*kv).Put(ctx, key, val, opts...)` across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`):
proved over the client's generic `kv.Put.specG` (#92 authd G1, 2026-12-10; until then an interim trust-boundary
axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPutOnDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClient
public import Proof.go_etcd_io.etcd.client.v3.KVMembers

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
/-- **`KV_PutOn_dist`** (#92 authd G1, 2026-12-10; until then an interim axiom, reviewed `f7-a.md`, `f7-rerev-a.md`):
the client's generic `Put` (`kv.Put.specG`) at the members' conjunction of `etcdSvcOn`'s `Put` entry
(`isGrpcRpcsMd_on_any`), each attempt's precondition the entry's `_D` direction with the attempt's token fact taken
in the update (`etcdPutSpecVOn_Datt`, C1's `userTokAt`), the reply told the member that served it (`attemptPre_any`). -/
theorem KV_PutOn_dist.wp_proof (wp_PutG : kv.Put.specG (GF := GF) (hG := hG)) :
    KV_PutOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl api eps V Γ cfg γR L₀ ctx cd om key val sl gs Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Huc, Hom, #HL0, Hctx, Hce, Hopts, %Hp, #Hau, %Hsz⟩ HΦ
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := userClientAt_conn cl api eps V Γ cfg hauth $$ Huc
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_PutG api conn (ms.map Prod.fst) ctx om cd key val sl gs
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdPutSpecVOn (GF := GF) Γ))
    (fun r => iprop(∃ σ : KVState, Q σ ∗
      ⌜r.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧ kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧
        ¬ σ.leaseMissing (putWireOf (opPutModel key val gs)).leaseID⌝ ∗
      writeCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrPut (putWireOf (opPutModel key val gs))) L₀))
    (refusedΨ Γ γR (principalOf cfg) L₀ (apply.putPerms (putWireOf (opPutModel key val gs)))
      ((putWireOf (opPutModel key val gs)).leaseID = W64 0))) $$ [Hlt Hom Hctx Hce Hopts] as %resp %err ⟨Hlt, Hwhy, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce Hopts
    (try iframe Pc)
    isplitl []
    · ipureintro; exact ⟨Hp.1, Hp.2.1⟩
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbPutRequestU) (Rep := pbPutResponse) go!"/etcdserverpb.KV/Put" Γ hauth (fun _ => etcdPutSpecVOn (GF := GF) Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl []
    · iapply kvReqPre_box
      imodintro
      inext
      iapply (attemptPre_any (Req := pbPutRequestU) (Rep := pbPutResponse) Γ conn om ms (fun _ => etcdPutSpecVOn (GF := GF) Γ)
        (fun _ => etcdPutSpecVOn_mono Γ) (putWireOf (opPutModel key val gs))
        (fun (r : PutRespM) => iprop(∃ σ : KVState, Q σ ∗
      ⌜r.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧ kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧
        ¬ σ.leaseMissing (putWireOf (opPutModel key val gs)).leaseID⌝ ∗
      writeCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrPut (putWireOf (opPutModel key val gs))) L₀))
        (refusedΨ Γ γR (principalOf cfg) L₀ (apply.putPerms (putWireOf (opPutModel key val gs)))
      ((putWireOf (opPutModel key val gs)).leaseID = W64 0))
        (fun _ (r : PutRespM) => writePostD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrPut (putWireOf (opPutModel key val gs)))
          L₀ Q (fun σ => r.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧ kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧
        ¬ σ.leaseMissing (putWireOf (opPutModel key val gs)).leaseID)))
      isplitl []
      · imodintro
        iintro %mid %md #Hmd
        iapply (etcdPutSpecVOn_Datt (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn md
          (putWireOf (opPutModel key val gs)) L₀ Q Hp.2.2)
        isplitl []
        · iunfold attTokV; iframe Hat Hmd
        iframe HL0 Hau
      isplitl []
      · imodintro
        iintro %mid %r #Hs Hw
        iunfold writePostD at Hw
        ispecialize Hw $$ %mid Hs
        iexact Hw
      iexact Hmids
    ipureintro; exact Hsz
  imod putCallOut_persist _ _ _ $$ Hout with Hout
  iunfold putCallOutP at Hout
  icases Hout with (⟨%Herr, %m, Hm, %σ, HQ, %Hs, Hc⟩ | ⟨%Herr, -⟩)
  · imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m, σ
    iframe Hm HQ Hc
    ipureintro; exact Hs
  · ihave Hwhy := Hwhy $$ %Herr.1
    imod (refusedD_of_out Γ γR (principalOf cfg) L₀ _ _ _ _ err) $$ [Hwhy] with #Hwhy
    · icases Hwhy with (H | #H)
      · ileft; iexact H
      iright
      iunfold go_etcd_io.etcd.cache.v3.ctxErrIs at H
      icases H with ⟨%e, %m, %h, -⟩
      ipureintro; exact ⟨e, h.1, h.2.2⟩
    imodintro
    iapply HΦ
    iframe Hlt
    iright
    isplit
    · ipureintro; exact ⟨Herr.1, Herr.2.2, Herr.2.1⟩
    rw [show (putWireOf (opPutModel key val gs)).leaseID = (opPutModel key val gs).leaseID from rfl]
    iexact Hwhy

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
