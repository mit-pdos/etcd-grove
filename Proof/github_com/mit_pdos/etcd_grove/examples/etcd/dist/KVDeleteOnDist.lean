/-
`(*kv).Delete(ctx, key, opts...)` across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`):
proved over the client's generic `kv.Delete.specG` (#92 authd G1, 2026-12-10; until then an interim trust-boundary
axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVDeleteOnDist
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
/-- **`KV_DeleteOn_dist`** (#92 authd G1, 2026-12-10; until then an interim axiom, reviewed `f7-a.md`,
`f7-rerev-a.md`): as `KV_PutOn_dist.wp_proof`, over `kv.Delete.specG` and `etcdDeleteSpecVOn_Datt`. -/
theorem KV_DeleteOn_dist.wp_proof (wp_DeleteG : kv.Delete.specG (GF := GF) (hG := hG)) :
    KV_DeleteOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl api eps V Γ cfg γR L₀ ctx cd om key sl gs Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Huc, Hom, #HL0, Hctx, Hce, Hopts, %Hp, #Hau, %Hsz⟩ HΦ
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := userClientAt_conn cl api eps V Γ cfg hauth $$ Huc
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  iapply wp_fupd
  wp_apply (wp_DeleteG api conn (ms.map Prod.fst) ctx om cd key sl gs
    (Perennial.EtcdGrove.client.anySpecMd ms (fun _ => etcdDeleteSpecVOn (GF := GF) Γ))
    (fun r => iprop(∃ σ : KVState, Q σ ∗
      ⌜r.deleted = W64 ((rangeIn σ.kvs (deleteWireOf (opDeleteModel key gs))).length : Int) ∧
        r.prevs = (if (deleteWireOf (opDeleteModel key gs)).base.prevKV then rangeIn σ.kvs (deleteWireOf (opDeleteModel key gs)) else []) ∧
        r.hdr.revision = W64 ((kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key gs))) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
        kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key gs))) σ)⌝ ∗
      writeCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrDeleteRange (deleteWireOf (opDeleteModel key gs))) L₀)))
    $$ [Hlt Hom Hctx Hce Hopts] as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce Hopts
    (try iframe Pc)
    isplitl []
    · ipureintro; exact ⟨Hp.1, Hp.2.1⟩
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) go!"/etcdserverpb.KV/DeleteRange" Γ hauth
        (fun _ => etcdDeleteSpecVOn (GF := GF) Γ) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl []
    · iapply kvReqPre_box
      imodintro
      inext
      iapply (attemptPre_any (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) Γ conn om ms (fun _ => etcdDeleteSpecVOn (GF := GF) Γ)
        (fun _ => etcdDeleteSpecVOn_mono Γ) (deleteWireOf (opDeleteModel key gs))
        (fun (r : DelRespM) => iprop(∃ σ : KVState, Q σ ∗
      ⌜r.deleted = W64 ((rangeIn σ.kvs (deleteWireOf (opDeleteModel key gs))).length : Int) ∧
        r.prevs = (if (deleteWireOf (opDeleteModel key gs)).base.prevKV then rangeIn σ.kvs (deleteWireOf (opDeleteModel key gs)) else []) ∧
        r.hdr.revision = W64 ((kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key gs))) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
        kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key gs))) σ)⌝ ∗
      writeCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrDeleteRange (deleteWireOf (opDeleteModel key gs))) L₀))
        (fun _ => iprop(True))
        (fun _ (r : DelRespM) => writePostD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrDeleteRange (deleteWireOf (opDeleteModel key gs))) L₀ Q
          (fun σ => r.deleted = W64 ((rangeIn σ.kvs (deleteWireOf (opDeleteModel key gs))).length : Int) ∧
            r.prevs = (if (deleteWireOf (opDeleteModel key gs)).base.prevKV then rangeIn σ.kvs (deleteWireOf (opDeleteModel key gs)) else []) ∧
            r.hdr.revision = W64 ((kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key gs))) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
            kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key gs))) σ))))
      isplitl []
      · imodintro
        iintro %mid %md #Hmd
        iapply (etcdDeleteSpecVOn_Datt (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn md
          (deleteWireOf (opDeleteModel key gs)) L₀ Q (fun _ => iprop(True)))
        isplitl []
        · imodintro; iintro %_; itrivial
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
  imod deleteCallOut_persist _ _ _ $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Hlt
  iunfold deleteCallOutP at Hout
  icases Hout with (⟨%Herr, %m, Hm, %σ, HQ, %Hs, Hc⟩ | ⟨%Herr, -⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m, σ
    iframe Hm HQ Hc
    ipureintro; exact Hs
  · iright
    ipureintro; exact ⟨Herr.1, Herr.2.2⟩

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
