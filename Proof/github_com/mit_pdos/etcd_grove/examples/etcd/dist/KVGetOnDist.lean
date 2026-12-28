/-
`(*kv).Get(ctx, key, opts...)` across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`):
proved over the client's generic `kv.Get.specG` (#92 authd G1, 2026-12-10; until then an interim trust-boundary
axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVGetOnDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientRT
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
/-- **`KV_GetOn_dist`** (#92 authd G1, 2026-12-10; until then an interim axiom, reviewed `f7-a.md`, `f7-rerev-a.md`,
`f7-getOn-n1.md`): the client's generic `Get` (`kv.Get.specG`) at the members' conjunction of `etcdSvcOn`'s `Range`
entries (`isGrpcRpcsMd_on_any`), each attempt's precondition the entry's `_D` direction with the attempt's token fact
taken in the reply's continuation (`etcdRangeSpecVOn_Datt`, C1's `userTokAt`), which is under `|={⊤}=>` and
eliminated after the call; the reply told the member that served it (`attemptPre_any`). -/
theorem KV_GetOn_dist.wp_proof (wp_GetG : kv.Get.specG (GF := GF) (hG := hG)) :
    KV_GetOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl api eps V Γ cfg γR L₀ ctx cd om key sl gs R Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Huc, Hom, #HL0, Hctx, Hce, Hopts, HR, Hsort, %Hp, #Hau, %Hsz⟩ HΦ
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := userClientAt_conn cl api eps V Γ cfg hauth $$ Huc
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  ihave #Hu := getOnAu_readAu Γ.kv Q $$ Hau
  iapply wp_fupd
  wp_apply (wp_GetG api conn (ms.map Prod.fst) ctx om cd key sl gs R
    (Perennial.EtcdGrove.client.anySpecMd ms (fun x => etcdRangeSpecVOn (GF := GF) Γ x.2))
    (fun r => iprop(|={⊤}=> ∃ σ : KVState, □ Q σ ∗
      ⌜sint.Z (rangeWireOf (opGetModel key gs)).base.rev ≤ (σ.rev : Int) ∧
        txn.srvRangeOk (rangeWireOf (opGetModel key gs))
          (σ.at (σ.readRev (rangeWireOf (opGetModel key gs)).base.rev)).kvs r.kvs r.more ∧
        r.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝ ∗
      readCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) L₀ (rangeWireOf (opGetModel key gs))))
    (refusedΨ Γ γR (principalOf cfg) L₀ [((rangeWireOf (opGetModel key gs)).key,
      (rangeWireOf (opGetModel key gs)).base.rangeEnd, .read)] True)) $$ [Hlt Hom Hctx Hce Hopts HR Hsort] as %resp %err ⟨Hlt, Hwhy, HR, Hout⟩
  · iframe Hlt Hobj Hom Hctx Hce Hopts HR Hsort
    (try iframe Pc)
    isplitl []
    · ipureintro; exact ⟨Hp.1, Hp.2.1⟩
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbRangeRequestU) (Rep := pbRangeResponse) go!"/etcdserverpb.KV/Range" Γ hauth
        (fun mid => etcdRangeSpecVOn (GF := GF) Γ mid) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_pos rfl]; rfl) ms)
      iexact Hmids
    isplitl []
    · imodintro
      inext
      iapply (attemptPre_any (Req := pbRangeRequestU) (Rep := pbRangeResponse) Γ conn om ms
        (fun mid => etcdRangeSpecVOn (GF := GF) Γ mid)
        (fun mid => etcdRangeSpecVOn_mono Γ mid) (rangeWireOf (opGetModel key gs))
        (fun (r : RangeRespM) => iprop(|={⊤}=> ∃ σ : KVState, □ Q σ ∗
          ⌜sint.Z (rangeWireOf (opGetModel key gs)).base.rev ≤ (σ.rev : Int) ∧
            txn.srvRangeOk (rangeWireOf (opGetModel key gs))
              (σ.at (σ.readRev (rangeWireOf (opGetModel key gs)).base.rev)).kvs r.kvs r.more ∧
            r.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝ ∗
          readCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) L₀ (rangeWireOf (opGetModel key gs))))
        (refusedΨ Γ γR (principalOf cfg) L₀ [((rangeWireOf (opGetModel key gs)).key,
      (rangeWireOf (opGetModel key gs)).base.rangeEnd, .read)] True)
        (fun mid (r : RangeRespM) => iprop(|={⊤}=> rangePostD (ms.map Prod.fst) Γ γR (principalOf cfg) L₀
          (rangeWireOf (opGetModel key gs)) Q mid r)))
      isplitl []
      · imodintro
        iintro %mid %md #Hmd
        iapply (etcdRangeSpecVOn_Datt (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn mid md
          (rangeWireOf (opGetModel key gs)) Hp.2.2 L₀ Q)
        isplitl []
        · iunfold attTokV; iframe Hat Hmd
        iframe HL0 Hu
      isplitl []
      · imodintro
        iintro %mid %r #Hs Hw
        imod Hw with Hw
        iunfold rangePostD at Hw
        ispecialize Hw $$ Hs
        imodintro
        iexact Hw
      iexact Hmids
    ipureintro; exact Hsz
  ihave Hout := rangeCallOut_persist _ resp err $$ Hout
  imod Hout with Hout
  iunfold rangeCallOutP at Hout
  icases Hout with (⟨%Herr, %m, #Hm, Hq⟩ | ⟨%Herr, -⟩)
  · imod Hq with ⟨%σ, #HQ, %Hs, Hc⟩
    imodintro
    iapply HΦ
    iframe Hlt HR
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m, σ
    iframe Hm HQ Hc
    ipureintro; exact Hs
  · by_cases hs : sortValid (opGetModel key gs) = true
    · have hw := And.intro Herr.1 hs
      ihave Hwhy := Hwhy $$ %hw
      imod (refusedD_of_out Γ γR (principalOf cfg) L₀ _ _ _ _ err) $$ Hwhy with #Hwhy
      imodintro
      iapply HΦ
      iframe Hlt HR
      iright
      isplit
      · ipureintro; exact ⟨Herr.1, Herr.2.2, Herr.2.1⟩
      iintro -
      rw [show (rangeWireOf (opGetModel key gs)).key = (opGetModel key gs).key from rfl,
        show (rangeWireOf (opGetModel key gs)).base.rangeEnd = (opGetModel key gs).base.rangeEnd from rfl]
      iapply Hwhy; itrivial
    · imodintro
      iapply HΦ
      iframe Hlt HR
      iright
      isplit
      · ipureintro; exact ⟨Herr.1, Herr.2.2, Herr.2.1⟩
      iintro %h
      exact absurd h hs

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
