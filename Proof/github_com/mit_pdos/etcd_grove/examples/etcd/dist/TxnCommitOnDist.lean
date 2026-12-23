/-
`(*txn).Commit()` across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`):
proved over the client's generic `txn.Commit.specG` (#92 authd G1, 2026-12-10; until then an interim trust-boundary
axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TxnCommitOnDist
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
/-- **`Txn_CommitOn_dist`** (#92 authd G1, 2026-12-10; until then an interim axiom, reviewed `f7-a.md`,
`f7-rerev-a.md`, `f7-txn-review.md`, `f7-txn-nested-review.md`, `f9-auth-combined-review.md`): the client's generic
`Commit` (`txn.Commit.specG`, the builder's `*kv` the client's, `txnKvIs`) at the members' conjunction of
`etcdSvcOn`'s `Txn` entries (`isGrpcRpcsMd_on_any`), each attempt's precondition the entry's `_D` direction with the
attempt's token fact taken from the attempt (`etcdTxnSpecVOn_Datt`: a writing transaction's in its atomic update, a
read-only one's in the reply's continuation, which is under `|={⊤}=>` and eliminated after the call); the reply told
the member that served it (`attemptPre_any`). -/
theorem Txn_CommitOn_dist.wp_proof (wp_CommitG : txn.Commit.specG (GF := GF) (hG := hG)) :
    Txn_CommitOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl api tp eps V Γ cfg γR L₀ ctx cd om b Q hauth hr ho
  iintro %Φ ⟨#Pc, Hlt, #Huc, Hom, #HL0, Htx, #Hkv, %Hin, Hd, %Hsz⟩ HΦ
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := userClientAt_conn cl api eps V Γ cfg hauth $$ Huc
  ihave ⟨%ms, %hms, #Hmids⟩ := membersAt_mids Γ hauth eps $$ Hms
  subst hms
  ihave #Hu := txnOnAu_datt Γ.kv (principalOf cfg) (txnWireOf b.model) L₀ Q $$ Hd
  iapply wp_fupd
  wp_apply (wp_CommitG tp api conn (ms.map Prod.fst) ctx om cd b
    (Perennial.EtcdGrove.client.anySpecMd ms (fun x => etcdTxnSpecVOn (GF := GF) Γ x.2))
    (fun r => iprop(|={⊤}=> ∃ σ : KVState,
      (if txn.txnReadonly (txnWireOf b.model) then iprop(□ Q σ) else Q σ) ∗
      ⌜r.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).1 ∧
        client.opRespsRel false ((txnWireOf b.model).branch r.succeeded)
          (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.2 r.resps ∧
        r.hdr.revision = W64 ((if txn.txnReadonly (txnWireOf b.model) then σ.rev else
          (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (txnWireOf b.model)).2.1).rev : Nat) : Int) ∧
        kvRevFits σ.rev ∧ kvLogOk σ ∧
        (txn.txnReadonly (txnWireOf b.model) = false →
          kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (txnWireOf b.model)).2.1) ∧
          txn.PathsLeaseOk σ.kvs σ.leases.ids
            ((txnWireOf b.model).branch (txn.txnOk σ.kvs (txnWireOf b.model))))⌝ ∗
      (if txn.txnReadonly (txnWireOf b.model) then
        txnReadCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) L₀ (txnWireOf b.model)
      else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = txnWireOf b.model⌝ ∗
        writeCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrTxn tw) L₀))))
    (fun _ => iprop(True))) $$ [Hlt Hom Htx] as %resp %err ⟨Hlt, -, Hout⟩
  · iframe Hlt Htx Hom Hkv Hobj
    (try iframe Pc)
    isplitl []
    · iapply (isGrpcRpcsMd_on_any (Req := pbTxnRequestU) (Rep := pbTxnResponse) go!"/etcdserverpb.KV/Txn" Γ hauth
        (fun mid => etcdTxnSpecVOn (GF := GF) Γ mid) false
        (fun mid => by unfold etcdSvcOn; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl)
        ms)
      iexact Hmids
    isplitl []
    · iapply txnReqPre_box
      imodintro
      inext
      iapply (attemptPre_any (Req := pbTxnRequestU) (Rep := pbTxnResponse) Γ conn om ms
        (fun mid => etcdTxnSpecVOn (GF := GF) Γ mid)
        (fun mid => etcdTxnSpecVOn_mono Γ mid) (txnWireOf b.model)
        (fun (r : TxnRespM) => iprop(|={⊤}=> ∃ σ : KVState,
      (if txn.txnReadonly (txnWireOf b.model) then iprop(□ Q σ) else Q σ) ∗
      ⌜r.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).1 ∧
        client.opRespsRel false ((txnWireOf b.model).branch r.succeeded)
          (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.2 r.resps ∧
        r.hdr.revision = W64 ((if txn.txnReadonly (txnWireOf b.model) then σ.rev else
          (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (txnWireOf b.model)).2.1).rev : Nat) : Int) ∧
        kvRevFits σ.rev ∧ kvLogOk σ ∧
        (txn.txnReadonly (txnWireOf b.model) = false →
          kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (txnWireOf b.model)).2.1) ∧
          txn.PathsLeaseOk σ.kvs σ.leases.ids
            ((txnWireOf b.model).branch (txn.txnOk σ.kvs (txnWireOf b.model))))⌝ ∗
      (if txn.txnReadonly (txnWireOf b.model) then
        txnReadCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) L₀ (txnWireOf b.model)
      else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = txnWireOf b.model⌝ ∗
        writeCheckedD (ms.map Prod.fst) Γ γR (principalOf cfg) (irrTxn tw) L₀))))
        (fun _ => iprop(True))
        (fun mid (r : TxnRespM) => iprop(|={⊤}=> txnPostD (ms.map Prod.fst) Γ γR (principalOf cfg) L₀
          (txnWireOf b.model) Q mid r)))
      isplitl []
      · imodintro
        iintro %mid %md #Hmd
        iapply (etcdTxnSpecVOn_Datt (ms.map Prod.fst) Γ γR hr (principalOf cfg) om ho conn mid md
          (txnWireOf b.model) L₀ Q (fun _ => iprop(True)) Hin)
        isplitl []
        · imodintro; iintro %_; itrivial
        isplitl []
        · iunfold attTokV; iframe Hat Hmd
        iframe HL0 Hu
      isplitl []
      · imodintro
        iintro %mid %r #Hs Hw
        imod Hw with Hw
        iunfold txnPostD at Hw
        ispecialize Hw $$ Hs
        imodintro
        iexact Hw
      iexact Hmids
    ipureintro; exact Hsz
  imod txnCallOut_persist _ _ _ $$ Hout with Hout
  iunfold txnCallOutP at Hout
  icases Hout with (⟨%Herr, %m, Hm, Hq⟩ | ⟨%Herr, -⟩)
  · imod Hq with ⟨%σ, HQ, %Hs, Hc⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m, σ
    iframe Hm HQ Hc
    ipureintro; exact Hs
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
