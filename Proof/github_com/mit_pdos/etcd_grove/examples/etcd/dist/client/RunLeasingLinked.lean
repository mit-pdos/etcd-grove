/- `wp_RunLeasing : RunLeasing.spec`: the leasing workload with its callees' proofs, and what the deployed client gives it
(`leasingClientLaw_holds`: `isLeasingEtcdClient_of_new` and `readTxnKV_of_new` at the workload's transactions). Lean-first
(no Rocq counterpart). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeasing
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leasingRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leasingCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeasingClientLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_etcd_io.etcd.client.v3.leasing.Link
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Link
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_uber_org.zap.NewNop
public import Proof.context.WithTimeoutBackground
public import Proof.strconv.Itoa

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client leasing concurrency mvcc
open go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view

/-- The workload's writes, as the deployed client's `Commit` serves them. -/
theorem lwUser_ok {t : TxnModel}
    (h : ∃ k o top, LeasingDataKey lwPfx k ∧ lwWrite k o top ∧ t = singleTxn top) : leasingUserOk t := by
  obtain ⟨k, o, top, -, hw, rfl⟩ := h
  rcases hw with ⟨v, -, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨by simp [singleTxn, TxnOp.plain], by simp [singleTxn, txnWireOf, opWire, txn.txnPlainK, txn.opsPlainK, txn.opPlainK], ?_⟩
    intro s0 r _
    simp [singleTxn, txnWireOf, opWire, TxnModel.branch, txn.srvOps, txn.srvOp]
  · refine ⟨by simp [singleTxn, TxnOp.plain], by simp [singleTxn, txnWireOf, opWire, txn.txnPlainK, txn.opsPlainK, txn.opPlainK], ?_⟩
    intro s0 r hs
    simp [singleTxn, txnWireOf, opWire, TxnModel.branch, txn.srvOps, txn.srvOp, Change.key, List.map_map, Function.comp_def]
    unfold rangeIn
    refine List.pairwise_map.2 (List.Pairwise.imp ?_ (hs.filter _))
    intro a b hab heq
    unfold etcdKvLess at hab
    rw [heq] at hab
    exact go.goStringLt_irrefl _ hab

/-- It deletes no range. -/
theorem lwUser_noRange (k e : GoString) (he : e ≠ []) :
    ¬ admitsDelete (fun t => ∃ k o top, LeasingDataKey lwPfx k ∧ lwWrite k o top ∧ t = singleTxn top) k e := by
  intro h
  obtain ⟨k', o, top, -, hw, ht⟩ := h { opDeleteModel k [] with base := { (opDeleteModel k []).base with rangeEnd := e } }
    (by simp [op_simps]) (by simp [op_simps]) rfl
  simp only [singleTxn, TxnModel.mk.injEq, List.cons.injEq, and_true, true_and] at ht
  rcases hw with ⟨v, -, rfl⟩ | ⟨-, rfl⟩
  · cases ht
  · injection ht with ht
    have := congrArg (fun o : OpFull => o.base.rangeEnd) ht
    simp [op_simps] at this
    exact he this

/-- The check's transaction only reads. -/
theorem lwCheckTxn_reads (k : GoString) : kmTxnReads (lwCheckTxn k) := by
  refine ⟨by simp [lwCheckTxn, txnWireOf, opWire, txn.txnReadonly, txn.opIsGet],
    by simp [lwCheckTxn, TxnModel.linearizable, TxnOp.linearizable, op_simps], ?_⟩
  intro o ho
  simp only [lwCheckTxn, List.append_nil, List.mem_cons, TxnOp.get.injEq, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> exact ⟨by simp [op_simps], (opGet_served _).1⟩

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
  [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem leasingClientLaw_holds : leasingClientLaw (GF := GF) (hG := hG) := by
  intro π cl eps t V Γ γ ℓ osl
  intro hγ hauth hlm hls hne hAs hW hpfx hk
  letI : EtcdModel GF := etcdModelOfKV γ
  iintro ⟨#Hp, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1, #Hopts⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  isplitl []
  · have h := isLeasingEtcdClient_of_new cl eps t V Γ γ ℓ
      (fun t => ∃ k o top, LeasingDataKey lwPfx k ∧ lwWrite k o top ∧ t = singleTxn top) osl [withTTLM (W64 2)]
      hγ hauth hlm hls hne hAs (by rw [hpfx]; exact hW) (by rw [hpfx]; exact hk) (fun _ => lwUser_ok) lwUser_noRange
      (by intro cx; simp only [sessOptsFold, withTTLM, SessionOpts.init, List.foldl]; split <;> rfl)
    rw [hpfx] at h
    unfold lwTxn
    iapply h
    iframe #
  · iintro %k
    ihave #Hreads := kmReads_of_kmR γ (leaseR ℓ) $$ Hinv
    ihave ⟨%kv, #Hkv, #HT⟩ := readTxnKV_of_new cl eps _ Γ γ (fun t => t = lwCheckTxn k) [] hγ hauth
      (by rintro t rfl; exact lwCheckTxn_reads k) hAs $$ [$Pc $Pctx $Hcl $Hnp $Hm $Hreads $H1]
    iunfold lwReader
    iexists kv
    iframe Hkv HT

theorem wp_leasingCheck : leasingCheck.spec (GF := GF) (hG := hG) :=
  leasingCheck.wp_proof client.v3.wp_OpGet EtcdGrove.ResponseOp.GetResponseRange.wp_proof mirrorOf.wp_proof
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

theorem wp_leasingRound : leasingRound.spec (GF := GF) (hG := hG) :=
  leasingRound.wp_proof wp_leasingCheck client.v3.wp_OpPut client.v3.wp_OpDelete
    leasing.leasingKV.wp_Get leasing.leasingKV.wp_Put leasing.leasingKV.wp_Txn leasing.txnLeasing.wp_Then
    leasing.txnLeasing.wp_Commit context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    strconv.Itoa.wp_proof sync.WaitGroup.wp_Add sync.WaitGroup.wp_Done sync.WaitGroup.wp_Wait

/-- **The leasing workload** (see the file header). -/
theorem wp_RunLeasing : RunLeasing.spec (GF := GF) (hG := hG) :=
  RunLeasing.wp_proof (newClient.wp_proof zap.NewNop.wp_proof EtcdGrove.etcdstart.wp_NewClients) ended.wp_proof
    client.v3.Client.wp_Close leasing.wp_NewKV concurrency.wp_WithTTL wp_leasingRound strconv.Itoa.wp_proof
    sync.WaitGroup.wp_Add sync.WaitGroup.wp_Done sync.WaitGroup.wp_Wait sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    leasingClientLaw_holds

end links

end etcd_dist_client
end EtcdGrove
end Perennial
