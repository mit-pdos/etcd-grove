/-
Lean-first (no Rocq counterpart).

# `quotaTxn` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaTxn
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Proof.go_etcd_io.etcd.client.v3.TxnPlainSpec
public import Spec.go_etcd_io.etcd.client.v3.txn__CommitO
public import Proof.go_etcd_io.etcd.client.v3.KMTxnDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkCalls

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- The transaction: a put, no comparison. -/
abbrev quTxn (k v : GoString) : TxnModel := ⟨[], [.put k v (W64 0)], []⟩

theorem quTxn_ok (k v : GoString) (hk : k.length ≤ 100) (hv : quSized v) :
    txn.txnReadonly (txnWireOf (quTxn k v)) = false ∧ txnSizeOk (txnWireOf (quTxn k v)) ∧
    txn.txnPlainK (txnWireOf (quTxn k v)) ∧ txnDepthOk (txnWireOf (quTxn k v)) := by
  unfold quSized at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [txnWireOf, opWire, txn.txnReadonly, txn.opIsGet]
  · refine txnSizeOk_of_bounds (N := 2 ^ 20) (M := 3) ⟨?_, ?_, ?_⟩ ?_ (by decide)
    · intro c hc; simp [txnWireOf] at hc
    · intro o ho
      simp [txnWireOf, opWire] at ho
      subst ho
      simp only [TxnOp.bytesLe]; exact ⟨by omega, by omega⟩
    · intro o ho; simp [txnWireOf] at ho
    · simp [TxnModel.nodes, txnWireOf, opWire, TxnOp.nodes]
  · simp [txn.txnPlainK, txn.opsPlainK, txn.opPlainK, txnWireOf, opWire]
  · simp [txnDepthOk, txnWireOf, opWire, txnModelDepth, txnOpDepth, txnOpsDepth, EtcdPb.pbRecursionLimit]

/-- **It steps the store as the put does.** -/
theorem quTxn_step (k v : GoString) (σ : KVState) :
    kvOpStep (.txn (txnWireOf (quTxn k v))) σ = kvOpStep (.put (putKeyOp k v)) σ := by
  rw [kvOpStep_txn_km σ (quTxn k v) (by constructor <;> simp [TxnOp.plain])
    (by intro o ho; simp at ho; subst ho; simp [TxnOp.kmFree]), kvOpStep_putKey_eq']
  simp [txn.srvRunTxn, txnWireOf, opWire, TxnModel.branch, txn.txnOk, txn.srvOps_cons, txn.srvOps_nil, txn.srvOp]
  simp [txn.putChangeOf, txn.putValOf, txn.putLeaseOf, putKeyOp]

set_option maxHeartbeats 3200000 in
theorem quotaTxn.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG))
    (wp_Txn : kv.Txn.spec (GF := GF) (hG := hG))
    (wp_Then : txn.Then.specPlain (GF := GF) (hG := hG))
    (wp_Commit : txn.Commit.specO (GF := GF) (hG := hG)) :
    quotaTxn.spec (GF := GF) (hG := hG) := by
  intro π Γ cl eps g σ₀ b key hAs hkey
  wp_start as ⟨Hlt, #Hcl, #Hinv, #Hb⟩
  iunfold quCl at Hcl
  icases Hcl with ⟨%Hauth, %api, %mp, %V, #Hkc, -, -⟩
  ihave #HcliKV := kvClientAt_kv cl api eps V Γ $$ Hkc
  ihave #Hkv := isKv_of_kvClientAt cl api eps V Γ Hauth $$ Hkc
  ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
  ihave #Hobj : kvObjAt api eps $$ []
  · iapply kvObjAt_of_kvClientAt cl api eps V Γ $$ Hkc
  ihave #Hnil := optsAt_nil (GF := GF)
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  wp_apply (wp_slice_make2 (V := w8) (W64 16384)) as %vsl ⟨Hvsl, -⟩
  · ipureintro; decide
  ihave ⟨%v, Hvsl, %Hv⟩ : (∃ v : GoString, vsl ↦* v ∗ ⌜v.length = 16384⌝ : IProp GF) $$ [Hvsl]
  · iexists _
    iframe Hvsl
    ipureintro
    rw [List.length_replicate]
  (try wp_auto)
  wp_apply wp_bytes_to_string vsl v (DFrac.own 1) $$ [Hvsl] as -
  · iexact Hvsl
  (try wp_auto)
  wp_apply (wp_OpPut key v slice.nil []) $$ [] as %op1 #Hop1
  · iframe #
    ipureintro
    simp [opPutModel, OpFull.putPanics, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]
  (try wp_auto)
  wp_apply wp_slice_literal (l := [op1])
  isplitr
  · ipureintro; rfl
  iintro %tsl ⟨Htsl, -⟩
  ipersist Htsl
  ihave #Hops := etcd_auth.opsAt_one (GF := GF) _ op1 (opPutModel key v []) $$ [Htsl Hop1]
  · iframe #
  (try wp_auto)
  wp_apply (wp_Txn api eps ctx cd) $$ [] as %tv ⟨%tp, %Htv, Htx, #Hkt⟩
  · iframe #
  subst Htv
  (try wp_auto)
  wp_apply (wp_Then tp eps ctx cd TxnBuild.empty _ [opPutModel key v []] [.put key v (W64 0)]) $$ [Htx] as Htx
  · iframe Htx; iframe #
    ipureintro
    refine ⟨?_, rfl, rfl⟩
    simp [txnOpOf, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]
  (try wp_auto)
  ihave Htx : txnObjAt (GF := GF) tp eps ctx cd ⟨quTxn key v, false, true, false⟩ $$ [Htx]
  · iExactEq Htx
    simp [TxnBuild.empty, TxnModel.empty, quTxn]
  obtain ⟨hro, hsz, hpl, hdp⟩ := quTxn_ok key v hkey Hv
  ihave Hau := quWriteAu Γ.kv g σ₀ b (.txn (txnWireOf (quTxn key v))) key v (quTxn_step key v)
    (by simp [kvOpCosts, txnWireOf, opWire, quTxn, apply.txnHasPut, apply.txnOpsHasPut, apply.txnOpHasPut]) Hv $$ [Hinv Hb]
  · iframe #
  wp_apply (wp_Commit tp eps api Γ.kv none false ctx cd ⟨quTxn key v, false, true, false⟩ (fun _ => quPutQ g b key))
    $$ [Hlt Htx Hau] as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Htx
    iframe #
    isplitl []
    · ipureintro; exact hdp
    isplitl []
    · ipureintro; intro _; exact KVOp.inWO_none _
    isplitl [Hau]
    · iright
      isimp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
      iright; iright; ileft
      iframe Hau
      ipureintro; exact ⟨hro, hpl⟩
    ipureintro; exact hsz
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, -, HQ, -⟩ | ⟨%Herr, #Hke, -⟩)
  · ileft
    rw [hro]
    isimp only [Bool.false_eq_true, ↓reduceIte] at HQ
    iframe HQ
    ipureintro; exact Herr
  · iright
    iunfold quErr
    iunfold kvErr at Hke
    icases Hke with ⟨-, #Hst, -⟩
    iframe Hst
    ipureintro; exact Herr.1

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
