/- Lean-first (no Rocq counterpart).

# A read transaction's reply, at the model of the history a client saw (2026-12-24)

`km_readTxn`: what `txn.Commit.spec` says of a transaction of gets, each at the current revision or an earlier one
(`readTxn os`, `txnRespsAt`), as the transaction libraries' result `readTxnResult`: each get's range response on etcd's
state at the revision it reads (`km_etcdState_at`: one of the history's).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KMTxnDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- A read transaction's branch, on the wire. -/
theorem readTxn_branch (os : List OpFull) :
    (txnWireOf (readTxn os)).branch true = (os.map TxnOp.get).map opWire := rfl

theorem readTxn_readonly (os : List OpFull) : txn.txnReadonly (txnWireOf (readTxn os)) = true := by
  unfold txn.txnReadonly txnWireOf readTxn
  simp only [List.map_nil, List.append_nil, List.all_eq_true, List.mem_map]
  rintro op ⟨op', ⟨o, -, rfl⟩, rfl⟩
  simp only [opWire, txn.opIsGet]

/-- The results of a read transaction: each get's on the key-values at the revision it reads. -/
theorem readTxn_runRes (σ : KVState) (os : List OpFull)
    (hok : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (readTxn os))).1 = true) :
    txnRunRes σ (txnWireOf (readTxn os)) = os.map fun o =>
      TxnOpResult.range (rangeSel (σ.at (σ.readRev o.base.rev)).kvs o)
        (rangeIn (σ.at (σ.readRev o.base.rev)).kvs (rangeWireOf o)).length := by
  have hok' : txn.txnOk σ.kvs (txnWireOf (readTxn os)) = true := hok
  unfold txnRunRes txn.runRes
  rw [ite_eq_left (readTxn_readonly os), hok', readTxn_branch, List.map_map, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  simp only [Function.comp, opWire, txn.getRes, (wire_fields o).2.2.1, wire_rangeSel]

section km
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **Every state of a log the client saw is etcd's at its revision.** -/
theorem km_etcdState_at (γ : KMNames) (σ : KVState) (pfx : GoString) (h : kvLogOk σ) (n : Nat) (hn : n ≤ σ.rev) :
    monoListLbOwn (GF := GF) γ.ch σ.changes ⊢
      □ kmEtcdState γ (W64 (n : Int)) pfx (txn.underPfx pfx (σ.at n).kvs) ∗
      ⌜EtcdStateWf pfx (txn.underPfx pfx (σ.at n).kvs)⌝ := by
  have hrl := kvLogOk_rev σ h
  have hll : σ.log.length = σ.changes.length + 1 := rfl
  have hat : (σ.at n).kvs = mvcc.stateAt σ.log n := by
    have := kvStateOf_at_kvs σ.log (lt := σ.leases) n (by omega)
    rwa [← h.1] at this
  obtain ⟨-, -, h63, hw, hs, hk⟩ := h
  rw [List.take_of_length_le (by omega)] at hw hs hk
  have hz : sint.Z (W64 (n : Int)) = n := by word
  rw [hat]
  iintro #Hlb
  isplitl
  · imodintro
    unfold kmEtcdState
    iexists σ.log
    isplitl
    · unfold kmLog
      iexists σ.changes
      iframe Hlb
      ipureintro
      exact ⟨List.prefix_refl _, hw, by omega, hs, hk⟩
    ipureintro
    exact ⟨by rw [hz]; omega, by rw [hz]; omega, by rw [hz, Int.toNat_natCast]⟩
  · ipureintro; exact txn.stateAtPfx_wf σ.log n pfx

/-- **A read transaction's reply** (see the file header). -/
theorem km_readTxn (γ : KMNames) (lo : w64) (pfx : GoString) (os : List OpFull) (resp : Loc) (m : TxnRespM)
    (σ : KVState) (hop : ∀ o ∈ os, readOpOk pfx o) (hok : kvLogOk σ) (h1 : 1 ≤ σ.rev) (h63 : kvRevFits σ.rev)
    (hlin : os.any (fun o => !o.base.serializable) = true → sint.Z lo ≤ (σ.rev : Int))
    (hsucc : m.succeeded =
      (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (readTxn os))).1)
    (hrel : txnRespsAt σ (txnWireOf (readTxn os)) m.succeeded m.resps)
    (hrev : m.hdr.revision = W64 (σ.rev : Int)) :
    txnRespMsg (GF := GF) resp m ∗ monoListLbOwn γ.ch σ.changes ⊢
      readTxnResult (EM := etcdModelOfKV γ) pfx lo os resp GoInterface.nil := by
  have hs : m.succeeded = true := hsucc.trans rfl
  obtain ⟨hr1, hr2⟩ := hrel
  have hr2 := hr2 (readTxn_readonly os)
  rw [hs, readTxn_branch] at hr1 hr2
  rw [readTxn_runRes σ os (hsucc.symm.trans hs)] at hr1
  have h63 := h63.lt
  have hrc := kvLogOk_rev σ hok
  have hz : sint.Z (W64 (σ.rev : Int)) = (σ.rev : Int) := by word
  iintro ⟨#H, #Hlb⟩
  iunfold txnRespMsg at H
  icases H with ⟨%Hrn, %h, %sl, %ps, #Hh, #Hhf, #Hok, #Hsl, #Hps, #Hrs⟩
  iunfold hdrFull at Hhf
  icases Hhf with ⟨%Hhn, -, -, #Hrev, -, -⟩
  ihave ⟨%Hl, #Ht⟩ := txnOpRespsAt_of false ps (os.map TxnOp.get) _ m.resps (fun op ho => by
    obtain ⟨o, hmem, rfl⟩ := List.mem_map.1 ho
    exact ⟨trivial, fun o' he => by cases he; exact ⟨rfl, (hop _ hmem).2.2⟩⟩) hr1 $$ Hrs
  ihave ⟨#Hreach, -⟩ := km_reached_of γ σ.changes σ.rev (by omega) (by omega) $$ Hlb
  rw [hs, hrev]
  unfold readTxnResult
  iright
  isplitl []
  · ipureintro; rfl
  iexists _, h, sl, ps
  iframe Hh Hrev Hok Hsl Hps Hreach
  isplitl []
  · ipureintro; exact Hhn
  isplitl []
  · ipureintro
    exact ⟨by simpa using Hl.1, fun h => by rw [hz]; exact hlin h, by rw [hz]; omega, by rw [hz]; omega⟩
  iintro !> %i %p %o %Hp %Ho
  have ho := List.mem_of_getElem? Ho
  have hle := (hr2 (rangeWireOf o) (List.mem_map.2 ⟨.get o, List.mem_map_of_mem ho, by simp only [opWire]⟩)).1
  rw [(wire_fields o).2.2.1] at hle
  -- the revision the get reads
  have hrr : readRevAt (W64 (σ.rev : Int)) o = W64 (σ.readRev o.base.rev : Int) ∧
      1 ≤ σ.readRev o.base.rev ∧ σ.readRev o.base.rev ≤ σ.rev := by
    unfold readRevAt KVState.readRev
    split
    · exact ⟨rfl, h1, Nat.le_refl _⟩
    · refine ⟨by word, by word, by word⟩
  obtain ⟨hrr, hr1', hrle⟩ := hrr
  have hzr : sint.Z (W64 (σ.readRev o.base.rev : Int)) = (σ.readRev o.base.rev : Int) := by word
  ihave ⟨#Hst, %Hwf⟩ := km_etcdState_at γ σ pfx hok _ hrle $$ Hlb
  iexists _, _
  rw [hrr, etcdModelOfKV_etcdState, v3rpc.rangeSel_underPfx pfx _ o (hop o ho).2.1]
  iframe Hst
  isplitl []
  · ipureintro; exact ⟨Hwf, by rw [hzr]; omega, by rw [hzr, hz]; omega⟩
  iapply Ht $$ %i %p %(.get o) %_ %Hp [] []
  · ipureintro; rw [List.getElem?_map, Ho]; rfl
  · ipureintro; rw [List.getElem?_map, Ho]; rfl

end km

end client
end EtcdGrove
end Perennial
