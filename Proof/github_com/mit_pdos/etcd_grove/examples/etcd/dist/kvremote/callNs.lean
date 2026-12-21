/- Lean-first (no Rocq counterpart).

The proof of `call` through the namespace wrapper (`call_ns.spec`, etcd-grove#100): txnwork's `call.wp_proof`
with each kind's call through the view (`callRange_ns`, `callPut_ns`, `callDel_ns`, `callTxn_ns`); a generated
input's prefixed requests are small (`opSizeOk_ns_of_small`); the outputs are compared with the model's at the
view of the state the update fired at, under `NsKeys` (`txn_outEqualW` for a transaction's reply).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallsNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnGen

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open EtcdGrove.etcd_dist

section pure
variable [GooseExts]

/-- A transaction's output at a refusal of the apply (`Fail 1`) is the model's, unless the handler's
check refuses it. -/
theorem outOkAt_knf_ns (m : InM) (hg : GenIn m) (hk : m.kind = W64 3) (σ : KVState)
    (hl : leaseZ σ.kvs) (hr : txnRefusedAt (txW m) σ) (hs : ¬ staticRef m) :
    outOkAt m (gstOf σ) (failOutM (W64 1)) := by
  obtain ⟨hchk, -, -, -, -, htm⟩ := genIn_txn m hg hk
  have hnone : txnRefusal (txW m) = none := by
    exact Classical.byContradiction fun h => hs ⟨hk, h⟩
  have hbo : ((branchOkL m (-1) m.thn).2 && (branchOkL m (-1) m.els).2) = true := by
    rw [txnRefusal_iff m hchk htm] at hnone
    by_cases h : ((branchOkL m (-1) m.thn).2 && (branchOkL m (-1) m.els).2) = true
    · exact h
    · rw [if_neg h] at hnone; cases hnone
  unfold outOkAt
  rw [(mrunL_txn_knf m hchk hk σ hl htm hbo hr).1]
  exact outEqualL_fail _ _ _ (by decide)

/-- The handler's duplicate-key refusal: the model's `Fail 2` at every store, which it leaves. -/
theorem outOkAt_dup_ns (m : InM) (hg : GenIn m) (hk : m.kind = W64 3)
    (hd : txnRefusal (txW m) ≠ none) :
    ∀ st, (mrunL m st).1 = st ∧ outOkAt m st (failOutM (W64 2)) := by
  obtain ⟨hchk, -, -, -, -, htm⟩ := genIn_txn m hg hk
  intro st
  have h := mrunL_txn_dup m hchk hk st htm hd
  unfold outOkAt
  rw [h]
  exact ⟨rfl, outEqualL_fail _ _ _ (by decide)⟩

/-- A generated transaction is never refused for too many operations. -/
theorem no_tooMany_ns (m : InM) (hg : GenIn m) (hk : m.kind = W64 3) (e : v3rpc.CheckErr)
    (he : txnRefusal (txW m) = some e) (hd : e.desc = go_etcd_io.etcd.cache.v3.tooManyOpsDesc) :
    False := by
  obtain ⟨hchk, -, -, -, -, htm⟩ := genIn_txn m hg hk
  rw [txnRefusal_iff m hchk htm] at he
  split at he
  · cases he
  · cases he
    revert hd
    unfold go_etcd_io.etcd.cache.v3.tooManyOpsDesc v3rpc.CheckErr.desc
    decide


/-- A generated range's prefixed request is small. -/
theorem genIn_range_ns (m : InM) (h : GenIn m) (hk : m.kind = W64 0) :
    opSizeOk ((opGetModel m.key (rangeOptsM m.end_ m.opt)).pfx nsPfx) := by
  obtain ⟨⟨-, -, hr, -⟩, -⟩ := h
  obtain ⟨hkey, he, -⟩ := hr hk
  have hne := wks_ne _ hkey
  obtain ⟨h1, h2, h3⟩ := getModel_size m.key m.end_ m.opt hne
  have := endOk_len _ he
  apply opSizeOk_ns_of_small
  rw [h1, h3, wks_len _ hkey]
  simp only [List.length_nil]
  omega

/-- A generated put's key is not empty and its prefixed request is small. -/
theorem genIn_put_ns (m : InM) (h : GenIn m) (hk : m.kind = W64 1) :
    m.key ≠ [] ∧ opSizeOk ((opPutModel m.key m.val (putOptsM m.ign)).pfx nsPfx) := by
  obtain ⟨⟨-, -, -, hp, -⟩, -⟩ := h
  obtain ⟨hkey, hiv⟩ := hp hk
  refine ⟨wks_ne _ hkey, ?_⟩
  apply opSizeOk_ns_of_small
  have hv := ignVal_len hiv
  have hkl := wks_len _ hkey
  unfold putOptsM
  by_cases h1 : m.ign &&& W64 1 = W64 0 <;> by_cases h2 : m.ign &&& W64 2 = W64 0 <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
    simp [opPutModel, opFold, OpFull.putInit, withIgnoreValueM, withIgnoreLeaseM,
      OpFull.newOp, OpModel.zero] <;> omega

/-- A generated delete's prefixed request is small. -/
theorem genIn_del_ns (m : InM) (h : GenIn m) (hk : m.kind = W64 2) :
    opSizeOk ((opDeleteModel m.key (delOptsM m.end_)).pfx nsPfx) := by
  obtain ⟨⟨-, -, -, -, hd, -⟩, -⟩ := h
  obtain ⟨hkey, he⟩ := hd hk
  have hne := wks_ne _ hkey
  have hel := endOk_len _ he
  have hkl := wks_len _ hkey
  apply opSizeOk_ns_of_small
  unfold delOptsM endOptsM
  by_cases h1 : m.end_ = fromKeyS
  · rw [h1]
    simp [opDeleteModel, opFold, OpFull.deleteInit, withFromKeyM, hne, fromKeyS, OpFull.newOp,
      OpModel.zero]
    omega
  · by_cases h2 : m.end_ = []
    · rw [h2]
      simp [opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp, OpModel.zero, fromKeyS]
      omega
    · simp [h1, h2, opDeleteModel, opFold, OpFull.deleteInit, withRangeM, OpFull.newOp, OpModel.zero]
      omega

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem call_ns.wp_proof (wp_callRange : callRange_ns.spec (GF := GF) (hG := hG))
    (wp_callPut : callPut_ns.spec (GF := GF) (hG := hG))
    (wp_callDel : callDel_ns.spec (GF := GF) (hG := hG))
    (wp_callTxn : callTxn_ns.spec (GF := GF) (hG := hG)) :
    call_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ R x m Q hAs hg
  wp_start as ⟨Hlt, #Hin, #Hkc, #Hsn, Hupd⟩
  ihave #Hin' := Hin
  iunfold inOwn at Hin'
  icases Hin' with ⟨%hf, -⟩
  obtain ⟨hkx, hkey, hval, hend, hign, hopt, hprev⟩ := hf
  have hkr : 0 ≤ sint.Z m.kind ∧ sint.Z m.kind < 4 := ⟨hg.1.1, hg.1.2.1⟩
  wp_auto
  unfold callUpdNs callResNs
  wp_if_destruct
  · -- a range
    have hk : m.kind = W64 0 := by rw [← hkx]; exact Hif
    obtain ⟨hkey0, hopt0, -⟩ := genIn_range m hg hk
    have hsz := genIn_range_ns m hg hk
    simp only [hk, ↓reduceIte]
    icases Hupd with #Hupd
    rw [hkey, hend, hopt]
    wp_apply wp_callRange cl γ R m.key m.end_ m.opt Q hAs hkey0 hopt0 hsz $$ [$Hlt]
      as %y ⟨Hlt, Hy⟩
    · iframe #
    iapply HΦ
    iframe Hlt
    icases Hy with (Hy | ⟨%σ, %ym, #HQ, Hy, %Hok⟩)
    · ileft; iexact Hy
    · iright
      iexists ym
      iframe Hy
      iright
      iexists σ
      iframe HQ
      ipureintro
      intro hns _ hgs _
      have ho := outOkAt_range m hk (gstOf (viewSt nsPfx σ)) ym (Hok.2 hns hgs)
      exact ⟨ho, outShape_range m hk ym (outOkAt_fail m _ ym ho (mrunL_range_fail m hk _)) Hok.1.1 Hok.1.2⟩
  have hk0 : m.kind ≠ W64 0 := by rw [← hkx]; exact Hif
  simp only [hk0, ↓reduceIte]
  wp_if_destruct
  · -- a put
    have hk : m.kind = W64 1 := by rw [← hkx]; exact Hif
    obtain ⟨hign0, -⟩ := genIn_put m hg hk
    obtain ⟨hkey0, hsz⟩ := genIn_put_ns m hg hk
    simp only [hk, ↓reduceIte, _root_.true_or]
    rw [hkey, hval, hign, hprev]
    wp_apply wp_callPut cl γ R m.key m.val m.ign m.prev Q hAs hkey0 hign0 hsz $$ [$Hlt Hupd]
      as %y ⟨Hlt, Hy⟩
    · iframe #
      iframe
    iapply HΦ
    iframe Hlt
    icases Hy with (Hy | ⟨%σ, %ym, HQ, Hy, %Hok⟩)
    · ileft; iexact Hy
    · iright
      iexists ym
      iframe Hy
      iright
      iexists σ
      iframe HQ
      ipureintro
      intro hns _ _ _
      rw [Hok hns]
      exact ⟨outOkAt_put m hk _, outShape_putIn m hk _ _ _ _ _⟩
  have hk1 : m.kind ≠ W64 1 := by rw [← hkx]; exact Hif
  simp only [hk1, ↓reduceIte]
  wp_if_destruct
  · -- a delete
    have hk : m.kind = W64 2 := by rw [← hkx]; exact Hif
    obtain ⟨hkey0, -⟩ := genIn_del m hg hk
    have hsz := genIn_del_ns m hg hk
    simp only [hk, ↓reduceIte, _root_.or_true]
    rw [hkey, hend, hprev]
    wp_apply wp_callDel cl γ R m.key m.end_ m.prev Q hAs hkey0 hsz $$ [$Hlt Hupd]
      as %y ⟨Hlt, Hy⟩
    · iframe #
      iframe
    iapply HΦ
    iframe Hlt
    icases Hy with (Hy | ⟨%σ, %ym, HQ, Hy, %Hok⟩)
    · ileft; iexact Hy
    · iright
      iexists ym
      iframe Hy
      iright
      iexists σ
      iframe HQ
      ipureintro
      intro hns _ hgs _
      rw [Hok hns hgs]
      exact ⟨outOkAt_del m hk _, outShape_delIn m hk _ _ _ _⟩
  -- a transaction
  have hk2 : m.kind ≠ W64 2 := by rw [← hkx]; exact Hif
  have hk : m.kind = W64 3 := by
    have h0 : m.kind ≠ W64 0 := hk0
    have h1 : m.kind ≠ W64 1 := hk1
    have h2 : m.kind ≠ W64 2 := hk2
    have hlo : 0 ≤ m.kind.toInt := hkr.1
    have hhi : m.kind.toInt < 4 := hkr.2
    have e0 : m.kind.toInt ≠ 0 := fun h => h0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have e1 : m.kind.toInt ≠ 1 := fun h => h1 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have e2 : m.kind.toInt ≠ 2 := fun h => h2 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have e3 : m.kind.toInt = 3 := by omega
    exact BitVec.eq_of_toInt_eq (by rw [e3]; rfl)
  obtain ⟨hchk, -, -, -, -, htm⟩ := genIn_txn m hg hk
  simp only [hk2, ↓reduceIte, _root_.false_or, _root_.or_self]
  have hns' : ¬ (m.kind = W64 1 ∨ m.kind = W64 2) := by
    rintro (h | h)
    · exact hk1 h
    · exact hk2 h
  wp_apply wp_callTxn cl γ R x m Q hAs hg hk $$ [$Hlt Hupd]
    as %y ⟨Hlt, Hy⟩
  · iframe #
    iframe
  iapply HΦ
  iframe Hlt
  icases Hy with (Hy | ⟨%σ, HQ, Hy, %Hr⟩ | ⟨Hy, %Hd⟩ | ⟨Hy, %Hd⟩ | ⟨%σ, %ok, %ms, %rv, HQ, Hy, %Hok⟩)
  · ileft; iexact Hy
  · -- the apply's key-not-found refusal
    iright
    iexists _
    iframe Hy
    iright
    iexists σ
    have hres : txnResAt (txnWireOf ((txnOfIn m).pfx nsPfx)) Q σ = Q σ := by
      unfold txnResAt
      rw [txnWireOf_pfx, txnReadonly_pfx]
      simp [Hr.1]
    rw [hres]
    isplitl [HQ]
    · iexact HQ
    · ipureintro
      exact fun hns hs _ hl => ⟨outOkAt_knf_ns m hg hk _ (leaseZ_viewSt σ hns hl) (Hr.2 hns) hs, outShape_fail m _⟩
  · -- the handler's duplicate-key refusal
    obtain ⟨e, he, -⟩ := Hd
    have hd : txnRefusal (txW m) ≠ none := by rw [he]; simp
    iright
    iexists _
    iframe Hy
    ileft
    ipureintro
    exact ⟨⟨hk, hd⟩, outShape_fail m _, outOkAt_dup_ns m hg hk hd⟩
  · -- too many operations: never, for a generated transaction
    obtain ⟨e, he, hd⟩ := Hd
    exact (no_tooMany_ns m hg hk e he hd).elim
  · -- the reply
    iright
    iexists _
    iframe Hy
    iright
    iexists σ
    iframe HQ
    ipureintro
    exact fun hns _ hgs hl => ⟨txn_outEqualW m hchk hk _ (keysIn_of_goodSt _ hgs) (leaseZ_viewSt σ hns hl) htm ok ms rv
      (Hok hns),
      outShape_txn m hk rv ok ms⟩

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
