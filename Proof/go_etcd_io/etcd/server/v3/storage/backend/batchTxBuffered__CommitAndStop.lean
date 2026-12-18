/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__CommitAndStop.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__CommitAndStop
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__Unlock
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

theorem backend.batchTxBuffered.CommitAndStop.wp_proofG
    (hlock : backend.batchTx.lock.specG (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.specG (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.specG (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.CommitAndStop.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pkh Sv Pr Hk b t X Y
  wp_start as ⟨#HbS, #Ht, Ho, Hq, HX, #Hreq⟩
  ihave #Hb := isBackendSG_isBackendG G γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with
    ⟨%t2, %rt, %db1, %lg2, #Ht2, #Hrt, #-, #-, #Hmi, #-, #-, #Hrg, #-, #-, #Hci, %HP⟩
  wp_auto
  wp_method_call
  wp_call
  wp_apply (hlock G γ P W Pk Pr b t (1 : Qp).half.half) $$ [$Hq] as ⟨%st, Hl, %Hfo, ⟨HG, HWv, HWR, HPr⟩, Hq⟩
  · iframe #
  ihave Hl := batchLocked_W γ P b st $$ Hl
  ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
  ihave #Hlb0 := backend.cntLb_zero (GF := GF) γ
  ihave #Hreq := commitReqD_of_commitReqG G γ P Pk Pkh Sv b X Y $$ Hreq
  wp_apply (hC G γ P W Pk Pkh Sv Pr Hk b t rt st false true 0 0 X (fun _ => Y) (vData P (st.C, st.R)) false [] iprop(True) ⊤ 0 iprop(True)
      CoPset.subseteq_top (fun _ => rfl)) $$ [$Hl $HG $HWR $HPr Ho Hq HX HWv]
    as ⟨HY, -, HWR, -, -, Hpost, HWv⟩
  · iframe #
    isplitr
    · ipureintro
      exact ⟨room_of_freeOk HP Hfo.1, Hfo.2, Hfo.1.2.2.2.1, fun n hn => Or.inl (Hfo.1.2.2.2.2.2 n hn)⟩
    isplitr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [vData_free P st Hfo.1.1 Hfo.1.2.2.1 Hfo.1.2.2.2.1]
      iapply thinV_refl
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · ipureintro; exact Hfo.1.2.2.2.2.1
    unfold payIn
    simp only [↓reduceIte]
    try rw [if_pos rfl]
    isplitl [Ho Hq]
    · isplitl [Ho]
      · iexact Ho
      · iexact Hq
    iframe HX
    isplitr
    · ipureintro; exact ⟨List.nodup_nil, by simp⟩
    try simp only [↓reduceIte]
    try iframe Hlb0
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact HWv
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases HY with ⟨%Dy, HY, -⟩
  icases Hpost with ⟨Hown, Hpend, #Hbs, ⟨%tg, #Htg, Hout⟩, Htok⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply (hBU G γ P W Pk Pr b t) $$ [$Hown Hpend]
  · iframe #
    iright
    iframe
  iapply HΦ
  iframe Hbs HY Htok
  iexists tg
  iframe Htg
  unfold bDBOutM
  iframe Hout HWv HWR

theorem backend.batchTxBuffered.CommitAndStop.wp_proof
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.CommitAndStop.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b t X Y
  wp_start as ⟨#HbS, #Ht, Ho, Hq, HX, #Hreq⟩
  ihave #Hb := isBackendS_isBackend γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t2, %rt, %db1, %lg2, #Ht2, #Hrt, #-, #-, #Hmi, #-, #-, #Hrg, #-, #-, #Hci, %HP⟩
  wp_auto
  wp_method_call
  wp_call
  wp_apply (hlock γ P W Pk Pr b t (1 : Qp).half.half) $$ [$Hq] as ⟨%st, Hl, %Hfo, ⟨HWv, HWR, HPr⟩, Hq⟩
  · iframe #
  ihave Hl := batchLocked_W γ P b st $$ Hl
  ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
  ihave #Hlb0 := backend.cntLb_zero (GF := GF) γ
  ihave #Hreq := commitReqD_of_commitReq γ P Pk Pkh Sv b X Y $$ Hreq
  -- (D11 (b) layer 2) the stop's commit reads the lock's `Pr`; the stop's `Unlock` drops it (packet §10.2)
  wp_apply (hC γ P W Pk Pkh Sv Pr Hk b t rt st false true 0 0 X (fun _ => Y) (vData P (st.C, st.R)) false [] iprop(True) ⊤ 0 iprop(True)
      CoPset.subseteq_top (fun _ => rfl)) $$ [$Hl $HWR $HPr Ho Hq HX HWv]
    as ⟨HY, -, HWR, -, -, Hpost, HWv⟩
  · iframe #
    isplitr
    · ipureintro
      exact ⟨room_of_freeOk HP Hfo.1, Hfo.2, Hfo.1.2.2.2.1, fun n hn => Or.inl (Hfo.1.2.2.2.2.2 n hn)⟩
    isplitr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [vData_free P st Hfo.1.1 Hfo.1.2.2.1 Hfo.1.2.2.2.1]
      iapply thinV_refl
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · ipureintro; exact Hfo.1.2.2.2.2.1
    unfold payIn
    simp only [↓reduceIte]
    try rw [if_pos rfl]
    isplitl [Ho Hq]
    · isplitl [Ho]
      · iexact Ho
      · iexact Hq
    iframe HX
    isplitr
    · ipureintro; exact ⟨List.nodup_nil, by simp⟩
    try simp only [↓reduceIte]
    try iframe Hlb0
    -- (K-17) `W` lent to the stop's commit point (given back)
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact HWv
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases HY with ⟨%Dy, HY, -⟩
  icases Hpost with ⟨Hown, Hpend, #Hbs, ⟨%tg, #Htg, Hout⟩, Htok⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply (hBU γ P W Pk Pr b t) $$ [$Hown Hpend]
  · iframe #
    iright
    iframe
  iapply HΦ
  iframe Hbs HY Htok
  -- (R2b-3c part 2) the stopped lock's client resources go with the database; (G1 (β)) at the tag
  iexists tg
  iframe Htg
  unfold bDBOutM
  iframe Hout HWv HWR

end proof

end EtcdGrove
end Perennial
