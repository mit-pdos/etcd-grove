/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__run.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__run
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__safePending
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__Unlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__CommitAndStop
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

theorem backend.backend.run.wp_proofG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hSP : backend.batchTx.safePending.specG (GF := GF) (hG := hG))
    (hlock : backend.batchTx.lock.specG (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.specG (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.specG (GF := GF) (hG := hG))
    (hCS : backend.batchTxBuffered.CommitAndStop.specG (GF := GF) (hG := hG)) :
    backend.backend.run.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b sc dc γsc γdc u d tg
  wp_start as ⟨#Hb, #Hsc, #Hbi, Hdcp, Hrt, Hq, Hus⟩
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with
    ⟨%t, %rt, %db, %lg, #Ht, #Hrt, #Hlg, #Hlgn, #Hmi, #Hbe, #Hm, #Hrg, #Hmug, #Hisdb, #Hci, %HP⟩
  icases isBackendG_S G γ P W Pk b Pr $$ Hb with ⟨%Pkh, %Sv, %HkC, #HbS⟩
  unfold isStopChansAtMG
  icases Hsc with ⟨#Hscf, #Hdcf, #Hscb, #Hdcb, #Hinv, #Htg0⟩
  ihave #Hscc := ownBroadcastChan_is_chan _ _ _ _ $$ Hscb
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply (lc := 2) time.wp_NewTimer as %tm %tch %γt #Htm
  ihave #Htm' := Htm
  iunfold time.isTimer at Htm'
  icases Htm' with ⟨#HtC, #HtI, #HtR, #Hbag⟩
  ihave #Htch := is_bag_is_chan _ _ _ $$ Hbag
  ihave Hus : (∃ u : Nat, ghostVar γ.used (1 : Qp).half u) $$ [Hus]
  · iexists u; iexact Hus
  wp_for
  icases Hus with ⟨%u, Hus⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplitr
    · ipureintro; rfl
    iframe Htch
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbag
    inext
    iintro %v -
    wp_auto
    rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"safePending") #t]
    wp_call
    wp_apply (lc := 2) (hSP G γ P W Pk Pr b t u) $$ [$Hq $Hus] as %p ⟨Hq, Hus, Hp⟩
    · iframe #
    by_cases hp : p = W64 0
    · subst hp
      wp_auto
      wp_apply (_root_.Perennial.time.Timer.wp_Reset tm tch γt d) $$ [$Htm] as %bb -
      wp_for_post
      iframe
      iexists u
      iexact Hus
    · icases Hp with (%Hp0 | #Hlb)
      · exact absurd Hp0 hp
      rw [decide_eq_false hp]
      wp_auto
      rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"Commit") #t]
      wp_call
      wp_auto
      rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"lock") #t]
      wp_call
      wp_apply (hlock G γ P W Pk Pr b t (1 : Qp).half.half) $$ [$Hq] as ⟨%st, Hl, %Hfo, ⟨HG, HWv, HWR, HPr⟩, Hq⟩
      · iframe #
      ihave Hl := batchLocked_W γ P b st $$ Hl
      ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
      ihave #Hlb0 := backend.cntLb_zero (GF := GF) γ
      wp_apply (hC G γ P W Pk Pkh Sv Pr HkC b t rt st false false 1 u iprop(True) (fun _ => iprop(True)) (vData P (st.C, st.R)) false [] iprop(True) ⊤ 0 iprop(True)
          CoPset.subseteq_top (fun h => absurd h (by decide))) $$ [$Hl $HG $HWR $HPr Hus HWv]
        as ⟨-, -, HWR, HPr, Hpo, Hpost, Hcnt⟩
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
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        iframe Hus Hlb
        isplitr
        · iapply commitReqD_trueG
        isplitr
        · ipureintro; exact ⟨List.nodup_nil, by simp⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        try iframe Hlb0
        iexact HWv
      unfold payOut
      rw [if_pos ⟨rfl, rfl⟩]
      icases Hpo with ⟨%u', Hus⟩
      try simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hpost with ⟨%st2, %db2, Hown, Hph2, Hg2, HG2, %Hfin⟩
      icases Hcnt with ⟨-, HWv⟩
      rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"Unlock") #t]
      wp_call
      unfold batchPhys
      icases Hph2 with ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
      rw [Hfin.2.2.1]
      wp_auto
      wp_apply (hBU G γ P W Pk Pr b t) $$ [$Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu Hg2 HG2 HWv HWR HPr]
      · iframe #
        ileft
        iexists st2, db2
        rw [Hfin.2.2.2]
        iframe HG2 HWv HWR HPr Hg2
        isplitl
        · unfold batchPhys
          iexists hk
          rw [Hfin.2.2.1]
          iframe
          iframe #
        · ipureintro
          exact Hfin.1
      wp_apply (_root_.Perennial.time.Timer.wp_Reset tm tch γt d) $$ [$Htm] as %bb -
      wp_for_post
      iframe
      iexists u'
      iexact Hus
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sc, γsc
    isplitr
    · ipureintro; rfl
    iframe Hscc
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hscb
    iintro ⟨#Hsq, -⟩
    wp_auto
    imod (stop_getG G γ P W Pk b sc γsc Pr) $$ [$Hinv $Hsq $Hrt $Hlc1] with ⟨Hhalf, Hrq⟩
    iunfold stopReqG at Hrq
    icases Hrq with ⟨%Pkh', %Sv', %HkC', %X, %Y, HX, #Hreq, #HbS', Hrq⟩
    wp_apply (hCS G γ P W Pk Pkh' Sv' Pr HkC' b t X Y) $$ [$Hhalf $Hq $HX] as ⟨#Hbs, ⟨%tg', #Htg', Hout⟩, HY, Htok⟩
    · iframe #
    ihave %Htgeq := bModeTag_agree γ tg' tg $$ [Htg' Htg0]
    · iframe #
    subst tg'
    wp_for_post
    wp_apply (_root_.Perennial.time.Timer.wp_Stop tm) $$ [] as %bb -
    · ileft; iexists tch, γt; iexact Htm
    imod inv_alloc (bN.@"dbesc") ⊤ iprop((bDBOutM γ P W Pk tg ∗
        ∃ Y : IProp GF, savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y ∗ Y) ∨
      ghostVar γ.cls (1 : Qp).half ()) $$ [Hout Hrq HY]
      with #Hesc
    · inext; ileft; iframe Hout; iexists Y; iframe Hrq HY
    wp_apply (wp_broadcast_chan_close (ty := go.GoType.ChannelType go.ChanDir.sendrecv (go.GoType.StructType []))
      dc γdc (bDoneEscM γ P W Pk tg)) $$ [$Hdcp] as -
    · imodintro
      iunfold bDoneEscM
      iunfold bDoneEscX
      iexact Hesc
    iapply HΦ
    iexact Htok
  · iapply BigAndL.bigAndL_nil.2
    itrivial

theorem backend.backend.run.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hSP : backend.batchTx.safePending.spec (GF := GF) (hG := hG))
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.spec (GF := GF) (hG := hG))
    (hCS : backend.batchTxBuffered.CommitAndStop.spec (GF := GF) (hG := hG)) :
    backend.backend.run.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b sc dc γsc γdc u d tg
  wp_start as ⟨#Hb, #Hsc, #Hbi, Hdcp, Hrt, Hq, Hus⟩
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t, %rt, %db, %lg, #Ht, #Hrt, #Hlg, #Hlgn, #Hmi, #Hbe, #Hm, #Hrg, #Hmug, #Hisdb, #Hci, %HP⟩
  icases isBackend_S γ P W Pk b Pr $$ Hb with ⟨%Pkh, %Sv, %HkC, #HbS⟩
  unfold isStopChansAtM
  icases Hsc with ⟨#Hscf, #Hdcf, #Hscb, #Hdcb, #Hinv, #Htg0⟩
  ihave #Hscc := ownBroadcastChan_is_chan _ _ _ _ $$ Hscb
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply (lc := 2) time.wp_NewTimer as %tm %tch %γt #Htm
  ihave #Htm' := Htm
  iunfold time.isTimer at Htm'
  icases Htm' with ⟨#HtC, #HtI, #HtR, #Hbag⟩
  ihave #Htch := is_bag_is_chan _ _ _ $$ Hbag
  ihave Hus : (∃ u : Nat, ghostVar γ.used (1 : Qp).half u) $$ [Hus]
  · iexists u; iexact Hus
  wp_for
  icases Hus with ⟨%u, Hus⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplitr
    · ipureintro; rfl
    iframe Htch
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbag
    inext
    iintro %v -
    wp_auto
    rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"safePending") #t]
    wp_call
    wp_apply (lc := 2) (hSP γ P W Pk Pr b t u) $$ [$Hq $Hus] as %p ⟨Hq, Hus, Hp⟩
    · iframe #
    by_cases hp : p = W64 0
    · subst hp
      wp_auto
      wp_apply (_root_.Perennial.time.Timer.wp_Reset tm tch γt d) $$ [$Htm] as %bb -
      wp_for_post
      iframe
      iexists u
      iexact Hus
    · icases Hp with (%Hp0 | #Hlb)
      · exact absurd Hp0 hp
      rw [decide_eq_false hp]
      wp_auto
      rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"Commit") #t]
      wp_call
      wp_auto
      rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"lock") #t]
      wp_call
      wp_apply (hlock γ P W Pk Pr b t (1 : Qp).half.half) $$ [$Hq] as ⟨%st, Hl, %Hfo, ⟨HWv, HWR, HPr⟩, Hq⟩
      · iframe #
      ihave Hl := batchLocked_W γ P b st $$ Hl
      ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
      ihave #Hlb0 := backend.cntLb_zero (GF := GF) γ
      wp_apply (hC γ P W Pk Pkh Sv Pr HkC b t rt st false false 1 u iprop(True) (fun _ => iprop(True)) (vData P (st.C, st.R)) false [] iprop(True) ⊤ 0 iprop(True)
          CoPset.subseteq_top (fun h => absurd h (by decide))) $$ [$Hl $HWR $HPr Hus HWv]
        as ⟨-, -, HWR, HPr, Hpo, Hpost, Hcnt⟩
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
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        iframe Hus Hlb
        isplitr
        · iapply commitReqD_true
        isplitr
        · ipureintro; exact ⟨List.nodup_nil, by simp⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        try iframe Hlb0
        iexact HWv
      unfold payOut
      rw [if_pos ⟨rfl, rfl⟩]
      icases Hpo with ⟨%u', Hus⟩
      try simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hpost with ⟨%st2, %db2, Hown, Hph2, Hg2, %Hfin⟩
      icases Hcnt with ⟨-, HWv⟩
      rw [method_unfold (t := go.GoType.PointerType batchTxBuffered.ty) (m := go!"Unlock") #t]
      wp_call
      unfold batchPhys
      icases Hph2 with ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
      rw [Hfin.2.2.1]
      wp_auto
      wp_apply (hBU γ P W Pk Pr b t) $$ [$Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu Hg2 HWv HWR HPr]
      · iframe #
        ileft
        iexists st2, db2
        rw [Hfin.2.2.2]
        iframe HWv HWR HPr Hg2
        isplitl
        · unfold batchPhys
          iexists hk
          rw [Hfin.2.2.1]
          iframe
          iframe #
        · ipureintro
          exact Hfin.1
      wp_apply (_root_.Perennial.time.Timer.wp_Reset tm tch γt d) $$ [$Htm] as %bb -
      wp_for_post
      iframe
      iexists u'
      iexact Hus
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sc, γsc
    isplitr
    · ipureintro; rfl
    iframe Hscc
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hscb
    iintro ⟨#Hsq, -⟩
    wp_auto
    imod (stop_get γ P W Pk b sc γsc Pr) $$ [$Hinv $Hsq $Hrt $Hlc1] with ⟨Hhalf, Hrq⟩
    -- (2026-11-04, R2b-3d stage 3) `Close`'s caller's request, served by the stop's commit
    iunfold stopReq at Hrq
    -- (D11 (b) layer 2, the stop-path amendment) with the backend at the request's `Pkh Sv`
    icases Hrq with ⟨%Pkh', %Sv', %HkC', %X, %Y, HX, #Hreq, #HbS', Hrq⟩
    wp_apply (hCS γ P W Pk Pkh' Sv' Pr HkC' b t X Y) $$ [$Hhalf $Hq $HX] as ⟨#Hbs, ⟨%tg', #Htg', Hout⟩, HY, Htok⟩
    · iframe #
    -- (G1 (β)) the stop's tag is the stop channels'
    ihave %Htgeq := bModeTag_agree γ tg' tg $$ [Htg' Htg0]
    · iframe #
    subst tg'
    wp_for_post
    wp_apply (_root_.Perennial.time.Timer.wp_Stop tm) $$ [] as %bb -
    · ileft; iexists tch, γt; iexact Htm
    -- (2026-11-04, R2b-3c) the stop's escrow, with bbolt's database, announced by `donec`
    imod inv_alloc (bN.@"dbesc") ⊤ iprop((bDBOutM γ P W Pk tg ∗
        ∃ Y : IProp GF, savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y ∗ Y) ∨
      ghostVar γ.cls (1 : Qp).half ()) $$ [Hout Hrq HY]
      with #Hesc
    · inext; ileft; iframe Hout; iexists Y; iframe Hrq HY
    wp_apply (wp_broadcast_chan_close (ty := go.GoType.ChannelType go.ChanDir.sendrecv (go.GoType.StructType []))
      dc γdc (bDoneEscM γ P W Pk tg)) $$ [$Hdcp] as -
    · imodintro
      iunfold bDoneEscM
      iunfold bDoneEscX
      iexact Hesc
    iapply HΦ
    iexact Htok
  · iapply BigAndL.bigAndL_nil.2
    itrivial

end proof

end EtcdGrove
end Perennial
