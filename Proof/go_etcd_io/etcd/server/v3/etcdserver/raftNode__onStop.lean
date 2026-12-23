/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/raftNode__onStop.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__onStop
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem raftNode.onStop.wp_proof :
    raftNode.onStop.spec (GF := GF) (hG := hG) := by
  intro E γ r
  wp_start as ⟨#Hr, Hdone, HST, Hrun, Hwt, Hwst, Hwap, ⟨%S, %p, %L, %sent, Hwvo, Hprod, #Hidx, %Ha0, #HcL⟩,
    ⟨%stm, %cid, #Hstm, Hmeta, Hpurge⟩⟩
  iunfold isRaftNode at Hr
  iNamed Hr
  iunfold isRaftNodeIfc at Hni
  icases Hni with ⟨%ni, %Hnieq, -, -, -, -, -, #HStop, -⟩
  subst Hnieq
  iunfold isRNTicker at Htki
  icases Htki with ⟨%c, #Hc, #Hcc, #HtkStop⟩
  iunfold isRNTransport at Htri
  icases Htri with ⟨%ti, %Htieq, #HSend, #HTrStop⟩
  subst Htieq
  ihave %Hsok := isWalStorage_ok st $$ Hsti
  obtain ⟨si, Hsieq⟩ := Hsok
  iunfold rnWalTok at Hwt
  icases Hwt with ⟨%st', #Hst', Hwo⟩
  icombine Hst Hst' gives %Hsteq
  have Hsteq' : st' = st := by first | exact Hsteq.symm | exact Hsteq.2.symm
  subst Hsteq'
  icombine Hst Hstm gives %Hsteq2
  have Hsteq2' : stm = st' := by first | exact Hsteq2.symm | exact Hsteq2.2.symm
  subst Hsteq2'
  iunfold rnDoneTok at Hdone
  icases Hdone with ⟨%dnc', %st2, #Hdnc', #Hst2, Hbc⟩
  icombine Hdnc Hdnc' gives %Heq
  subst Heq
  icombine Hst Hst2 gives %Hsteq3
  have Hsteq3' : stm = st2 := by first | exact Hsteq3 | exact Hsteq3.2
  subst Hsteq3'
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto_lc 1
  cases hkp : E.keep with
  | true =>
    -- (#102 item 6, 2026-12-22) the crash side keeps the records
    rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Stop")]
    wp_auto
    rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Stop")]
    wp_auto
    wp_apply HStop $$ [$Hrun] as ⟨-, Hvac⟩
    wp_apply HtkStop
    wp_apply HTrStop $$ [$HST]
    -- the WAL closed in place: the identity update over the history from the durability invariant, with the apply
    -- thread's token (`rnDurK_read_au`)
    ihave #HClose := walCloseK_spec stm γ.wal.h γ.ss si Hsieq iprop(token γ.wal.app) $$ Hsti
    subst Hsieq
    ihave Hau := rnDurK_read_au γ.node γ.id γ.walK γ.wal.h $$ Hdur Hwap
    wp_apply HClose $$ [$Hwo $Hpurge $Hau] as %cerr ⟨%hcerr, -⟩
    subst hcerr
    (try wp_auto)
    imod inv_alloc rnStopN ⊤ iprop(rnStopImage true γ ∨ token γ.sc) $$ [Hvac] with #Hesc
    · inext
      ileft
      iunfold rnStopImage
      iframe Hvac
      simp only [cond_true]
      iempintro
    wp_apply wp_broadcast_chan_close dnc γ.done (rnDoneEsc true γ) $$ [$Hbc]
    · imodintro; iunfold rnDoneEsc; iexact Hesc
    iintro -
    wp_auto
    iapply HΦ
    itrivial
  | false =>
    simp only [rnStopTok, cond_false]
    -- (R2b-1 stage 6) the records, taken out of the durability invariant; (P5) with raft's durable
    -- state, at the generation not crashed (`rnDurK_take.law`)
    iunfold rnWalView at Hwvo
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    imod rnDurK_take_law_holds γ.node γ.id γ.walK γ.wal.h _ rfl $$ Hdur Hnc Hlc1 Hwst Hwap Hwvo
      with ⟨Hnc, -, HrS, %σ, %Hs, Hrecs, %Hfh, %Hσ, #Hbi, #Hσc, #Hdg⟩
    -- (R3-37) the committed log reaching the records' base: raft's durable log through its commit
    ihave #HisCl : isCluster γ.node.cl srvClusterN $$ []
    · iunfold rnEnvOk at Henv
      icases Henv with ⟨-, %Hn, -, #Hinv, -⟩
      iunfold srvRaftLogInv at Hinv; icases Hinv with ⟨-, #H, -⟩
      iunfold srvClusterOk at H; icases H with ⟨#H, -⟩
      rw [← Hn.1]; iexact H
    imod (letI := srvStor (GF := GF) γ.node;
        raftState_commitLog γ.node.cl γ.id S σ srvClusterN ⊤ CoPset.subseteq_top Hσ.1) $$ [HisCl HrS]
      with ⟨HrS, %l', #Hl', %Hl'⟩
    · iframe HisCl HrS
    imodintro
    iframe Hnc
    rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Stop")]
    wp_auto
    rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Stop")]
    wp_auto
    wp_apply HStop $$ [$Hrun] as ⟨-, Hvac⟩
    wp_apply HtkStop
    wp_apply HTrStop $$ [$HST]
    ihave #HClose := walClose_spec stm γ.wal.h γ.ss si Hsieq σ γ.id cid Hs true $$ Hsti
    subst Hsieq
    wp_apply HClose $$ [$Hwo $Hrecs $Hmeta $Hpurge] as %cerr ⟨%hcerr, Hfiles⟩
    · ipureintro; have := Hσ.1.2.2.2.2.2.1; refine ⟨Hfh.1, Hfh.2.1, ?_⟩; omega
    subst hcerr
    (try wp_auto)
    -- (R2b-3b) the stop's escrow, with the image: the id vacant, the durable state, the files
    imod inv_alloc rnStopN ⊤ iprop(rnStopImage false γ ∨ token γ.sc)
      $$ [Hvac HrS Hfiles Hprod] with #Hesc
    · inext
      ileft
      iunfold rnStopImage
      iframe Hvac
      simp only [cond_false]
      iexists S, σ, sent, L
      iframe HrS Hprod Hidx Hσc
      isplitl [Hfiles]
      · iunfold rnWalClosedW; iexists cid, Hs; iframe Hfiles Hdg; ipureintro; exact Hfh.2.2
      obtain ⟨Hh, Hc, Hhs, Hag⟩ := Hσ
      isplitr
      · ipureintro
        simp only [srvLE_length] at Hc
        refine ⟨Hh, ?_, ?_⟩
        · simpa [List.length_append] using Hc
        · -- (S1) `σ.commit` is the view's hard state's (`rnDur_take`'s `σ.hs = v.hs`)
          unfold StorContents.commit; rw [Hhs]; exact Ha0
      isplitr
      · iapply walBaseIn_mono _ σ _ _ (by simp [srvLE_length, List.length_append]) $$ Hbi
      -- (S1; R3-37: raft's durable log through its commit, `raftState_commitLog`, in place of the
      -- handed log, which a revived dangling snapshot record's base can be above)
      iexists l'
      iframe Hl'
      ipureintro; exact Hl'
    wp_apply wp_broadcast_chan_close dnc γ.done (rnDoneEsc false γ)
      $$ [$Hbc]
    · imodintro; iunfold rnDoneEsc; iexact Hesc
    iintro -
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
