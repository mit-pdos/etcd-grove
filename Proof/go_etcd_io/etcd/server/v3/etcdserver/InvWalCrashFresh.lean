/- W45 P1.c′. Allocate the fresh Raft invariant with the WAL slot already handed. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- At Create's empty history, give the store's half to the history owner and the code's
half to the handed slot. The commit authority starts at zero. The caller retains the
history and sync lower bounds needed for a crash before the first Save. -/
theorem rnFreshAllocK_holds (E : CoPset) (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF)
    (h : WalH GF) (bc : IProp GF) (γw : GName) (md : Robust.WalMeta) :
    ⊢ ▷ walHistH h [] true -∗ ▷ raftState γn.cl id RaftState.init -∗
      ghostVar γw (1 : Qp).half (Robust.WalAbs.made md [] 0) -∗
      ghostVar γw (1 : Qp).half (Robust.WalAbs.made md [] 0) ={E}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h ∧ νk.bc = bc ∧
          νk.ab = walAbsPartK γw md ∧ νk.rk = 0⌝ ∗
        rnDurInvK γn id νk h ∗ rnWalViewKF νk rnViewK0 true ∗ token νk.ν.stop ∗ token νk.ν.app ∗
        walCommitLb νk.ν [] ∗ token νk.tk ∗ walHandedK νk γw md ∗ rnCommitLb νk.γc 0 ∗
        walHistInvK h νk.γs (walAbsPartK γw md) ∗ walHistShLbK νk.γs [] ∗ walHistLb h [] ∗
        (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc 0) := by
  have hv : ViewOk walView0 walFresh :=
    ⟨walFresh_holds, rfl, Nat.le_refl _, Nat.zero_le _, fun i e _ he => by simp at he,
      fun m hm => by simp at hm⟩
  have hok : HistOkK (walView0, none) [] 0 := histOk_fresh hv.1
  iintro >Hr HrS Hg2 Hg1
  icases walHistH_lb h _ _ $$ Hr with ⟨Hr, #Hhist⟩
  icases walHistH_synced0 h _ _ $$ Hr with ⟨Hr, #Hsy⟩
  ihave #Hc := walSnapCert_fresh (GF := GF) γn.cl
  ihave #Hhc : walHistCertsK γn.cl (γn.snapLoc id) sd [] 0 $$ []
  · iapply walHistCertsK_alloc γn.cl (γn.snapLoc id) sd [] walFresh histReads_fresh
    iframe Hc
    isplitl
    · iunfold walSnapDur; ileft; ipureintro; rfl
    · iapply walDanglingValid_nil γn.cl (γn.snapLoc id)
  ihave #Hl := isCommittedLogLb_nil (GF := GF) γn.cl
  ihave #Hrc := walReadsCommitted_nil (GF := GF) γn.cl sd
  ihave #Hbc : walBcK bc [] $$ []
  · iunfold walBcK; ileft; ipureintro; rfl
  let v := walView0
  imod (ghostVar_alloc (GF := GF) ((((v, none) : WalViewK), true) : WalViewK × Bool)) with ⟨%γv, Hvw⟩
  imod (mono_list_own_alloc (GF := GF) v.l) with ⟨%γc, Hca, #Hcl⟩
  imod (token_alloc (GF := GF)) with ⟨%γo, Ho⟩
  imod (token_alloc (GF := GF)) with ⟨%γs, Hs'⟩
  imod (token_alloc (GF := GF)) with ⟨%γa, Ha⟩
  imod (token_alloc (GF := GF)) with ⟨%γk, Hk⟩
  imod (dghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  -- the WAL slot, handed at `(γw, md)`
  imod (dghostVar_alloc (GF := GF) (some (γw, md) : Option (GName × Robust.WalMeta))) with ⟨%γu, Hu⟩
  imod (dghostVar_persist γu 1 _) $$ Hu with #Hu
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γb, Hb, #Hblb⟩
  imod (mono_list_own_alloc (GF := GF) ([] : WalHist)) with ⟨%γh, Hsh, #Hshlb⟩
  ihave Hsh : walHistShK γh 1 [] $$ [Hsh]
  · iunfold walHistShK; iexact Hsh
  icases (walHistShK_split_half (GF := GF) γh []).1 $$ Hsh with ⟨Hsh1, Hsh2⟩
  imod (walHistInvK_alloc E h γh (walAbsPartK γw md) [] 0) $$ Hr Hsh2 [Hg2] with #Hown
  · iunfold walAbsPartK; isplitl [Hg2]
    · rw [Robust.walReadsOf_nil]; iexact Hg2
    · ipureintro; exact Nat.zero_le _
  icases (ghostVar_split_half γv 1 ((((v, none) : WalViewK), true) : WalViewK × Bool)).1 $$ Hvw with ⟨Hv1, Hv2⟩
  let νk : WalNamesK GF := ⟨⟨h, γv, γc, γo, γs, γa⟩, γk, x, γt, sd, γu, γb, γh, walAbsPartK γw md, bc, 0⟩
  ihave Hca : walCmK νk (entL ((v, none) : WalViewK)) $$ [Hca]
  · rw [show entL ((v, none) : WalViewK) = v.l from rfl]; iunfold walCmK; ileft; iexact Hca
  imod (inv_alloc rnDurKN E iprop(rnDurBodyK γn id νk h ∨
      (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))
    $$ [Hv1 Hca Ht Hsh1 HrS Hg1 Hb] with #Hinv
  · inext
    ileft
    iunfold rnDurBodyK
    iexists (v, none), walFresh, ([] : WalHist), 0, true
    have hr : recsOf v walFresh = walFresh := rfl
    rw [hr]
    iframe Hv1 Hca Ht Hsh1 Hc Hsy Hhc Hrc Hbc
    isplitr
    · ipureintro; exact fun _ => ⟨rfl, rfl⟩
    isplitr
    · iunfold rnLogLbsK; iframe Hl
    isplitr
    · iapply rnBaseRowK_none (γn.snapLoc id) v walFresh (Nat.le_refl _) rfl
    isplitr
    · ipureintro; exact ⟨hv, fun _ _ _ hp => by simp at hp, hok, histReadsK_of_none rfl histReads_fresh, walBootOrAnchor_start _⟩
    isplitl [HrS]
    · ileft
      simp only [durOf]
      isplitl [HrS]
      · iexact HrS
      · iunfold rnPendK; itrivial
    · isplitl [Hg1]
      · iunfold walSlotK; iright; iright; iexists γw, md
        iunfold walHandedK; iframe Hu
        isplitr
        · ipureintro; rfl
        iexists 0
        isplitr
        · ipureintro; exact Nat.zero_le _
        rw [Robust.walReadsOf_nil]; iexact Hg1
      · iunfold walCommitK; iexists 0; iframe Hb; ipureintro; exact Or.inl rfl
  ihave #Hacc := walHistInvK_acc h γh (walAbsPartK γw md) γn.cl sd 0 (walAbPairOk_part γw md)
    (hT := fun _ _ => inferInstance) $$ Hown
  imodintro
  iexists νk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  iunfold rnDurInvK
  iframe Hinv Hs' Ha Hk Hacc
  isplitr
  · ipureintro; rfl
  isplitl [Hv2 Ho]
  · iunfold rnWalViewKF; iframe Hv2 Ho
  isplitr
  · iunfold walCommitLb; iexact Hcl
  isplitr
  · iunfold walHandedK; iexact Hu
  isplitr
  · iunfold rnCommitLb; iexact Hblb
  iframe Hown Hhist Hsy
  iunfold walHistShLbK; iexact Hshlb

end defs
end EtcdGrove
end Perennial
