/- Lean-first. I-W, I-R. Generalization of the isolated restart allocation
in InvWalCrashSteps to a caller-owned bound at an arbitrary mask. -/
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

/-- I-W, I-R. A restart reuses the store's commit authority. The full
synchronized history reads σ, so any inherited bound at most σ.commit is
valid at the allocation's mark. The returned name preserves earlier bounds. -/
theorem rnRestartAllocK_seed :
  ∀ (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF) (σ : StorContents)
    (S : RaftState) (l₀ : List LogEntry) (γs γw : GName) (md : Robust.WalMeta) (bc : IProp GF) (k : Nat) (γb : GName)
    (b : Nat) (E : CoPset),
    ViewOkB ⟨S, σ.hs, none, l₀⟩ σ → b ≤ σ.commit →
    ⊢ monoNatAuthOwn γb 1 b -∗ rnRestartWal γn.cl (γn.snapLoc id) h γs (walAbsPartK γw md) sd σ k -∗
      walHistAccK h γs (walAbsPartK γw md) γn.cl sd k -∗ □ bc -∗
      walSnapCert γn.cl σ -∗ walSnapDur sd σ -∗ isCommittedLogLb γn.cl l₀ -∗
      raftState γn.cl id S ={E}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h ∧ νk.γs = γs ∧ νk.ab = walAbsPartK γw md ∧
          νk.bc = bc ∧ νk.rk = k ∧ νk.γc = γb⌝ ∗ rnDurInvK γn id νk h ∗
        rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν l₀ ∗ walHandedK νk γw md ∗ token νk.tk := by
  intro γn id x sd h σ S l₀ γh γw md bc k γb b E hv hb
  iintro Hb Hw #Hacc #Hbc0 #Hc #Hd #Hl HrS
  iunfold rnRestartWal at Hw
  icases Hw with ⟨%Hs, %c, Hsh, Hab, #Hsy, %Hp, #Hdg, #Hrc⟩
  obtain ⟨hidx, hrd0, hcl, hcm, hnd, hsp⟩ := Hp
  -- (R3-38, item 3 closed) no dangling live snapshot record: the restart's drop record dropped them
  -- (`walNoDangling_restartHist`, in the handover)
  have hrd : HistReads σ Hs := histReads_of_noDangling hrd0 hcl hnd
  have hok : HistOkK ((⟨S, σ.hs, none, l₀⟩ : WalView), none) Hs Hs.length :=
    histOk_restart hrd0 hcl hidx hcm hv.1.1 hsp
  ihave #Hhc := walHistCertsK_alloc γn.cl (γn.snapLoc id) sd Hs σ hrd $$ [Hc Hd Hdg]
  · iframe Hc Hd Hdg
  let v : WalView := ⟨S, σ.hs, none, l₀⟩
  imod (ghostVar_alloc (GF := GF) ((((v, none) : WalViewK), false) : WalViewK × Bool)) with ⟨%γv, Hvw⟩
  imod (mono_list_own_alloc (GF := GF) v.l) with ⟨%γc, Hca, #Hcl⟩
  imod (token_alloc (GF := GF)) with ⟨%γo, Ho⟩
  imod (token_alloc (GF := GF)) with ⟨%γs, Hs'⟩
  imod (token_alloc (GF := GF)) with ⟨%γa, Ha⟩
  imod (token_alloc (GF := GF)) with ⟨%γk, Hk⟩
  imod (dghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  -- the WAL slot, handed at `(γw, md)`
  imod (dghostVar_alloc (GF := GF) (some (γw, md) : Option (GName × Robust.WalMeta))) with ⟨%γu, Hu⟩
  imod (dghostVar_persist γu 1 _) $$ Hu with #Hu
  icases (ghostVar_split_half γv 1 ((((v, none) : WalViewK), false) : WalViewK × Bool)).1 $$ Hvw with ⟨Hv1, Hv2⟩
  let νk : WalNamesK GF := ⟨⟨h, γv, γc, γo, γs, γa⟩, γk, x, γt, sd, γu, γb, γh, walAbsPartK γw md, bc, k⟩
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hg, %hc⟩
  imod (inv_alloc rnDurKN E iprop(rnDurBodyK γn id νk h ∨
      (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))
    $$ [Hv1 Hca Ht Hsh HrS Hg Hb] with #Hinv
  · inext
    ileft
    iunfold rnDurBodyK
    iexists (v, none), σ, Hs, Hs.length, false
    have hr : recsOf v σ = σ := rfl
    rw [hr]
    iframe Hv1 Hca Ht Hsh Hc Hsy Hhc Hrc
    isplitr
    · ipureintro; exact fun h => by cases h
    isplitr
    · iunfold rnLogLbsK; iframe Hl
    isplitr
    · iapply rnBaseRowK_none (γn.snapLoc id) v σ hv.2 rfl
    isplitr
    · ipureintro; exact ⟨hv.1, fun _ _ _ hp => by simp at hp, hok, histReadsK_of_none rfl hrd⟩
    isplitl [HrS]
    · ileft
      simp only [durOf]
      isplitl [HrS]
      · iexact HrS
      · iunfold rnPendK; itrivial
    isplitr
    · iunfold walBcK; iright; iexact Hbc0
    · isplitl [Hg]
      · iunfold walSlotK; iright; iright; iexists γw, md
        iunfold walHandedK; iframe Hu
        isplitr
        · ipureintro; rfl
        iexists c
        iframe Hg
        ipureintro; rw [List.take_length]; exact hc
      · iunfold walCommitK
        iexists b
        iframe Hb
        ipureintro
        exact Or.inr ⟨σ, by rw [List.take_length]; exact hrd0, hb⟩
  imodintro
  iexists νk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iunfold rnDurInvK
  iframe Hinv Hs' Ha Hacc
  isplitr
  · ipureintro; rfl
  isplitl [Hv2 Ho]
  · iunfold rnWalViewKF; iframe Hv2 Ho
  isplitr
  · iunfold walCommitLb; iexact Hcl
  isplitr
  · iunfold walHandedK; iexact Hu
  iexact Hk

#print axioms rnRestartAllocK_seed

end defs
end EtcdGrove
end Perennial
