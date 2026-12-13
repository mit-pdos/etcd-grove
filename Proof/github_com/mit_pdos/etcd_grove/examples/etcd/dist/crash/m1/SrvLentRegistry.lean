/- I-L. Which registry entries can still supply a batch lock to a retired save? -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentGeneration
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveAuL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. A retired save with a batch mirror belongs to the nonboot
suffix. A boot swap deposited the other half in deadInv, so using
that record with the lock would give three halves of the same mirror. -/
theorem writer_retired_suffix (γ : ApplyNames) (π : ApplyPhys) (l : List ApplyPhys)
    (nd : Nat) (k x : w64) :
    applyRetired γ ∗ ghostVar γ.ph.mt (1 : Qp).half x ∗
      monoListAuthOwn γ.reg 1 (l ++ [π]) ∗ retiredInv l k ∗ deadInv (l.take nd) ⊢
      ⌜γ.ph ∈ l.drop nd⌝ ∗ ghostVar γ.ph.mt (1 : Qp).half x ∗
        monoListAuthOwn γ.reg 1 (l ++ [π]) ∗ retiredInv l k ∗ deadInv (l.take nd) := by
  iintro ⟨#Hr, Hml, Ha, Hret, Hdead⟩
  iunfold applyRetired at Hr
  icases Hr with ⟨%L, %p, #Hlb, %hm⟩
  icases reg_lb γ.reg (l ++ [π]) (L ++ [p]) $$ [$Ha $Hlb] with ⟨%hp, Ha, -⟩
  have hmem : γ.ph ∈ l := by
    obtain ⟨t, ht⟩ := hp
    have eq := congrArg List.dropLast ht
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil π [])] at eq
    simp only [List.dropLast_singleton, List.append_nil] at eq
    rw [← eq, List.append_assoc, List.dropLast_append_of_ne_nil (by simp)]
    exact List.mem_append_left _ hm.1
  by_cases hd : γ.ph ∈ l.take nd
  · iunfold retiredInv at Hret
    icases (BigSepL.bigSepL_mem_acc hmem) $$ Hret with ⟨⟨%mr, Hmr, -⟩, -⟩
    iunfold deadInv at Hdead
    icases (BigSepL.bigSepL_mem_acc hd) $$ Hdead with ⟨⟨%v, Hv⟩, -⟩
    iexfalso
    iapply ghostVar_three_halves γ.ph.mt x mr v $$ [$Hml $Hmr $Hv]
  iframe Hml Ha Hret Hdead
  ipureintro
  have h : γ.ph ∈ l.take nd ++ l.drop nd := by rw [List.take_append_drop]; exact hmem
  exact (List.mem_append.mp h).resolve_left hd

/-- I-L. During boot the real hook's retired alternative is impossible
for a caller holding the batch lock. The proof opens the apply invariant
once and returns the boot token and the entire original lock. -/
theorem writer_boot_hook (γ : ApplyNames) (Rw : TRow GF) (Lk : TLink GF)
    (TM : MetaCI → IProp GF) (H : IProp GF) (F : CoPset) (hF : ↑applyN ⊆ F) :
    ⊢ inv applyN (consInv γ Rw Lk) -∗ bootTok γ -∗ batchLockInv γ TM -∗
      (H ∨ applyRetired γ) ={F}=∗ bootTok γ ∗ batchLockInv γ TM ∗ H := by
  iintro #Hinv Hbt Hb (H | #Hr)
  · imodintro; iframe Hbt Hb H
  iunfold batchLockInv at Hb
  icases Hb with ⟨%mm, Hml, -⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, -, -, Hrest, -⟩
  iunfold consRest at Hrest
  icases Hrest with ⟨Ha, Hret, -, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨-, %nd, -, -, Hdead, Hflag⟩
  icases writer_retired_suffix γ π l nd (ciEff (γ.withPh π) s.k) mm.1
    $$ [$Hr $Hml $Ha $Hret $Hdead] with ⟨%hmem, -⟩
  icases Hflag with (⟨-, %he⟩ | #Hend)
  · exfalso; simp [he] at hmem
  · iexfalso; iapply bootTok_ended_false γ $$ [$Hbt $Hend]

/-- I-L. Resolve the opener's actual disjunction for a boot-owned commit
at the database and commit mask. A background timer cannot assume bootTok. -/
theorem writer_boot_save (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : BParams) (γB : BNames) (path : GoString) (hns : γB.db.ns = dbNs path) (Lk : TLink GF)
    (W : IProp GF) (TM : MetaCI → IProp GF) (S : Data) (X : VData) :
    let γ := γA.withPh (futPhys π0 γB)
    let O := obsInX γB P W (batchLockInv γ TM) S X
    let H := srvHk (GF := GF) γr k0 (uint.nat π0.m0.1) P S;
    ⊢ inv applyN (consInv γ TRow.triv Lk) -∗ bootTok γA -∗ O -∗ □ (H ∨ applyRetired γ)
      ={(⊤ ∖ ↑γB.db.ns) ∖ ↑cmtN}=∗ bootTok γA ∗ O ∗ H := by
  intro γ O H
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hc : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hc p ⟨h, e⟩⟩
  have ht : bootTok (GF := GF) γA = bootTok γ := rfl
  rw [ht]
  iintro #Hi Hbt Ho #Hh
  unfold O
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  imod writer_boot_hook γ TRow.triv Lk TM H _ hF $$ Hi Hbt Hb Hh with ⟨Hbt, Hb, HH⟩
  imodintro
  iframe Hbt HH
  iunfold obsInX
  iframe Hw Hb Hrest

end Perennial.EtcdGrove.etcd_dist.Skel
