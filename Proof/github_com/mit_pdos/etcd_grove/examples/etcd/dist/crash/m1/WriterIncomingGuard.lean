/- I-L. Identification of a registered snapshot generation while its
batch lock is held. The original pending guard suffices even though its
current-name branch records only the mirror name. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A retired writer cannot hold the unopened flag. In the selected
case its registry half and the lock half would exhaust the mirror,
leaving no share for the current writer, even while frozen. -/
theorem incomingGuard_notRetired (γ : ApplyNames) (Rw : TRow GF) (Lk : TLink GF)
    (TM : MetaCI → IProp GF) (q : Qp) :
    consInv γ Rw Lk ∗ applyRegd γ ∗ pendingGuard γ γ.ph q ∗ batchLockInv γ TM ∗
      applyRetired γ ⊢ False := by
  iintro ⟨Hi, -, HG, Hb, #Hr⟩
  iunfold batchLockInv at Hb
  icases Hb with ⟨%mm, Hml, -⟩
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hcur, Hi, Hrest, -⟩
  iunfold consRest at Hrest
  icases Hrest with ⟨Ha, Hret, -, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨-, %nd, -, -, Hdead, -⟩
  icases writer_retired_suffix γ π l nd (ciEff (γ.withPh π) s.k) mm.1
    $$ [$Hr $Hml $Ha $Hret $Hdead] with ⟨%hmem, Hml, -, Hret, -⟩
  have hm : γ.ph ∈ l := List.mem_of_mem_drop hmem
  iunfold retiredInv at Hret
  icases (BigSepL.bigSepL_mem_acc hm) $$ Hret with ⟨⟨%mr, Hmr, -, #Hdone, -⟩, -⟩
  iunfold pendingGuard at HG
  icases HG with (Hw | ⟨%πs, %hmt, Hcu⟩)
  · icases dghostVar_agree γ.ph.wr false _ true _ $$ Hw Hdone with %he
    exact absurd he (by decide)
  icombine Hcu Hcur gives %Heq
  obtain ⟨-, hs⟩ := Heq
  subst π
  icombine Hml Hmr gives %he
  obtain ⟨-, rfl⟩ := he
  ihave Hfull := (ghostVar_split_half γ.ph.mt 1 _).2 $$ [Hml Hmr]
  · iframe
  ihave Hsame : ghostVar πs.mt 1 mm.1 $$ [Hfull]
  · rw [hmt]; iexact Hfull
  icases Hi with (Ha | Hf)
  · iunfold consInvAt at Ha
    icases Ha with ⟨-, -, Hm, -⟩
    icombine Hsame Hm gives %hv
    exfalso; exact Qp_one_add_not_le _ hv.1
  iunfold consFrozen at Hf
  icases Hf with ⟨-, -, -, Hm, -⟩
  icombine Hsame Hm gives %hv
  exfalso; exact Qp_one_add_not_le _ hv.1

/-- The registration obtained by the paid hook names an entry of the
registry. It must be the current one. Expose the link at exactly those
physical names and preserve the resources needed to return the lock. -/
theorem incomingGuard_open (γ : ApplyNames) (Rw : TRow GF) (Lk : TLink GF)
    (TM : MetaCI → IProp GF) (q : Qp) :
    consInv γ Rw Lk ∗ applyRegd γ ∗ pendingGuard γ γ.ph q ∗ batchLockInv γ TM ⊢
      pendingGuard γ γ.ph q ∗ batchLockInv γ TM ∗ ∃ (s : ApplyState) (mi : w64) (w : Bool),
        (consInvAt γ s mi w ∨ consFrozen γ s mi w) ∗ consLk γ Lk s ∗
        ((consInvAt γ s mi w ∨ consFrozen γ s mi w) ∗ consLk γ Lk s -∗ consInv γ Rw Lk) := by
  iintro ⟨Hi, #Hreg, HG, Hb⟩
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hcur, Hi, Hr, #Hir, HL⟩
  by_cases hπ : π = γ.ph
  · subst π
    icases consParts_ph γ l s mi w $$ [$Hi $Hr] with ⟨Hi, Hr⟩
    iframe HG Hb
    iexists s, mi, w
    iframe Hi HL
    iintro ⟨Hi, HL⟩
    icases consParts_ph' γ l s mi w $$ [$Hi $Hr] with ⟨Hi, Hr⟩
    iunfold consInv
    iexists γ.ph, l, s, mi, w
    iframe Hcur Hi Hr Hir HL
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  ihave #Hidx' := Hreg
  iunfold applyRegd at Hidx'
  icases Hidx' with ⟨%i, #Hidx⟩
  icases reg_lookup γ.reg (l ++ [π]) i γ.ph $$ [$Ha $Hidx] with ⟨%hli, Ha, -⟩
  have hm : γ.ph ∈ l ++ [π] := List.mem_of_getElem? hli
  rw [List.mem_append, List.mem_singleton] at hm
  icases (persistent_entails_right (monoListLbOwn_get (GF := GF) γ.reg 1 (l ++ [π])))
    $$ Ha with ⟨#Hlb, Ha⟩
  iexfalso
  iapply incomingGuard_notRetired γ Rw Lk TM q $$ [Hcur Hi Ha Hret Hfut Hbr HL HG Hb]
  iframe Hreg HG Hb
  isplitl
  · iunfold consInv
    iexists π, l, s, mi, w
    iframe Hcur Hi Hir HL
    iunfold consRest
    iframe Ha Hret Hfut Hbr
  iunfold applyRetired
  iexists l, π
  iframe Hlb
  ipureintro; exact ⟨hm.resolve_right (Ne.symm hπ), hπ⟩

end Perennial.EtcdGrove.etcd_dist.Skel
