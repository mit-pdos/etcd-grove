/- Lean-first (no Rocq counterpart).

**I-L finding 3, option A: a commit that reads the apply protocol's link at its commit point** (lead 1's finding 3;
lead 3, 2026-12-12; moved out of `CommitSaveL.lean` by lead 11, step 5b, so that the consistent index's hook
(`CindexBackend.lean`) runs it without importing I-L's server definitions). `commit_save_auL` is `commit_save_auR`
(`InvApply.lean`) with one more argument: a resource `X` lent to the commit and a wand from it to the link's wand at
the state the commit persists (`commitLkW`: nothing in flight, `commitOk s m`), applied before the invariant closes in
the current and frozen cases, whose result `R m` the continuation gets; in the retired case (an old backend's
`Close`, or its detached timer) `X` comes back, with the persistent fact that the backend is retired
(`applyRetired`). Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {Rw : TRow GF}

/-- (I-L, step 5b) **The backend `γ.ph` is retired**: the registry has a later backend than it (persistent; what
`consInv`'s retired case knows). A retired backend's commit (its `Close`, a detached timer) stores the current
consistent index while its rest view is the old one. -/
def applyRetired (γ : ApplyNames) : IProp GF :=
  iprop(∃ (l : List ApplyPhys) (π : ApplyPhys), monoListLbOwn γ.reg (l ++ [π]) ∗ ⌜γ.ph ∈ l ∧ π ≠ γ.ph⌝)

instance applyRetired_persistent (γ : ApplyNames) : Persistent (applyRetired (GF := GF) γ) := by
  unfold applyRetired monoListLbOwn; infer_instance

/-- (I-L) **What a commit gives the apply protocol's link at its commit point** (one-shot): at the state `s` the
commit persists (nothing in flight, `commitOk s m` of the stored index `m`, which is not below the backend's opened
one), the link is kept and `R m` is produced. -/
def commitLkW (γ : ApplyNames) (Lk : TLink GF) (R : w64 → IProp GF) : IProp GF :=
  iprop(∀ (s : ApplyState) (m : w64), ⌜s.pending = false⌝ -∗ ⌜commitOk s m⌝ -∗
    ⌜uint.Z γ.ph.m0.1 ≤ uint.Z m⌝ -∗ consLk γ Lk s ==∗
    consLk γ Lk s ∗ R m)

/-- The link's wand at a weaker result. -/
theorem commitLkW_wand (γ : ApplyNames) (Lk : TLink GF) (R R' : w64 → IProp GF) :
    commitLkW γ Lk R ⊢ (□ ∀ m, R m -∗ R' m) -∗ commitLkW γ Lk R' := by
  iintro HW #Hm
  iunfold commitLkW at HW
  iunfold commitLkW
  iintro %s %m %h1 %h2 %h3 HL
  imod HW $$ %s %m %h1 %h2 %h3 HL with ⟨HL, HR⟩
  imodintro
  iframe HL
  iapply Hm $$ HR

/-- (I-L, step 5b) **The lock's resource certifies a commit** (persistent): given the batch lock's view-indexed
resource `Pr v` (lent to the hook, `backend.hooksSpec`), the link's wand at the commit point (`commitLkW`), which
gives `Pr v` back with the certificate `□ Hc v m` of the view `v` stored at `m`. The server's is `il_commitW`'s, at
`srvPr` and `ilCert`; the trivial one (`lkCertW_true`) at `True`. -/
def lkCertW (γ : ApplyNames) (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (Hc : GMap GoString backend.BktData → w64 → IProp GF) : IProp GF :=
  iprop(□ ∀ v, Pr v -∗ commitLkW γ Lk (fun m => iprop(Pr v ∗ □ Hc v m)))

instance lkCertW_persistent (γ : ApplyNames) (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (Hc : GMap GoString backend.BktData → w64 → IProp GF) : Persistent (lkCertW γ Lk Pr Hc) := by
  unfold lkCertW; infer_instance

/-- The trivial certificate. -/
theorem lkCertW_true (γ : ApplyNames) (Lk : TLink GF) :
    ⊢ lkCertW (GF := GF) γ Lk (fun _ => iprop(True)) (fun _ _ => iprop(True)) := by
  iunfold lkCertW
  iintro !> %v -
  iunfold commitLkW
  iintro %s %m %_ %_ %_ HL
  imodintro
  iframe HL
  isplitr
  · itrivial
  imodintro; itrivial

/-- **`commit_save_auR` reading the link before the invariant closes** (I-L finding 3, option A; see the module
docstring). -/
theorem commit_save_auL (γ : ApplyNames) (mm : MetaCI) (Ψ : w64 → IProp GF) (Lk : TLink GF)
    (R : w64 → IProp GF) (X : IProp GF) :
    inv applyN (consInv γ Rw Lk) ⊢ ghostVar γ.mt (1 : Qp).half mm.1 -∗ token γ.pend -∗ applyRegd γ -∗
      X -∗ (X -∗ commitLkW γ Lk R) -∗
      (∀ (k : w64) (s : ApplyState),
        ⌜k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k⌝ -∗
        ⌜commitOk s (if k = W64 0 then mm.1 else k)⌝ -∗
        ghostVar γ.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗ token γ.pend -∗
        (□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) -∗
        (⌜k = W64 0⌝ ∨ wrDone γ) -∗
        (R (if k = W64 0 then mm.1 else k) ∨ X ∗ applyRetired γ) -∗ Ψ k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  iintro #Hinv Hml Htok #Hreg HX HW HΨ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  by_cases hπ : π = γ.ph
  rotate_left
  · -- retired (S7f): the mirror's other half is the registry's entry of `γ.ph`
    iunfold consRest at Hr
    icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
    iunfold applyRegd at Hreg
    icases Hreg with ⟨%i, #Hidx⟩
    icases reg_lookup γ.reg (l ++ [π]) i γ.ph $$ [$Ha $Hidx] with ⟨%Hli, Ha, -⟩
    icases (persistent_entails_right (monoListLbOwn_get (GF := GF) γ.reg 1 (l ++ [π]))) $$ Ha with ⟨#Hlb, Ha⟩
    have hmem : γ.ph ∈ l := by
      have h1 := List.mem_of_getElem? Hli
      rw [List.mem_append, List.mem_singleton] at h1
      exact h1.resolve_right (fun h => hπ h.symm)
    iunfold retiredInv at Hret
    icases (BigSepL.bigSepL_mem_acc hmem) $$ Hret with ⟨⟨%mr, Hmr, %Hmr2, #Hwd, Hhkr⟩, Hret⟩
    obtain ⟨Hmr, Hm0r⟩ := Hmr2
    icombine Hml Hmr gives %Heq
    obtain ⟨_, hmr⟩ := Heq
    subst hmr
    icases consCore_ci (γ.withPh π) s mi w $$ Hi with ⟨Hk, Hi⟩
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists s.k
    iframe Hk
    iintro Hk
    imod Hmask with -
    imod ghostVar_update_halves (if s.k = W64 0 then mm.1 else s.k) $$ Hml Hmr with ⟨Hml, Hmr⟩
    ihave Hi := Hi $$ Hk
    have hbound : uint.Z (if s.k = W64 0 then mm.1 else s.k) ≤
        uint.Z (ciEff (γ.withPh π) s.k) := by
      by_cases hk : s.k = W64 0
      · rw [if_pos hk]; exact Hmr
      · rw [if_neg hk]; unfold ciEff; rw [if_neg hk]; exact Int.le_refl _
    imod Hclose $$ [HL Hci Hi Ha Hret Hmr Hfut Hbr Hhkr] with -
    · inext
      iunfold consInv
      iexists π, l, s, mi, w
      iframe Hci Hi Hir HL
      iunfold consRest
      iframe Ha Hfut Hbr
      iunfold retiredInv
      iapply Hret
      iexists (if s.k = W64 0 then mm.1 else s.k)
      iframe Hmr Hwd Hhkr
      ipureintro
      refine ⟨hbound, ?_⟩
      by_cases hk : s.k = W64 0
      · rw [if_pos hk]; exact Hm0r
      · rw [if_neg hk]; unfold ciEff at Hmr; rw [if_neg hk] at Hmr; omega
    imodintro
    have hmono : s.k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z s.k := fun hk => by
      unfold ciEff at Hmr; rw [if_neg hk] at Hmr; exact Hmr
    have hsave : commitOk ⟨W64 0, (if s.k = W64 0 then mm.1 else s.k),
        (if s.k = W64 0 then mm.1 else s.k), false⟩ (if s.k = W64 0 then mm.1 else s.k) :=
      ⟨Int.le_refl _, Int.le_refl _⟩
    ihave #Hrow : iprop(□ Rw.IR (if s.k = W64 0 then mm.1 else s.k) (if s.k = W64 0 then mm.1 else s.k) ∨
        ⌜W64 0 = W64 0 ∧ (if s.k = W64 0 then mm.1 else s.k) = (if s.k = W64 0 then mm.1 else s.k)⌝) $$ []
    · iright; ipureintro; exact ⟨rfl, rfl⟩
    iapply HΨ $$ %s.k %_ %hmono %hsave Hml Htok Hrow [] [HX]
    · iright
      iunfold wrDone
      iexact Hwd
    iright; iframe HX
    iunfold applyRetired
    iexists l, π
    iframe Hlb
    ipureintro; exact ⟨hmem, fun h => hπ h⟩
  subst hπ
  icases consParts_ph γ l s mi w $$ [$Hi $Hr] with ⟨Hi, Hr⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · -- frozen (the stored-index window): `ci` is the stored index, which the commit stores again
    iunfold consFrozen at Hfz
    icases Hfz with ⟨Hk, Hs, Hsq, Hm, Hw, %Hf, Hhc, %Hwm⟩
    obtain ⟨hmi, hw1, hw2, hps, Hok⟩ := Hf
    icombine Hml Hm gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    ihave Hwd : (⌜s.k = W64 0⌝ ∨ wrDone γ) ∗ wrOwn γ w $$ [Hw]
    · cases w
      · iframe Hw; ileft; ipureintro; exact hw2 rfl
      · rw [wrOwn_true]
        icases Hw with #Hw
        iframe Hw
    icases Hwd with ⟨#Hwd, Hw⟩
    have hif : (if s.k = W64 0 then mm.1 else s.k) = ciEff γ s.k := by
      by_cases hk : s.k = W64 0
      · rw [if_pos hk, hmm, hmi]
      · rw [if_neg hk]; unfold ciEff; rw [if_neg hk]
    have hsave : commitOk s (if s.k = W64 0 then mm.1 else s.k) := by
      rw [hif]; exact Hok
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists s.k
    iframe Hk
    iintro Hk
    imod Hmask with -
    ihave HW := HW $$ HX
    iunfold commitLkW at HW
    have hge : uint.Z γ.ph.m0.1 ≤ uint.Z (if s.k = W64 0 then mm.1 else s.k) := by
      rw [hif, ← hmi]; exact hw1
    imod HW $$ %s %(if s.k = W64 0 then mm.1 else s.k) %hps %hsave %hge HL with ⟨HL, HR⟩
    imod Hclose $$ [HL Hci Hr Hk Hs Hsq Hm Hw Hhc] with -
    · inext
      iapply consInv_close (Lk := Lk) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
      iunfold curOwn
      iframe Hci Hr Hir HL
      iright
      iunfold consFrozen
      iframe Hk Hm Hw Hhc
      isplitl [Hs]
      · iexact Hs
      isplitl [Hsq]
      · iexact Hsq
      ipureintro
      exact ⟨⟨hmi, hw1, hw2, hps, Hok⟩, Hwm⟩
    imodintro
    have hmono : s.k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z s.k := fun hk => by
      rw [hmm, hmi]; unfold ciEff; rw [if_neg hk]; exact Int.le_refl _
    ihave Hml : ghostVar γ.mt (1 : Qp).half (if s.k = W64 0 then mm.1 else s.k) $$ [Hml]
    · rw [hif, ← hmi, ← hmm]
      iexact Hml
    ihave #Hrow : iprop(□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) $$ []
    · ileft; iexact Hir
    iapply HΨ $$ %s.k %s %hmono %hsave Hml Htok Hrow [] [HR]
    · iexact Hwd
    ileft; iexact HR
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  icombine Hml Hm gives %Heq
  obtain ⟨_, hmi⟩ := Heq
  subst hmi
  -- the commit holds `pend`, so no entry's writes are in flight
  iunfold flightInv at Hrel
  cases hps : s.pending
  case true =>
    icases Hrel with ⟨Htok', -⟩
    iexfalso
    iapply token_exclusive $$ Htok Htok'
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves (if s.k = W64 0 then mm.1 else s.k) $$ Hml Hm with ⟨Hml, Hm⟩
  imod wrOwn_or γ w (decide (s.k ≠ W64 0)) $$ Hw with ⟨Hw, #Hwd⟩
  have hsave : commitOk s (if s.k = W64 0 then mm.1 else s.k) := by
    unfold commitOk
    unfold stOk ciEff at Hok
    by_cases hk : s.k = W64 0
    · have := Hk0 hk; simp only [hk, ↓reduceIte] at Hok ⊢; rw [this]; exact Hok
    · simp only [hk, ↓reduceIte] at Hok ⊢; exact Hok
  have hge : uint.Z γ.ph.m0.1 ≤ uint.Z (if s.k = W64 0 then mm.1 else s.k) := by
    by_cases hk : s.k = W64 0
    · rw [ite_eq_left hk]; exact Hw0
    · rw [ite_eq_right (fun h => absurd h hk)]; have := Hmk hk; have h0 : uint.Z γ.ph.m0.1 ≤ uint.Z mm.1 := Hw0
      omega
  ihave HW := HW $$ HX
  iunfold commitLkW at HW
  imod HW $$ %s %(if s.k = W64 0 then mm.1 else s.k) %hps %hsave %hge HL with ⟨HL, HR⟩
  -- (D67 step 2) the protocol's half's fact follows the mirror up; a written index is not 0
  have hle' : uint.Z mm.1 ≤ uint.Z (if s.k = W64 0 then mm.1 else s.k) := by
    by_cases hk : s.k = W64 0
    · rw [if_pos hk]; exact Int.le_refl _
    · rw [if_neg hk]; exact Hmk hk
  ihave Hhc := hkcP_mono γ.ph _ _ hle' $$ Hhc
  have hwm' : (w || decide (s.k ≠ W64 0)) = true → (if s.k = W64 0 then mm.1 else s.k) ≠ W64 0 := by
    intro hw
    by_cases hk : s.k = W64 0
    · rw [if_pos hk]
      have hw1 : w = true := by simpa [hk] using hw
      exact Hwm hw1
    · rw [if_neg hk]; exact hk
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt Hhc] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s (if s.k = W64 0 then mm.1 else s.k) (w || decide (s.k ≠ W64 0))
      (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iunfold curOwn
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hfzt Hhc
    iframe
    iunfold flightInv
    rw [hps]
    ipureintro
    refine ⟨fun hk => ?_, fun hk => ?_, ?_, Hok, hwm'⟩
    · rw [ite_eq_right (fun h => absurd h hk)]; exact Int.le_refl _
    · rw [ite_eq_left hk]; exact Hk0 hk
    · by_cases hk : s.k = W64 0
      · rw [ite_eq_left hk]; exact Hw0
      · rw [ite_eq_right (fun h => absurd h hk)]; have := Hmk hk; omega
  imodintro
  ihave #Hrow : iprop(□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) $$ []
  · ileft; iexact Hir
  iapply HΨ $$ %s.k %s %Hmk %hsave Hml Htok Hrow [] [HR]
  · icases Hwd with (%hd | #Hd)
    · ileft; ipureintro; simpa using hd
    · iright; iexact Hd
  ileft; iexact HR


end defs

end EtcdGrove
end Perennial
