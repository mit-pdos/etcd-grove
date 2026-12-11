/- Lean-first (no Rocq counterpart).

# The WAL row's lend at the row (hNS H7, steps 5-12; 2026-12-09)

The row-level pieces of the slot lemmas that lend the WAL row once while the slot's `e` is false and cancel it at
`Create`'s end or at an error return (`notes/n3/h7-composition-plan.md` §2.2, "one lend"). Each takes the row
`walNoSaveR h false e γw` (the slot lemmas open the slot and find `blank = false`) and code's half of the row's
state ghost `γw`:
* `walNoSaveR_lend`: the row's own arm at code's `(i, o)` to the lent arm (`walRow_lend`);
* `walNoSaveR_unlend`: the lent arm back to the own arm at the lend's state, with code's halves of the token and of
  the lend's state ghost `γs` and code's copy of the lend's invariant (`walLent_cancel2`);
* `walNoSaveR_createEnd`: at `Create`'s end, the lent arm cancelled, the WAL's fresh disk out for the update, and
  the row at `walNoSaveF1` of the opened WAL `h'` once the update gives its history.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalRowLend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section lendR
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7) **Lending the row** at code's state `(i, o)`: the row's own arm (code's half of `γw` agrees) to the lent
arm; code gets `γw`'s half at the lend, half of the token, a copy of the invariant and half of `γs` at `(i, o)`. -/
theorem walNoSaveR_lend (h : WalH GF) (e : Bool) (γw : GName) (i : Nat) (o : Option WalDur) (E : CoPset) :
    walNoSaveR h false e γw ⊢ ghostVar γw (1 : Qp).half (WalRowSt.own i o) ={E}=∗
      walNoSaveR h false e γw ∗ ∃ γl γs, ghostVar γw (1 : Qp).half (WalRowSt.lent γl) ∗
        dghostVar γl (DFrac.own (1 : Qp).half) () ∗ inv walLentN (walLentI h γl γs) ∗
        ghostVar γs (1 : Qp).half (i, o) := by
  unfold walNoSaveR
  simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  iintro ⟨#Hdd, #Hpo, (⟨%i', %o', Hf, Hw⟩ | ⟨-, %γl, %γs, -, Hw⟩)⟩ Hc
  · icases ghostVar_agree (GF := GF) γw _ _ _ _ $$ Hw Hc with %Heq
    cases Heq
    ihave Hci := walNoSaveF0I_CI h false i o $$ Hf
    imod walRow_lend h γw i o E $$ Hci Hw Hc with ⟨%γl, %γs, HF, Hw1, Hw2, Ht, #Hinv, Hs⟩
    imodintro
    iframe Hdd Hpo
    isplitl [HF Hw1]
    · iright
      isplitr
      · ipureintro; trivial
      iexists γl, γs
      iframe HF Hw1
    iexists γl, γs
    iframe Hw2 Ht Hinv Hs
  · iexfalso
    icases ghostVar_agree (GF := GF) γw _ _ _ _ $$ Hw Hc with %Heq
    cases Heq

/-- (hNS H7) **Cancelling the lend at the row** (an error return, at a slot open): code's half of `γw` at the lend
`γl`, its half of the token, its half of `γs` at `(i, o)` and its copy of the invariant; the row back at its own arm at
`(i, o)` (`walNoSaveF0I`'s third arm, `blank = false`), code's half of `γw` at `.own i o`. -/
theorem walNoSaveR_unlend (h : WalH GF) (e : Bool) (γw γl γs : GName) (i : Nat) (o : Option WalDur) (E : CoPset)
    (hE : ↑walLentN ⊆ E) :
    walNoSaveR h false e γw ⊢ ghostVar γw (1 : Qp).half (WalRowSt.lent γl) -∗
      dghostVar γl (DFrac.own (1 : Qp).half) () -∗ ghostVar γs (1 : Qp).half (i, o) -∗
      inv walLentN (walLentI h γl γs) ={E}=∗
      walNoSaveR h false e γw ∗ ghostVar γw (1 : Qp).half (WalRowSt.own i o) := by
  unfold walNoSaveR
  simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  iintro ⟨#Hdd, #Hpo, (⟨%i', %o', -, Hw⟩ | ⟨-, %γl', %γs', HF, Hw⟩)⟩ Hc Ht Hs #Hinv
  · iexfalso
    icases ghostVar_agree (GF := GF) γw _ _ _ _ $$ Hw Hc with %Heq
    cases Heq
  · icases ghostVar_agree (GF := GF) γw _ _ _ _ $$ Hw Hc with %Heq
    cases Heq
    unfold walLentF
    icases HF with ⟨Ht1, -⟩
    imod walLent_cancel2 h γl γs E hE $$ Hinv Ht1 Ht with Hc'
    ihave ⟨Hci, Hs1, -⟩ := walLentC_agree h γs i o $$ Hc' Hs
    ihave Hf := walLentCI_F0I h i o $$ Hci
    imod ghostVar_update_halves (GF := GF) (WalRowSt.own i o) γw _ _ $$ Hw Hc with ⟨Hw1, Hw2⟩
    imodintro
    iframe Hdd Hpo Hw2
    ileft
    iexists i, o
    iframe Hf Hw1

/-- (hNS H7, plan §3 item 8, the row's part) **The lend cancelled at `Create`'s end**: from the lent row (at
`e = true`, `blank = false`), code's halves (`γw` at the lend, the token, `γs` at the created WAL's `(i, some d)`)
and code's copy of the invariant, the WAL's disk at `(i, d)` for the end update, and the row at `walNoSaveF1` of the
opened WAL `h'` (same area, incarnation `i`, a server's metadata) once the update gives `walHistH h' [] true`; the
clean fact is the lend's. -/
theorem walNoSaveR_createEnd (h h' : WalH GF) (eA : h.toWalA = h'.toWalA) (γw γl γs : GName) (i : Nat) (d : WalDur)
    (hinc : h'.γ.inc = i) (hmd : ∃ id cid : w64, h'.md = walMetaEnc id cid) (E : CoPset) (hE : ↑walLentN ⊆ E) :
    walNoSaveR h false true γw ⊢ ghostVar γw (1 : Qp).half (WalRowSt.lent γl) -∗
      dghostVar γl (DFrac.own (1 : Qp).half) () -∗ ghostVar γs (1 : Qp).half (i, some d) -∗
      inv walLentN (walLentI h γl γs) ={E}=∗
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walDiskAtI (W := h.W) h.dir i d) ∗
      (walHistH h' [] true -∗ walNoSaveR h' true true γw) := by
  obtain ⟨a, inj, w, γ0, md, γh⟩ := h
  obtain ⟨a', inj', w', γ0', md', γh'⟩ := h'
  simp only at eA hinc hmd
  subst eA hinc
  unfold walNoSaveR
  simp only [Bool.and_false, Bool.false_eq_true, ite_false, Bool.and_self, ↓reduceIte]
  iintro ⟨#Hdd, #Hpo, (⟨%i', %o', -, Hw⟩ | ⟨-, %γl', %γs', HF, Hw⟩)⟩ Hc Ht Hs #Hinv
  · iexfalso
    icases ghostVar_agree (GF := GF) γw _ _ _ _ $$ Hw Hc with %Heq
    cases Heq
  · icases ghostVar_agree (GF := GF) γw _ _ _ _ $$ Hw Hc with %Heq
    cases Heq
    unfold walLentF
    icases HF with ⟨Ht1, -⟩
    imod walLent_cancel2 _ γl γs E hE $$ Hinv Ht1 Ht with Hc'
    ihave ⟨Hci, -, -⟩ := walLentC_agree _ γs _ (some d) $$ Hc' Hs
    iunfold walLentCI at Hci
    icases Hci with ⟨Hd, -, Hcl⟩
    icases Hcl with (%hn | #Hcln)
    · cases hn
    imodintro
    isplitl [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    iintro Hwh
    iframe Hdd Hpo
    iunfold walNoSaveF1
    iframe Hwh Hcln
    ipureintro
    exact ⟨rfl, hmd⟩

end lendR

end EtcdGrove
end Perennial
