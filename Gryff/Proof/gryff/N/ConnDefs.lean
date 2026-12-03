/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/N/ConnDefs.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

# Unit N1: the peer slots `ConnectToPeers` and `waitForPeerConnections` fill

`slotOwn γ k S j b`: the `j`-th elements of the generic replica's `Peers`, `PeerReaders`,
`PeerWriters`, `Alive` slices (`S`), with, once filled (`b`), the connection with peer `j`'s reader
and writer (`peerReaderB`, `peerWriterB`) and `Alive[j] = true` (unfilled: `Alive[j] = false`, N1-3). `slots γ k S P cs`: the slots
`j` with `P j`, filled as `cs` says. The dialer owns the slots below `k`, the acceptor those
above.
-/
module

public import Gryff.Proof.gryff.N.SpecsDefs
public import Gryff.Proof.gryff.N.SliceElems

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.netN

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net proto

attribute [local instance] GooseGlobalGS.gooseInvGS

section
variable [model.GrN]
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.GryffCfg]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]


/-- The four peer slices. -/
structure PeerSlices where
  pS : GoSlice
  rS : GoSlice
  wS : GoSlice
  aS : GoSlice

/-- The `j`-th elements of the four slices. -/
def cellsAt (S : PeerSlices) (j : Nat) (cv : GoInterface) (rd w : Loc) (al : Bool) : IProp GF :=
  iprop(sliceIndexRef GoInterface (j : Int) S.pS ↦ cv ∗ sliceIndexRef Loc (j : Int) S.rS ↦ rd ∗
    sliceIndexRef Loc (j : Int) S.wS ↦ w ∗ sliceIndexRef Bool (j : Int) S.aS ↦ al)

/-- Slot `j` of replica `k`, filled (`b`) with the connection with peer `j`. -/
def slotOwn (γ : GryffNames GF) (k : Fin model.nR) (S : PeerSlices) (j : Fin model.nR) (b : Bool) :
    IProp GF :=
  iprop(∃ (cv : GoInterface) (rd w : Loc) (al : Bool), cellsAt S j.val cv rd w al ∗
    if b then ⌜al = true⌝ ∗ peerReaderB γ j k rd [] ∗ peerWriterB γ k j w [] else ⌜al = false⌝)

/-- The slots `j` with `P j`, filled as `cs` says. -/
def slots (γ : GryffNames GF) (k : Fin model.nR) (S : PeerSlices) (P : Fin model.nR → Bool)
    (cs : Fin model.nR → Bool) : IProp GF :=
  iprop([∗list] j ∈ List.finRange model.nR, if P j then slotOwn γ k S j (cs j) else True)

/-- `cs` with slot `q` set to `b`. -/
def upd (cs : Fin model.nR → Bool) (q : Fin model.nR) (b : Bool) : Fin model.nR → Bool :=
  fun j => if j = q then b else cs j

theorem finRange_getElem?_val {n i : Nat} {j : Fin n} (h : (List.finRange n)[i]? = some j) :
    j.val = i := by
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [← e]; simp

/-- Element `q` of a big separating conjunction over `finRange nR` out, and back with the
predicate `Q`, equal to `P` elsewhere. -/
theorem finRange_acc (P Q : Fin model.nR → IProp GF) (q : Fin model.nR)
    (h : ∀ j, j ≠ q → P j = Q j) :
    ([∗list] j ∈ List.finRange model.nR, P j) ⊢ P q ∗ (Q q -∗ [∗list] j ∈ List.finRange model.nR, Q j) := by
  have hq : (List.finRange model.nR)[q.val]? = some q := by simp
  refine (BigSepL.bigSepL_lookup_acc_impl hq).trans (sep_mono_right ?_)
  iintro H Hq
  iapply H $$ %(fun _ (j : Fin model.nR) => Q j) [] Hq
  imodintro
  iintro %i %j %hij %hne Hj
  have hji : j.val = i := finRange_getElem?_val hij
  have hjq : j ≠ q := fun e => hne (by rw [← hji, e])
  simp only [h j hjq]
  iexact Hj

/-- Access to slot `q`. -/
theorem slots_acc (γ : GryffNames GF) (k : Fin model.nR) (S : PeerSlices) (P : Fin model.nR → Bool)
    (cs : Fin model.nR → Bool) (q : Fin model.nR) (hq : P q = true) :
    slots γ k S P cs ⊢ slotOwn γ k S q (cs q) ∗
      ∀ b, slotOwn γ k S q b -∗ slots γ k S P (upd cs q b) := by
  unfold slots
  have hk : (List.finRange model.nR)[q.val]? = some q := by simp
  iintro H
  icases BigSepL.bigSepL_lookup_acc_impl hk $$ H with ⟨Hq, Hc⟩
  simp only [hq, ↓reduceIte]
  iframe Hq
  iintro %b Hb
  ihave Hb' : iprop(if P q then slotOwn γ k S q (upd cs q b q) else True) $$ [Hb]
  · simp only [hq, upd, ↓reduceIte]; iexact Hb
  iapply Hc $$ %(fun _ (j : Fin model.nR) => iprop(if P j then slotOwn γ k S j (upd cs q b j) else True))
    [] Hb'
  imodintro
  iintro %i %j %hij %hne Hj
  have hji : j.val = i := finRange_getElem?_val hij
  have hjq : j ≠ q := fun e => hne (by rw [← hji, e])
  simp only [upd, if_neg hjq]
  iexact Hj

/-- Two big separating conjunctions over lists of the same length, equal element by element. -/
theorem bigSepL_congr_len {A B : Type} (l1 : List A) (l2 : List B) (Φ : Nat → A → IProp GF)
    (Ψ : Nat → B → IProp GF) (hl : l1.length = l2.length)
    (h : ∀ i x y, l1[i]? = some x → l2[i]? = some y → Φ i x ⊣⊢ Ψ i y) :
    ([∗list] i ↦ x ∈ l1, Φ i x) ⊣⊢ [∗list] i ↦ y ∈ l2, Ψ i y := by
  induction l1 generalizing l2 Φ Ψ with
  | nil => cases l2 with
    | nil => exact .rfl
    | cons => simp at hl
  | cons a l1 ih => cases l2 with
    | nil => simp at hl
    | cons b l2 =>
      exact sep_congr (h 0 a b rfl rfl)
        (ih l2 (fun i => Φ (i + 1)) (fun i => Ψ (i + 1)) (by simpa using hl)
          (fun i x y h1 h2 => h (i + 1) x y h1 h2))

/-- A per-element existential, gathered into a list of witnesses. -/
theorem bigSepL_exists_getD {A B : Type} (l : List A) (d : B) (Φ : Nat → A → B → IProp GF) :
    ([∗list] i ↦ x ∈ l, ∃ y, Φ i x y) ⊢
      ∃ ys : List B, ⌜ys.length = l.length⌝ ∗ [∗list] i ↦ x ∈ l, Φ i x (ys.getD i d) := by
  induction l generalizing Φ with
  | nil => iintro -; iexists ([] : List B); isplitr; ipureintro; rfl; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a l ih =>
    iintro ⟨⟨%y, Hy⟩, Hl⟩
    icases ih (fun i => Φ (i + 1)) $$ Hl with ⟨%ys, %hys, Hl⟩
    iexists y :: ys
    isplitr
    · ipureintro; simp [hys]
    iapply BigSepL.bigSepL_cons.2
    iframe

end

end Perennial.gryff.netN
