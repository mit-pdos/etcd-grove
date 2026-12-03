/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/N/ConnSlots.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

# Unit N1: splitting the peer slices into the dialer's, the acceptor's and the own slot, and
joining them back (`ConnectToPeers`)
-/
module

public import Gryff.Proof.gryff.N.WaitPeers

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.netN

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net proto

variable [model.GrN]

attribute [local instance] GooseGlobalGS.gooseInvGS

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.GryffCfg]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]


/-- The lower peers (dialed). -/
def below (k : Fin model.nR) : Fin model.nR → Bool := fun j => decide (j < k)
/-- The own slot (never written). -/
def atk (k : Fin model.nR) : Fin model.nR → Bool := fun j => decide (j = k)

theorem slot_dist (γ : GryffNames GF) (k : Fin model.nR) (S : PeerSlices) (j : Fin model.nR) (b : Bool) :
    slotOwn γ k S j b ⊢ (if below k j then slotOwn γ k S j b else True) ∗
      (if above k j then slotOwn γ k S j b else True) ∗
      (if atk k j then slotOwn γ k S j b else True) := by
  iintro H
  unfold below above atk
  rcases Nat.lt_trichotomy j.val k.val with h | h | h
  · have h1 : j < k := h
    have h2 : ¬ k < j := fun h' => absurd (Fin.lt_def.1 h') (by omega)
    have h3 : ¬ j = k := fun h' => by subst h'; omega
    simp only [h1, h2, h3, _root_.decide_true, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
    iframe H
    isplitl <;> itrivial
  · have h1 : ¬ j < k := fun h' => absurd (Fin.lt_def.1 h') (by omega)
    have h2 : ¬ k < j := fun h' => absurd (Fin.lt_def.1 h') (by omega)
    have h3 : j = k := Fin.ext h
    subst h3
    simp only [h1, _root_.decide_true, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
    isplitr; itrivial
    isplitr; itrivial
    iexact H
  · have h1 : ¬ j < k := fun h' => absurd (Fin.lt_def.1 h') (by omega)
    have h2 : k < j := h
    have h3 : ¬ j = k := fun h' => by subst h'; omega
    simp only [h1, h2, h3, _root_.decide_true, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
    isplitr; itrivial
    iframe H

/-- A big separating conjunction over a list of length `nR`, indexed by the replica ids. -/
theorem bigSepL_len_finRange {A : Type} (l : List A) (hl : l.length = model.nR)
    (Φ : Nat → A → IProp GF) (Ψ : Fin model.nR → IProp GF)
    (h : ∀ (j : Fin model.nR) x, l[j.val]? = some x → Φ j.val x ⊣⊢ Ψ j) :
    ([∗list] i ↦ x ∈ l, Φ i x) ⊣⊢ [∗list] j ∈ List.finRange model.nR, Ψ j :=
  bigSepL_congr_len l _ Φ (fun _ j => Ψ j) (by simp [hl]) (fun i x j hx hj => by
    have e := finRange_getElem?_val hj; subst e; exact h j x hx)

/-- The four slices as three slots (`ConnectToPeers`' start). -/
theorem slices_split (γ : GryffNames GF) (k : Fin model.nR) (S : PeerSlices) :
    S.pS ↦* List.replicate model.nR interface.nil ∗ S.rS ↦* List.replicate model.nR null ∗
      S.wS ↦* List.replicate model.nR null ∗ S.aS ↦* List.replicate model.nR false ⊢
    ⌜sliceShape S.pS model.nR ∧ sliceShape S.rS model.nR ∧ sliceShape S.wS model.nR ∧
      sliceShape S.aS model.nR⌝ ∗
    slots γ k S (below k) (fun _ => false) ∗ slots γ k S (above k) (fun _ => false) ∗
      slots γ k S (atk k) (fun _ => false) := by
  have hne : ∀ {A : Type} (x : A), List.replicate model.nR x ≠ [] := fun x => by
    have := model.nR_pos; simp; omega
  have hrep : ∀ {A : Type} (x : A) (Φ : Nat → A → IProp GF),
      ([∗list] i ↦ v ∈ List.replicate model.nR x, Φ i v) ⊣⊢
        [∗list] j ∈ List.finRange model.nR, Φ j.val x := fun x Φ =>
    bigSepL_len_finRange _ (by simp) Φ (fun j => Φ j.val x) (fun j v hv => by
      rw [List.getElem?_replicate] at hv; split at hv
      · cases hv; exact .rfl
      · cases hv)
  iintro ⟨Hp, Hr, Hw, Ha⟩
  icases ownSlice_elems _ _ (hne _) $$ Hp with ⟨%hp, Hp⟩
  icases ownSlice_elems _ _ (hne _) $$ Hr with ⟨%hr, Hr⟩
  icases ownSlice_elems _ _ (hne _) $$ Hw with ⟨%hw, Hw⟩
  icases ownSlice_elems _ _ (hne _) $$ Ha with ⟨%ha, Ha⟩
  simp only [List.length_replicate] at hp hr hw ha
  isplitr
  · ipureintro; exact ⟨hp, hr, hw, ha⟩
  ihave Hp := (hrep _ _).1 $$ Hp
  ihave Hr := (hrep _ _).1 $$ Hr
  ihave Hw := (hrep _ _).1 $$ Hw
  ihave Ha := (hrep _ _).1 $$ Ha
  ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$Hw $Ha]
  ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$Hr $H]
  ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$Hp $H]
  ihave H := BigSepL.bigSepL_mono (Ψ := fun _ j => iprop(
      (if below k j then slotOwn γ k S j false else True) ∗
      (if above k j then slotOwn γ k S j false else True) ∗
      (if atk k j then slotOwn γ k S j false else True))) (fun {_ j} _ => by
    refine .trans ?_ (slot_dist γ k S j false)
    iintro ⟨P, R, W, A⟩
    iunfold slotOwn; iexists _, _, _, _; iunfold cellsAt
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; rfl) $$ H
  icases BigSepL.bigSepL_sep_eqv.1 $$ H with ⟨HA, H⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ H with ⟨HB, HC⟩
  unfold slots
  iframe

/-- A predicate at each replica id. -/
def tri (P : Fin model.nR → IProp GF) : IProp GF := iprop([∗list] j ∈ List.finRange model.nR, P j)

theorem tri_acc (P P' : Fin model.nR → IProp GF) (q : Fin model.nR) (h : ∀ j, j ≠ q → P j = P' j) :
    tri P ⊢ P q ∗ (P' q -∗ tri P') := by
  unfold tri; exact finRange_acc P P' q h

theorem tri_sep (P Q : Fin model.nR → IProp GF) :
    tri (fun j => iprop(P j ∗ Q j)) ⊣⊢ tri P ∗ tri Q := by
  unfold tri; exact BigSepL.bigSepL_sep_eqv

theorem bigSepL_filter_ite {A : Type} (l : List A) (p : A → Bool) (Φ : A → IProp GF) :
    ([∗list] x ∈ l.filter p, Φ x) ⊣⊢ [∗list] x ∈ l, if p x then Φ x else iprop(True) := by
  induction l with
  | nil => exact .rfl
  | cons a l ih =>
    refine .trans ?_ BigSepL.bigSepL_cons.symm
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih.trans true_sep.symm
    · simp only [List.filter_cons, hp, ↓reduceIte]
      exact BigSepL.bigSepL_cons.trans (sep_congr .rfl ih)

/-- The peers of `k` as the ids other than `k`. -/
theorem peers_tri (k : Fin model.nR) (Φ : Fin model.nR → IProp GF) :
    ([∗list] q ∈ replica2.peers k, Φ q) ⊣⊢ tri (fun j => if j = k then iprop(True) else Φ j) := by
  unfold tri replica2.peers
  refine (bigSepL_filter_ite _ _ Φ).trans (BiEntails.of_eq (BigSepL.bigSepL_eq_of_forall_eq ?_))
  intro _ j
  by_cases h : j = k <;> simp [h]

theorem ite_sep (c : Prop) [Decidable c] (A B : IProp GF) :
    (if c then iprop(True) else iprop(A ∗ B)) ⊢
      (if c then iprop(True) else A) ∗ (if c then iprop(True) else B) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; iintro -; isplitl <;> itrivial
  · simp only [h, ↓reduceIte]; iintro H; iexact H

theorem tri_merge (k : Fin model.nR) (A B : Fin model.nR → IProp GF) :
    tri (fun j => if j = k then iprop(True) else A j) ∗
      tri (fun j => if j = k then iprop(True) else B j) ⊢
    tri (fun j => if j = k then iprop(True) else iprop(A j ∗ B j)) := by
  refine (tri_sep _ _).2.trans ?_
  unfold tri
  apply BigSepL.bigSepL_mono
  intro _ j _
  by_cases h : j = k
  · simp only [h, ↓reduceIte]; iintro -; itrivial
  · simp only [h, ↓reduceIte]; exact .rfl

theorem slot_gather (γ : GryffNames GF) (k : Fin model.nR) (S : PeerSlices) (j : Fin model.nR) :
    (if below k j then slotOwn γ k S j true else True) ∗
      (if above k j then slotOwn γ k S j true else True) ∗
      (if atk k j then slotOwn γ k S j false else True) ⊢
    ∃ (cv : GoInterface) (rd w : Loc), cellsAt S j.val cv rd w (decide (j ≠ k)) ∗
      (if j = k then True else peerReaderB γ j k rd [] ∗ peerWriterB γ k j w []) := by
  iintro ⟨A, B, C⟩
  unfold below above atk
  rcases Nat.lt_trichotomy j.val k.val with h | h | h
  · have h1 : j < k := h
    have h2 : ¬ k < j := fun h' => absurd (Fin.lt_def.1 h') (by omega)
    have h3 : ¬ j = k := fun h' => by subst h'; omega
    simp only [h1, h2, h3, _root_.decide_true, _root_.decide_false, ↓reduceIte,
      Bool.false_eq_true]
    iunfold slotOwn at A
    simp only [↓reduceIte]
    icases A with ⟨%cv, %rd, %w, %al, Hc, %Hal, Hr, Hw⟩
    subst Hal
    iexists cv, rd, w
    rw [decide_eq_true h3]
    iframe
  · have h3 : j = k := Fin.ext h
    subst h3
    simp only [Fin.lt_irrefl, _root_.decide_true, _root_.decide_false, ↓reduceIte,
      Bool.false_eq_true]
    iunfold slotOwn at C
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases C with ⟨%cv, %rd, %w, %al, Hc, %Hal⟩
    subst Hal
    iexists cv, rd, w
    rw [show decide (j ≠ j) = false by simp]
    iframe
  · have h1 : ¬ j < k := fun h' => absurd (Fin.lt_def.1 h') (by omega)
    have h2 : k < j := h
    have h3 : ¬ j = k := fun h' => by subst h'; omega
    simp only [h1, h2, h3, _root_.decide_true, _root_.decide_false, ↓reduceIte,
      Bool.false_eq_true]
    iunfold slotOwn at B
    simp only [↓reduceIte]
    icases B with ⟨%cv, %rd, %w, %al, Hc, %Hal, Hr, Hw⟩
    subst Hal
    iexists cv, rd, w
    rw [decide_eq_true h3]
    iframe

theorem getD_map' {A B : Type} (f : A → B) (l : List A) (i : Nat) (d : A) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- The three slots back as the four slices (`ConnectToPeers`' end), with the peers' readers
and writers, and `Alive` with the peers' entries true and the own entry false (N1-3). -/
theorem slices_join (γ : GryffNames GF) (k : Fin model.nR) (S : PeerSlices)
    (hS : sliceShape S.pS model.nR ∧ sliceShape S.rS model.nR ∧ sliceShape S.wS model.nR ∧
      sliceShape S.aS model.nR) :
    slots γ k S (below k) (fun _ => true) ∗ slots γ k S (above k) (fun _ => true) ∗
      slots γ k S (atk k) (fun _ => false) ⊢
    ∃ (cvs : List GoInterface) (rds ws : List Loc),
      ⌜rds.length = model.nR ∧ ws.length = model.nR⌝ ∗
      S.pS ↦* cvs ∗ S.rS ↦* rds ∗ S.wS ↦* ws ∗ S.aS ↦* replica2.aliveList k ∗
      tri (fun j => if j = k then iprop(True) else peerReaderB γ j k (rds.getD j.val null) []) ∗
      tri (fun j => if j = k then iprop(True) else peerWriterB γ k j (ws.getD j.val null) []) := by
  obtain ⟨hp, hr, hw, ha⟩ := hS
  unfold slots
  iintro ⟨HA, HB, HC⟩
  ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$HB $HC]
  ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$HA $H]
  let d : GoInterface × Loc × Loc := (interface.nil, null, null)
  ihave H := BigSepL.bigSepL_mono (Ψ := fun _ j => iprop(∃ t : GoInterface × Loc × Loc,
      cellsAt S j.val t.1 t.2.1 t.2.2 (decide (j ≠ k)) ∗
      (if j = k then True else peerReaderB γ j k t.2.1 [] ∗ peerWriterB γ k j t.2.2 [])))
    (fun {_ j} _ => by
      refine (slot_gather γ k S j).trans ?_
      iintro ⟨%cv, %rd, %w, Hc, H⟩
      iexists (cv, rd, w)
      iframe) $$ H
  icases bigSepL_exists_getD _ d _ $$ H with ⟨%ts, %hts, H⟩
  simp only [List.length_finRange] at hts
  ihave H := BigSepL.bigSepL_mono (Ψ := fun i j => iprop(
      sliceIndexRef GoInterface (j.val : Int) S.pS ↦ (ts.getD i d).1 ∗
      sliceIndexRef Loc (j.val : Int) S.rS ↦ (ts.getD i d).2.1 ∗
      sliceIndexRef Loc (j.val : Int) S.wS ↦ (ts.getD i d).2.2 ∗
      sliceIndexRef Bool (j.val : Int) S.aS ↦ decide (j ≠ k) ∗
      (if j = k then True else peerReaderB γ j k ((ts.map (·.2.1)).getD j.val null) []) ∗
      (if j = k then True else peerWriterB γ k j ((ts.map (·.2.2)).getD j.val null) [])))
    (fun {i j} hij => by
      have e := finRange_getElem?_val hij; subst e
      have e1 : (ts.map (·.2.1)).getD j.val null = (ts.getD j.val d).2.1 := getD_map' (·.2.1) ts j.val d
      have e2 : (ts.map (·.2.2)).getD j.val null = (ts.getD j.val d).2.2 := getD_map' (·.2.2) ts j.val d
      simp only [e1, e2]
      iintro ⟨Hc, H⟩
      iunfold cellsAt at Hc
      icases Hc with ⟨P, R, W, A⟩
      iframe P R W A
      by_cases h : j = k
      · simp only [h, ↓reduceIte]; isplitl <;> itrivial
      · simp only [h, ↓reduceIte]; iexact H) $$ H
  icases BigSepL.bigSepL_sep_eqv.1 $$ H with ⟨Hp, H⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ H with ⟨Hr, H⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ H with ⟨Hw, H⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ H with ⟨Ha, H⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ H with ⟨Hrd, Hwr⟩
  iexists ts.map (·.1), ts.map (·.2.1), ts.map (·.2.2)
  isplitr
  · ipureintro; simp [hts]
  have hcv : ∀ {A : Type} (f : GoInterface × Loc × Loc → A) (Φ : Nat → A → IProp GF),
      ([∗list] i ↦ v ∈ ts.map f, Φ i v) ⊣⊢ [∗list] i ↦ j ∈ List.finRange model.nR, Φ j.val (f (ts.getD i d)) :=
    fun f Φ => bigSepL_congr_len _ _ _ _ (by simp [hts]) (fun i v j hv hj => by
      have e := finRange_getElem?_val hj; subst e
      rw [List.getElem?_map] at hv
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
      rw [List.getD_eq_getElem?_getD, ht]; exact .rfl)
  isplitl [Hp]
  · iapply ownSlice_of_elems _ _ (by simpa [hts] using hp)
    iapply (hcv (·.1) (fun i v => iprop(sliceIndexRef GoInterface (i : Int) S.pS ↦ v))).2
    iexact Hp
  isplitl [Hr]
  · iapply ownSlice_of_elems _ _ (by simpa [hts] using hr)
    iapply (hcv (·.2.1) (fun i v => iprop(sliceIndexRef Loc (i : Int) S.rS ↦ v))).2
    iexact Hr
  isplitl [Hw]
  · iapply ownSlice_of_elems _ _ (by simpa [hts] using hw)
    iapply (hcv (·.2.2) (fun i v => iprop(sliceIndexRef Loc (i : Int) S.wS ↦ v))).2
    iexact Hw
  isplitl [Ha]
  · iapply ownSlice_of_elems _ _ (by simpa [replica2.aliveList_length] using ha)
    unfold replica2.aliveList
    rw [BigSepL.bigSepL_map]
    iapply (BigSepL.bigSepL_mono (Φ := fun i j => iprop(sliceIndexRef Bool (j.val : Int) S.aS ↦ decide (j ≠ k)))
      (fun {i j} hij => by have e := finRange_getElem?_val hij; subst e; exact .rfl))
    iexact Ha
  unfold tri
  iframe

end

end Perennial.gryff.netN
