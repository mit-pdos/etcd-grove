/-
`InstanceSpace` with a per-slot predicate (the part `EpaxosStar/`'s own; `Epaxos/`'s `HCtx.lean`
section "`InstanceSpace` with a per-slot predicate", over the new `ownRep`, whose rows carry the
executor's log): `repInstsP`, its access `repInstsP_acc`, the representation's rows as an instance
(`repInsts_P`), and the two slot readings the scans need: a slot's instance read and given back
(`SlotReadable`, `updateCommitted`), and its `Seq` (`SeqReadable`, `updateAttributes`). A caller
that keeps one slot's pointer known across a call (`startPhase1`, the handlers) passes the
representation's predicate updated at that slot (`updP`).

The handler context (`HCtx`) imports this module rather than declaring these names again.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.EpBase

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model epaxosProof

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `P` at `x` replaced by `a`. -/
def updP {α : Type} (P : InstId → α) (x : InstId) (a : α) : InstId → α :=
  fun y => if y = x then a else P y

theorem updP_self {α : Type} (P : InstId → α) (x : InstId) : updP P x (P x) = P := by
  funext y; unfold updP; split
  · subst_vars; rfl
  · rfl

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions] [TH : StateTreemap GF]

/-- The rows of `InstanceSpace`, slot `x` with pointer `pt` described by `P x pt`. -/
def repInstsP (r : Loc) (P : InstId → Loc → IProp GF) : IProp GF :=
  iprop(∃ (iss : GoSlice) (rows : List GoSlice),
    efld r go!"InstanceSpace" ↦□ iss ∗ iss ↦*□ rows ∗ ⌜rows.length = nR⌝ ∗
    [∗list] q ↦ row ∈ rows, ∃ ptrs : List Loc, row ↦* ptrs ∗ ⌜ptrs.length = MAX_INSTANCE⌝ ∗
      [∗list] n ↦ pt ∈ ptrs, P ⟨q, n⟩ pt)

/-- The representation's slot predicate (`log`: the executed instances). -/
abbrev instAtP (γ : EpNames) (i : Nat) (inst : InstId → Option (InstRec WCmd)) (log : List InstId) :
    InstId → Loc → IProp GF :=
  fun x pt => instAt γ i x (decide (x ∈ log)) pt (inst x)

/-- The representation's rows are the per-slot rows with `instAt`. -/
theorem repInsts_P (γ : EpNames) (i : Nat) (r : Loc) (inst : InstId → Option (InstRec WCmd))
    (log : List InstId) :
    repInsts (GF := GF) γ i r inst log ⊣⊢ repInstsP r (instAtP γ i inst log) := by
  unfold repInsts repInstsP ownRowI instAtP instAt
  exact .rfl

/-- Open slot `x`: its row's pointers, its pointer and predicate; close it with a new pointer
and a new predicate for the slot. -/
theorem repInstsP_acc (r : Loc) (P : InstId → Loc → IProp GF) (x : InstId)
    (hq : x.q < nR) (hn : x.i < MAX_INSTANCE) :
    repInstsP r P ⊢ ∃ (iss : GoSlice) (rows : List GoSlice) (row : GoSlice)
        (ptrs : List Loc) (pt : Loc),
      efld r go!"InstanceSpace" ↦□ iss ∗ iss ↦*□ rows ∗ ⌜rows[x.q]? = some row⌝ ∗
      row ↦* ptrs ∗ ⌜ptrs[x.i]? = some pt ∧ ptrs.length = MAX_INSTANCE⌝ ∗ P x pt ∗
      (∀ (pt' : Loc) (Q : Loc → IProp GF), row ↦* ptrs.set x.i pt' -∗ Q pt' -∗
        repInstsP r (updP P x Q)) := by
  obtain ⟨q, n⟩ := x
  dsimp only at hq hn ⊢
  unfold repInstsP
  iintro ⟨%iss, %rows, #Hiss, #Hrows, %Hlen, Hrs⟩
  obtain ⟨row, Hrow⟩ : ∃ row, rows[q]? = some row :=
    ⟨rows[q]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  icases bigSepL_set_acc' Hrow $$ Hrs with ⟨Hr, Hclose⟩
  icases Hr with ⟨%ptrs, Hptrs, %Hplen, Hps⟩
  obtain ⟨pt, Hp⟩ : ∃ pt, ptrs[n]? = some pt :=
    ⟨ptrs[n]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  icases bigSepL_set_acc' Hp $$ Hps with ⟨Hx, Hpclose⟩
  iexists iss, rows, row, ptrs, pt
  iframe Hiss Hrows Hptrs Hx
  isplitr
  · ipureintro; exact Hrow
  isplitr
  · ipureintro; exact ⟨Hp, Hplen⟩
  iintro %pt' %Q Hptrs HQ
  ihave Hps := Hpclose $$ %(fun k z => updP P ⟨q, n⟩ Q ⟨q, k⟩ z) %pt' [] [HQ]
  · ipureintro
    intro k hk
    funext z
    simp only [updP, InstId.mk.injEq, true_and, hk, ite_false]
  · simp only [updP, ite_true]; iexact HQ
  ihave Hrs := Hclose $$ %(fun q' row => iprop(∃ ptrs : List Loc, row ↦* ptrs ∗
      ⌜ptrs.length = MAX_INSTANCE⌝ ∗ [∗list] k ↦ pt ∈ ptrs, updP P ⟨q, n⟩ Q ⟨q', k⟩ pt)) %row []
      [Hptrs Hps]
  · ipureintro
    intro k hk
    funext row'
    congr 1; funext ptrs'; congr 1; congr 1; congr 1
    funext k' z
    simp only [updP, InstId.mk.injEq, hk, _root_.false_and, ite_false]
  · iexists ptrs.set n pt'
    iframe Hptrs
    isplitr
    · ipureintro; simp [Hplen]
    iexact Hps
  iexists iss, rows
  iframe Hiss Hrows
  isplitr
  · ipureintro; exact Hlen
  have hset : rows.set q row = rows := by
    have := List.getElem?_eq_some_iff.mp Hrow
    rw [← this.2]; exact List.set_getElem_self this.1
  rw [hset]
  iexact Hrs

/-- A slot predicate whose slot is `nil` or an instance that can be read and given back, the
latter only below the row's last slot (`updateCommitted`'s scan, which reads `Status`). -/
def SlotReadable (P : InstId → Loc → IProp GF) : Prop :=
  ∀ x pt, P x pt ⊢ (⌜pt = null⌝ ∗ P x pt) ∨
    (⌜x.i + 2 ≤ MAX_INSTANCE⌝ ∗ ∃ y : epaxos.Instance, pt ↦ y ∗ (pt ↦ y -∗ P x pt))

theorem instAtP_slot (γ : EpNames) (i : Nat) (inst : InstId → Option (InstRec WCmd))
    (log : List InstId) (hib : instBounds inst) :
    SlotReadable (instAtP (GF := GF) γ i inst log) := by
  intro x pt
  simp only [instAtP]
  rcases hx : inst x with _ | w
  · unfold instAt
    iintro %H; ileft; isplitr <;> ipureintro <;> exact H
  · have hb : x.i + 2 ≤ MAX_INSTANCE := by
      by_cases hh : x.i + 2 ≤ MAX_INSTANCE
      · exact hh
      · have := hib x (Or.inr (by omega)); rw [hx] at this; cases this
    unfold instAt ownInst
    iintro ⟨%y, Hy, %Hyf, Hrest⟩
    iright
    isplitr
    · ipureintro; exact hb
    iexists y
    iframe Hy
    iintro Hy
    iexists y
    iframe Hy Hrest
    ipureintro; exact Hyf

/-- A slot whose instance's `Seq` can be read (`updateAttributes`'s `InstanceSpace[q][d].Seq`)
and given back, as the model's `seqAt` reads it off `inst`. -/
def SeqReadable (inst : InstId → Option (InstRec WCmd)) (P : InstId → Loc → IProp GF) : Prop :=
  ∀ x pt w, inst x = some w → P x pt ⊢
    ∃ y : epaxos.Instance, pt ↦ y ∗ ⌜sint.Z y.Seq' = w.seq⌝ ∗ (pt ↦ y -∗ P x pt)

theorem instAtP_seq (γ : EpNames) (i : Nat) (inst : InstId → Option (InstRec WCmd))
    (log : List InstId) : SeqReadable inst (instAtP (GF := GF) γ i inst log) := by
  intro x pt w hw
  simp only [instAtP, hw]
  unfold instAt ownInst
  iintro ⟨%y, Hy, %Hyf, Hrest⟩
  iexists y
  iframe Hy
  isplitr
  · ipureintro; exact Hyf.2.2.2.1
  iintro Hy
  iexists y
  iframe Hy Hrest
  ipureintro; exact Hyf

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
