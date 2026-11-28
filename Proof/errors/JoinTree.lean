/-
Error trees (`errors.errorIsTree`) with `errors.Join` errors in them: a `*errors.joinError` whose
`errs` field (`errors.JoinPtr.spec`) holds errors of a tree is a node of it (no `Is` method, `Unwrap()
[]error` returning the field: `errors.joinError.Unwrap.spec`), and two trees make one
(`errorIsTree_union`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.errors.joinError__Unwrap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section tree
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [errs_sem : _root_.Perennial.errors.Assumptions]

/-- A `*errors.joinError` (`errors.Join`'s result). -/
abbrev joinErr (l : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.joinError.ty) #l

/-- `*errors.joinError`'s methods: no `Is`, `Unwrap() []error`. -/
theorem joinError_methods :
    methodSet (go.GoType.PointerType _root_.Perennial.errors.joinError.ty) !! go!"Is" = none ∧
    methodSet (go.GoType.PointerType _root_.Perennial.errors.joinError.ty) !! go!"Unwrap" =
      some (go.Signature [] false [go.GoType.SliceType go.error]) := by
  have h1 := go.MethodSetIs.method_set_is
    (t := go.GoType.PointerType _root_.Perennial.errors.joinError.ty) go!"Is"
  have h2 := go.MethodSetIs.method_set_is
    (t := go.GoType.PointerType _root_.Perennial.errors.joinError.ty) go!"Unwrap"
  refine ⟨?_, ?_⟩
  · rw [h1]; try decide
  · rw [h2]; try simp [go.methodSetLookup]

/-- A node of a tree is one of a larger tree. -/
theorem errorIsNode_mono (S S' : GoError → Prop) (M : GoInterfaceOk → Prop) (target : GoError)
    (hS : ∀ e, S e → S' e) (ii : GoInterfaceOk) (hii : S (interface.ok ii)) :
    _root_.Perennial.errors.errorIsTree (GF := GF) S M target ⊢
      _root_.Perennial.errors.errorIsNode (GF := GF) S' M target ii := by
  iintro #Ht
  ihave Hn := Ht $$ %ii %hii
  dsimp only [_root_.Perennial.errors.errorIsNode]
  unfold _root_.Perennial.errors.errorWalkNode
  iNamed Hn
  isplitl []
  · iexact HIs
  by_cases h1 : methodSet ii.ty !! go!"Unwrap" = some (go.Signature [] false [go.error])
  · simp only [h1, ↓reduceIte]
    iintro !> %Φ - HΦ
    wp_apply HUnwrap as %e ⟨%He, %Hu⟩
    iapply HΦ
    ipureintro
    exact ⟨hS _ He, fun e' he' => hS _ (Hu e' he')⟩
  · by_cases h2 : methodSet ii.ty !! go!"Unwrap" =
        some (go.Signature [] false [go.GoType.SliceType go.error])
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      iintro !> %Φ - HΦ
      wp_apply HUnwrap as %s %dq %es ⟨Hs, %Hes, %Hu⟩
      iapply HΦ
      iframe
      ipureintro
      exact ⟨fun e he => hS _ (Hes e he), fun e he => hS _ (Hu e he)⟩
    · simp only [h1, h2, ↓reduceIte]
      ipureintro; intro _ h; cases h

/-- Two trees make one. -/
theorem errorIsTree_union (S1 S2 : GoError → Prop) (M : GoInterfaceOk → Prop) (target : GoError) :
    _root_.Perennial.errors.errorIsTree (GF := GF) S1 M target ∗
      _root_.Perennial.errors.errorIsTree (GF := GF) S2 M target ⊢
      _root_.Perennial.errors.errorIsTree (GF := GF) (fun e => S1 e ∨ S2 e) M target := by
  iintro ⟨#H1, #H2⟩
  iintro !> %ii %hii
  rcases hii with h | h
  · iapply errorIsNode_mono S1 _ M target (fun _ he => Or.inl he) ii h $$ H1
  · iapply errorIsNode_mono S2 _ M target (fun _ he => Or.inr he) ii h $$ H2

/-- The tree of a `*errors.joinError` of errors of the tree `S`: `S` with the join added. -/
theorem join_errorIsTree
    (wp_Unwrap : errors.joinError.Unwrap.spec (GF := GF) (hG := hG))
    (S : GoError → Prop) (M : GoInterfaceOk → Prop) (target : GoError) (l : Loc) (s : GoSlice)
    (cs : List GoInterface) (hcs : ∀ c ∈ cs, S c) :
    l.[_root_.Perennial.errors.joinError, go!"errs"] ↦□ s ∗ s ↦*□ cs ∗
      _root_.Perennial.errors.errorIsTree (GF := GF) S M target ⊢
      _root_.Perennial.errors.errorIsTree (GF := GF) (fun e => S e ∨ e = joinErr l) M target := by
  obtain ⟨hIs, hU⟩ := (joinError_methods (GF := GF) (hG := hG))
  have hne : ¬ (some (go.Signature [] false [go.GoType.SliceType go.error]) =
      some (go.Signature [] false [go.error])) := by
    first | decide | (intro h; cases h) | simp [go.error]
  iintro ⟨#Hf, #Hs, #Htree⟩
  iintro !> %ii %hii
  by_cases hw : interface.ok ii = joinErr l
  · cases hw
    unfold _root_.Perennial.errors.errorWalkNode
    simp only [hIs, hU, hne, reduceCtorEq, ↓reduceIte]
    isplitr
    · ipureintro; intro h; cases h
    iintro !> %Φ - HΦ
    wp_apply wp_Unwrap l s $$ [Hf]
    · iexact Hf
    iapply HΦ
    iframe #
    ipureintro
    exact ⟨fun e he => Or.inl (hcs e he), fun e he => Or.inl (hcs e he)⟩
  · have hS : S (interface.ok ii) := hii.resolve_right hw
    iapply errorIsNode_mono S _ M target (fun _ he => Or.inl he) ii hS $$ Htree

/-- A `*errors.joinError` is typed as the tree it is added to. -/
theorem join_treeTyped (S : GoError → Prop) (target : GoError) (l : Loc)
    (h : _root_.Perennial.errors.TreeTyped S target) :
    _root_.Perennial.errors.TreeTyped (fun e => S e ∨ e = joinErr l) target := by
  intro ii tii hii ht hty
  rcases hii with hii | hii
  · exact h ii tii hii ht hty
  · cases hii; exact ⟨l, rfl⟩

end tree

end EtcdGrove
end Perennial
