/-
The error `watcher.Close` returns (etcd-io/etcd#19935: `err = errors.Join(err, werr)` for each stream's
close error `werr`, unless `errors.Is(err, context.Canceled)`): an error tree (`closeErrTree`) that
`errors.Is` walks without panicking. Its errors are the streams' close errors (`statusErrOk`: leaves, an
`Is` method answering for a target with a description) and the `*errors.joinError`s of the joins
(`Proof/errors/JoinTree.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.errors.JoinTree
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.cache.v3

section tree
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [errs_sem : _root_.Perennial.errors.Assumptions]

/-- **`e` is in an error tree `errors.Is` can walk against `target`** (persistent): a tree `S` (the
over-approximating one, every `Is` answer allowed) whose errors of `target`'s type hold pointers. -/
def closeErrTree (target e : GoInterface) : IProp GF :=
  iprop(∃ S : GoError → Prop,
    _root_.Perennial.errors.errorIsTree (GF := GF) S (fun _ => True) target ∗
    ⌜S e ∧ _root_.Perennial.errors.TreeTyped S target⌝)

instance closeErrTree_persistent (target e : GoInterface) :
    Persistent (closeErrTree (GF := GF) target e) := by
  unfold closeErrTree; infer_instance

/-- `nil` is in the empty tree. -/
theorem closeErrTree_nil (target : GoInterface) :
    ⊢ closeErrTree (GF := GF) target GoInterface.nil := by
  unfold closeErrTree
  iexists (· = GoInterface.nil)
  isplitl
  · iintro !> %ii %h
    cases h
  · ipureintro
    refine ⟨rfl, fun ii _ h _ _ => by cases h⟩

/-- A stream's close error (`statusErrOk`) is a one-error tree, against a target with a description
(which its `Is` method, if any, takes: `grpcErrMethodsOk`). -/
theorem statusErr_errorIsTree (w target : GoInterface) :
    statusErrOk (GF := GF) w ∗ (∃ m' : GoString, descIs target m') ⊢
      _root_.Perennial.errors.errorIsTree (GF := GF) (· = w) (fun _ => True) target := by
  iintro ⟨#Hse, ⟨%mt, #Hmt⟩⟩
  ihave ⟨%me, #Hme⟩ := statusErrOk_descIs w $$ Hse
  iintro !> %ii %h
  subst h
  iunfold statusErrOk at Hse
  icases Hse $$ %ii %rfl with ⟨-, %hleaf, #Hg, -, -⟩
  obtain ⟨-, hU1, hU2⟩ := hleaf
  unfold _root_.Perennial.errors.errorWalkNode
  simp only [hU1, hU2, ↓reduceIte]
  isplitl
  · by_cases hIs : methodSet ii.ty !! go!"Is" = some (go.Signature [go.error] false [go.bool])
    · simp only [hIs, ↓reduceIte]
      unfold grpcErrMethodsOk
      icases Hg with ⟨-, HIs⟩
      ihave #HIs' := HIs $$ %hIs
      iintro !> %Ψ - HΨ
      iapply HIs' $$ %target %me %mt %Ψ Hme Hmt
      inext
      iintro %b %-
      iapply HΨ
      ipureintro
      intro _
      trivial
    · simp only [hIs, ↓reduceIte]
      ipureintro
      intro h
      cases h
  · ipureintro
    intro _ h
    cases h

/-- A stream's close error is typed (`stTypedErr`) at a pointer target. -/
theorem statusErr_treeTyped (w target : GoInterface)
    (ht : ∀ tii, target = GoInterface.ok tii → _root_.Perennial.errors.IsPointerError tii) :
    statusErrOk (GF := GF) w ⊢ ⌜_root_.Perennial.errors.TreeTyped (· = w) target⌝ := by
  iintro #Hse
  cases w with
  | nil =>
    ipureintro
    intro ii _ h _ _
    cases h
  | ok wi =>
    iunfold statusErrOk at Hse
    icases Hse $$ %wi %rfl with ⟨-, -, -, -, %hty⟩
    ipureintro
    intro ii tii h htg hty'
    cases h
    obtain ⟨T, l, hT, -⟩ := ht tii htg
    exact hty.2.2 T (hty'.trans hT)

/-- **`errors.Join(e, w)`** of an error `e` of a tree and a stream's close error `w`: the join (a
`*errors.joinError` holding some of them, the non-`nil` ones) is in a tree too. -/
theorem closeErrTree_join
    (wp_Unwrap : errors.joinError.Unwrap.spec (GF := GF) (hG := hG))
    (target e w : GoInterface) (l : Loc) (s : GoSlice) (cs : List GoInterface)
    (hcs0 : ∀ c ∈ cs, c = e ∨ c = w)
    (ht : ∀ tii, target = GoInterface.ok tii → _root_.Perennial.errors.IsPointerError tii) :
    closeErrTree (GF := GF) target e ∗ statusErrOk (GF := GF) w ∗
      (∃ m' : GoString, descIs target m') ∗
      l.[_root_.Perennial.errors.joinError, go!"errs"] ↦□ s ∗
      s ↦*□ cs ⊢
      closeErrTree (GF := GF) target (joinErr l) := by
  iintro ⟨#Htr, #Hse, #Hd, #Hf, #Hs⟩
  iunfold closeErrTree at Htr
  icases Htr with ⟨%S, #Htree, %hSe, %hty⟩
  ihave %htyw := statusErr_treeTyped w target ht $$ Hse
  ihave #Hw := statusErr_errorIsTree w target $$ [$Hse $Hd]
  ihave #Hu := errorIsTree_union S (· = w) (fun _ => True) target $$ [$Htree $Hw]
  have hcs : ∀ c ∈ cs, S c ∨ c = w := by
    intro c hc
    rcases hcs0 c hc with rfl | rfl
    · exact Or.inl hSe
    · exact Or.inr rfl
  ihave #Hj := join_errorIsTree wp_Unwrap (fun x => S x ∨ x = w) (fun _ => True) target l s
    cs hcs $$ [$Hf $Hs $Hu]
  unfold closeErrTree
  iexists (fun x => (S x ∨ x = w) ∨ x = joinErr l)
  isplitl
  · iexact Hj
  ipureintro
  refine ⟨Or.inr rfl, join_treeTyped _ target l ?_⟩
  intro ii tii hii htg hty'
  rcases hii with hii | hii
  · exact hty ii tii hii htg hty'
  · exact htyw ii tii hii htg hty'

end tree

end EtcdGrove
end Perennial
