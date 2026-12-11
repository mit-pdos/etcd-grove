/-
**`errors.Is` of a `*fmt.wrapError` of a leaf `*errorString` `u`, at `u`, answers `true`** (herr F16 step 1b,
2026-12-11): Go's `errors.Is(fmt.Errorf("%w ...", io.ErrUnexpectedEOF), io.ErrUnexpectedEOF)`, which the WAL
decoder's wrapped errors need (decoder.go:115-116, :150). Through Perennial's `errors.Is.spec` at exact relations:
the walk visits the wrapper (no `Is`; `Unwrap` gives `u`), then `u` itself, which is the target; the walk is
deterministic (`isWalk_det`), so its answer is that hit. Lean-first.
-/
module

public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section wrapTrue
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [errs_sem : _root_.Perennial.errors.Assumptions] [fmt_sem : _root_.Perennial.fmt.Assumptions]

/-- **`errors.Is` of a `*fmt.wrapError` of the leaf `*errorString` `u`, at `u`, answers `true`** (see the file
header). -/
theorem wp_Is_wrap_true (l x : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗
        l.[fmt.wrapError, go!"err"] ↦□ interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x }}
      (App (App (Val (@! _root_.Perennial.errors.Is))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l)))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x)))
    {{ (b : Bool), RET #b; ⌜b = true⌝ }} := by
  obtain ⟨hp, hleaf, hIsU⟩ := EtcdGrove.errorString_leaf x
  obtain ⟨hIsW, hUW⟩ := (wrapError_methods (GF := GF) (hG := hG))
  obtain ⟨-, hU1, hU2⟩ := hleaf
  -- the two errors
  generalize hw : interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l = w
  generalize hu : interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x = u
  have hwu : w ≠ u := by
    rw [← hw, ← hu]; intro h
    obtain ⟨-, hne⟩ := errorString_target x _ h.symm
    exact hne rfl
  let S : GoError → Prop := fun e => e = w ∨ e = u
  let I : GoInterfaceOk → Bool → Prop := fun _ b => b = false
  let U : GoInterfaceOk → List GoError → Prop := fun ii cs => if interface.ok ii = w then cs = [u] else cs = []
  have hct : _root_.Perennial.errors.ComparableTarget (GF := GF) S u := by
    apply _root_.Perennial.errors.comparableTarget_pointer
    · intro tii ht; rw [← hu] at ht; cases ht; exact hp
    · have h1 := wrap_treeTyped (· = u) u l (by rw [← hu]; exact _root_.Perennial.errors.treeTyped_pointer _ _ hp)
      intro ii tii hii ht hty
      apply h1 ii tii _ ht hty
      rcases hii with h | h
      · right; rw [h, ← hw]
      · left; exact h
  iintro %Φ ⟨#Hi, #Hc⟩ HΦ
  ihave #Htree : _root_.Perennial.errors.errorWalkTree (GF := GF) S I U u $$ []
  · iintro !> %ii %hii
    rcases hii with h | h
    · -- the wrapper: no `Is`, `Unwrap` gives `u`
      rw [← hw] at h; cases h
      unfold _root_.Perennial.errors.errorWalkNode
      simp only [hIsW, hUW, reduceCtorEq, ↓reduceIte]
      isplitr
      · ipureintro; rfl
      iintro !> %Φ' - HΦ'
      wp_apply wp_wrapError_Unwrap l _ $$ [Hc]
      · iexact Hc
      iintro -
      iapply HΦ'
      ipureintro
      refine ⟨Or.inr rfl, ?_⟩
      show (if _ = w then _ else _)
      rw [if_pos hw]
    · -- the leaf
      rw [← hu] at h; cases h
      unfold _root_.Perennial.errors.errorWalkNode
      simp only [hIsU, hU1, hU2, ↓reduceIte]
      isplitr
      · ipureintro; rfl
      ipureintro
      show (if _ = w then _ else _)
      rw [if_neg (by intro h; apply hwu; rw [← h, ← hu])]
  wp_apply _root_.Perennial.errors.wp_Is S I U w u hct $$ [$Hi $Htree] as %b ⟨-, %hb⟩
  · ipureintro; left; rfl
  have hwn : w ≠ interface.nil := by rw [← hw]; intro h; cases h
  have hun : u ≠ interface.nil := by rw [← hu]; intro h; cases h
  have hwalk := hb hwn hun
  have htrue : _root_.Perennial.errors.IsWalk true I U u w true := by
    rw [← hw] at hwu ⊢
    refine _root_.Perennial.errors.IsWalkL.hit (cs := [u]) (fun _ => hwu) rfl ?_ ?_
    · show (if _ = _ then _ else _); rw [if_pos hw]
    · rw [← hu]; exact _root_.Perennial.errors.IsWalkL.eq rfl rfl
  have := _root_.Perennial.errors.isWalk_det (fun _ b b' h h' => h.trans h'.symm)
    (fun ii cs cs' h h' => by
      show cs = cs'
      simp only [U] at h h'
      by_cases e : GoInterface.ok ii = w
      · rw [if_pos e] at h h'; rw [h, h']
      · rw [if_neg e] at h h'; rw [h, h'])
    hwalk htrue
  iapply HΦ
  ipureintro; exact this

end wrapTrue

end EtcdGrove
end Perennial
