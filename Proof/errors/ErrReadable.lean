/-
**Which errors can be read** (`errReadable`, `Spec/errors/ErrReadable.lean`), and its uses:

* producers: an `*errors.errorString` (`errors.New`, `fmt.Errorf` without `%w`), any leaf error, a `*fmt.wrapError` of a
  readable error, an `Errno`, a `*PathError` of one (`osErrKnown`);
* uses, what etcd's `main` does with an error: `errors.AsType[*X](err)` returns (`wp_AsType_readable`) and so does
  `err.Error()` (`wp_Error_readable`).

p2-su-err, 2026-12-24. Lean-first.
-/
module

public import Spec.errors.ErrReadable
public import Proof.errors.ErrTree
public import Proof.errors.ErrKnown
public import Proof.errors.ErrorStringOk
public import Proof.errors.OsErr
public import Proof.errors.NewVar

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section tree
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`errors.AsType[*X](err)` returns** on an error that can be read. -/
theorem wp_AsType_readable [_root_.Perennial.errors.Assumptions] (err : GoInterface) (X : go.GoType) :
    {{ errReadable (GF := GF) err }}
      (App (Val #(functions _root_.Perennial.errors.AsType [go.GoType.PointerType X])) (Val #err))
    {{ (e : Loc) (found : Bool), RET (PairV #e #found); True }} := by
  iintro %Φ #H HΦ
  ihave #Ht := errReadable_tree err $$ H
  unfold errTreeAs
  ihave ⟨%S, #Htree, %hS⟩ := Ht $$ %X
  iapply (_root_.Perennial.errors.wp_AsType S err (T' := Loc) (T := go.GoType.PointerType X)) $$ []
  · iframe Htree
    ipureintro; exact hS
  iexact HΦ

/-- **`err.Error()` returns** on an error that can be read. -/
theorem wp_Error_readable (ii : GoInterfaceOk) :
    {{ errReadable (GF := GF) (GoInterface.ok ii) }}
      (App (Val #(methods ii.ty go!"Error" ii.v)) (Val #()))
    {{ (s : GoString), RET #s; True }} := by
  iintro %Φ #H HΦ
  ihave #Hf := errReadable_fmtErrorOk _ $$ H
  unfold fmtErrorOk
  icases Hf with ⟨-, #Hf⟩
  rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
  iapply Hf
  inext
  iintro %s
  iapply HΦ
  itrivial

/-- Proves a type's method set lacks a method of some signature, or has one, from its `go.MethodSetIs`. -/
macro "err_method" : tactic => `(tactic| (
  first
    | (apply Perennial.EtcdGrove.fmt.methodSet_some
       first | rfl | decide | (simp [go.methodSetLookup]; done))
    | (intro h; revert h
       rw [Perennial.EtcdGrove.fmt.methodSet_none _ _ (by first | rfl | decide | simp [go.methodSetLookup])]
       intro h; exact nomatch h)))

/-- **A leaf error** (no `As`, no `Unwrap`), holding a pointer if its type is a pointer type. -/
theorem errTreeAs_leaf [_root_.Perennial.errors.Assumptions] (ii : GoInterfaceOk) (hleaf : _root_.Perennial.errors.isLeafError ii)
    (hv : ∀ X, ii.ty = go.GoType.PointerType X → ∃ l : Loc, ii.v = #l) :
    ⊢ errTreeAs (GF := GF) (GoInterface.ok ii) := by
  unfold errTreeAs
  iintro !> %X
  iexists (· = interface.ok ii)
  isplitl
  · iapply _root_.Perennial.errors.isErrorTree_leaf ii hleaf
    unfold _root_.Perennial.errors.AsTypeTyped
    have hu : underlying (go.GoType.PointerType X) = go.GoType.PointerType X := go.is_underlying
    simp only [hu, go.isInterfaceType, Bool.false_eq_true, ↓reduceIte]
    intro h
    obtain ⟨l, hl⟩ := hv X h
    exact ⟨l, hl.symm⟩
  · ipureintro; rfl

/-- **A pointer error that wraps `c`**: no `As`, and an `Unwrap() error` that returns `c`. -/
theorem errTreeAs_wrap (T : go.GoType) (l : Loc) (c : GoInterface)
    (hAs : methodSet (go.GoType.PointerType T) !! go!"As" ≠ some (go.Signature [go.any] false [go.bool]))
    (hU : methodSet (go.GoType.PointerType T) !! go!"Unwrap" = some (go.Signature [] false [go.error])) :
    (□ {{ (True : IProp GF) }}
        (App (Val #(methods (go.GoType.PointerType T) go!"Unwrap" #l)) (Val #()))
      {{ RET #c; True }}) ∗ errTreeAs c ⊢
      errTreeAs (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) := by
  iintro ⟨#Hu, #Hc⟩
  unfold errTreeAs
  iintro !> %X
  ihave ⟨%S, #Htree, %hS⟩ := Hc $$ %X
  iexists (fun e => S e ∨ e = interface.mkOk (go.GoType.PointerType T) #l)
  isplitl
  rotate_left
  · ipureintro; exact Or.inr rfl
  iintro !> %ii %hii
  by_cases hw : interface.ok ii = interface.mkOk (go.GoType.PointerType T) #l
  · cases hw
    unfold _root_.Perennial.errors.asTypeNode
    simp only [hAs, hU, ↓reduceIte]
    isplitr
    · ipureintro
      unfold _root_.Perennial.errors.AsTypeTyped
      have hu : underlying (go.GoType.PointerType X) = go.GoType.PointerType X := go.is_underlying
      simp only [hu, go.isInterfaceType, Bool.false_eq_true, ↓reduceIte]
      intro _; exact ⟨l, rfl⟩
    isplitr
    · itrivial
    iintro !> %Φ - HΦ
    wp_apply Hu
    iapply HΦ
    ipureintro; exact Or.inl hS
  · have hS' : S (interface.ok ii) := hii.resolve_right hw
    ihave Hn := Htree $$ %ii %hS'
    unfold _root_.Perennial.errors.asTypeNode
    iNamed Hn
    iframe %
    iframe HAs
    by_cases h1 : methodSet ii.ty !! go!"Unwrap" = some (go.Signature [] false [go.error])
    · simp only [h1, ↓reduceIte]
      iintro !> %Φ - HΦ
      wp_apply HUnwrap as %e %He
      iapply HΦ
      ipureintro; exact Or.inl He
    · by_cases h2 : methodSet ii.ty !! go!"Unwrap" =
          some (go.Signature [] false [go.GoType.SliceType go.error])
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        iintro !> %Φ - HΦ
        wp_apply HUnwrap as %s %dq %es ⟨Hs, %Hes⟩
        iapply HΦ
        iframe
        ipureintro; exact fun e he => Or.inl (Hes e he)
      · simp only [h1, h2, ↓reduceIte]
        itrivial

end tree

section producers
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [errs_sem : _root_.Perennial.errors.Assumptions]

/-- **An `*errors.errorString`**, its `Error()` known to return. -/
theorem errReadable_errorString (x : Loc) :
    fmtErrorOk (GF := GF) (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) ⊢
      errReadable (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  iintro #H
  unfold interface.mkOk
  iapply errReadable_intro _ (by err_method)
  isplitr
  · iexact H
  iapply errTreeAs_leaf
  · refine ⟨?_, ?_, ?_⟩ <;> err_method
  · intro X _; exact ⟨x, rfl⟩

/-- An error a program can read may be wrapped by `fmt.Errorf` (`errOk`). -/
theorem errOk_of_errReadable (e : GoInterfaceOk) : errReadable (GF := GF) (GoInterface.ok e) ⊢ errOk e :=
  (errReadable_fmtErrorOk _).trans (errOk_of_fmtErrorOk e)

/-- **An `*errors.errorString`** known only as `errOk` (its `Error()` returns). -/
theorem errReadable_errorString_errOk (x : Loc) :
    errOk (GF := GF) ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ ⊢
      errReadable (GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) := by
  iintro #H
  iapply errReadable_errorString x
  iunfold errOk at H
  icases H with ⟨%h, #HE⟩
  unfold interface.mkOk fmtErrorOk fmt.stringMethodSpec
  isplitr
  · ipureintro; exact h
  imodintro
  iexact HE

/-- An `errors.New` package variable's error (`errors.newVar`). -/
theorem errReadable_newVar (X msg : GoString) (v : GoInterface) :
    _root_.Perennial.errors.newVar (GF := GF) X msg ∗ globalAddr X ↦□ v ⊢ errReadable v := by
  iintro ⟨#H, #Hv⟩
  iunfold _root_.Perennial.errors.newVar at H
  icases H with ⟨%x, #Hx, -, #He⟩
  icombine Hv Hx gives %h
  subst h
  iapply errReadable_errorString x
  iapply errorString_fmtErrorOk x msg
  iexact He

/-- As `errReadable_newVar`, from this repository's `errorsNewVar`. -/
theorem errReadable_errorsNewVar (X msg : GoString) (v : GoInterface) :
    errorsNewVar (GF := GF) X msg ∗ globalAddr X ↦□ v ⊢ errReadable v := by
  iintro ⟨#H, #Hv⟩
  iunfold errorsNewVar at H
  icases H with ⟨%x, #Hx, #He⟩
  icombine Hv Hx gives %h
  subst h
  iapply errReadable_errorString x
  iapply errorString_fmtErrorOk x msg
  iexact He

/-- **A `*fmt.wrapError` of a readable error** (`fmt.wrapsTo`), its `Error()` known to return. -/
theorem errReadable_wrapsTo [_root_.Perennial.fmt.Assumptions] (w : GoInterfaceOk) (c : GoInterface) :
    fmt.wrapsTo (GF := GF) w c ∗ errOk w ∗ errReadable c ⊢ errReadable (GoInterface.ok w) := by
  iintro ⟨#Hw, #Hok, #Hc⟩
  iunfold fmt.wrapsTo at Hw
  icases Hw with ⟨%l, %hw, #Hl⟩
  subst hw
  iapply errReadable_intro _ (by err_method)
  isplitr
  · iapply fmtErrorOk_of_errOk; iexact Hok
  iapply errTreeAs_wrap _root_.Perennial.fmt.wrapError.ty l c
  · err_method
  · err_method
  isplitr
  · imodintro
    iintro %Φ !> - HΦ
    wp_apply fmt.wrapError.Unwrap.wp_proof l c $$ [Hl]
    · iexact Hl
    iapply HΦ
    itrivial
  · iapply errReadable_tree; iexact Hc

end producers

section oserr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [syscall.Assumptions] [os.Assumptions] [errs_sem : _root_.Perennial.errors.Assumptions]

/-- A nonzero `Errno` is a leaf. -/
theorem errTreeAs_errno (e : w64) (he : e ≠ 0) : ⊢ errTreeAs (GF := GF) (errnoErr e) := by
  have hen : errnoErr e = interface.mkOk syscall.Errno.ty #e := by
    unfold errnoErr; simp only [he, ↓reduceIte]
  rw [hen]
  unfold interface.mkOk
  iapply errTreeAs_leaf
  · refine ⟨?_, ?_, ?_⟩ <;> err_method
  · intro X h; exact absurd h (errno_ne_ptr X)

/-- **The OS's errors can be read**: an `Errno`; a `*PathError` of a readable error. -/
instance osErr_errReadable : OsErr (errReadable (GF := GF) (hG := hG)) where
  pers := inferInstance
  fmt := errReadable_fmtErrorOk
  errno := by
    intro e he
    have hen : errnoErr e = GoInterface.ok ⟨syscall.Errno.ty, #e⟩ := by
      unfold errnoErr; simp only [he, ↓reduceIte, interface.mkOk]
    iintro #Hsys
    ihave #Hf := errnoErr_fmtErrorOk e he $$ Hsys
    ihave #Ht := errTreeAs_errno (GF := GF) e he
    rw [hen]
    iapply errReadable_intro _ (by err_method)
    isplitr
    · iexact Hf
    · iexact Ht
  pathErr := by
    intro pe op path err
    iintro #Op #Path #Err #H
    unfold interface.mkOk
    iapply errReadable_intro _ (by err_method)
    isplitr
    · iapply (os.pathError_fmtErrorOk pe op path err) $$ Op Path Err
      iapply errReadable_fmtErrorOk; iexact H
    iapply errTreeAs_wrap io.fs.PathError.ty pe err
    · err_method
    · err_method
    isplitr
    · imodintro
      iintro %Φ !> - HΦ
      wp_apply wp_pathError_Unwrap pe err $$ [Err]
      · iexact Err
      iapply HΦ
      itrivial
    · iapply errReadable_tree; iexact H

theorem errReadableOrNil_errOrNil (err : GoInterface) :
    errOrNil (errReadable (GF := GF) (hG := hG)) err ⊢ errReadableOrNil err := by
  cases err <;> exact .rfl

/-- **An error of a known shape** (`osErrKnown`: an `Errno`, or a `*PathError` of one) can be read. -/
theorem errReadableOrNil_osErrKnown (err : GoInterface) :
    syscall.errnoOk (GF := GF) ∗ osErrKnown err ⊢ errReadableOrNil err := by
  iintro ⟨#Hsys, #Hk⟩
  iunfold osErrKnown at Hk
  icases Hk with (%h | ⟨%e, %he, (%h | #Hp)⟩)
  · subst h; iapply errReadableOrNil_nil
  · subst h
    iapply errReadableOrNil_of
    iapply (osErr_errReadable.errno e he) $$ Hsys
  · iapply errReadableOrNil_of
    iapply (errnoPathErr_osErr (errReadable (GF := GF) (hG := hG)) err e he) $$ Hsys Hp

/-- An error of a known shape (`osErrKnown`) that is not `nil` can be read. -/
theorem errReadable_osErrKnown (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    syscall.errnoOk (GF := GF) ∗ osErrKnown err ⊢ errReadable err :=
  (errReadableOrNil_osErrKnown err).trans (errReadableOrNil_ne err hne)

/-- `errnoErr e` of a nonzero `e` can be read. -/
theorem errReadable_errnoErr (e : w64) (he : e ≠ 0) :
    syscall.errnoOk (GF := GF) ⊢ errReadable (errnoErr e) :=
  osErr_errReadable.errno e he

/-- The `Errno` environment an open file's predicate holds. -/
theorem os.ownFile_errnoOk (f : Loc) (fd : w64) (name : GoString) (dq : DFrac) :
    os.ownFile (GF := GF) f fd name dq ⊢ os.ownFile f fd name dq ∗ syscall.errnoOk := by
  unfold os.ownFile
  iintro ⟨%inner, #Hf, Hfd, #Hn, #Hn0b, #Hap0, #Hsys⟩
  isplitl
  · iexists inner; iframe; iframe #
  · iexact Hsys

end oserr

end EtcdGrove
end Perennial
