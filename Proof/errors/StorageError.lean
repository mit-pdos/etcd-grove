/- The storage proof keeps the error's cause until the RPC tests it. -/
module
public import Proof.os.ErrnoPathErr
public import Spec.fmt.ErrorfWraps
public import Proof.syscall.ErrnoIs
public import Perennial.Proof.errors.Results

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The sentinel in the PathError returned on CreateTemp retry exhaustion. -/
def storageExistPath (err : GoInterface) : IProp GF :=
  iprop(∃ pe xe : Loc,
    ⌜err = interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe⌝ ∗
    structFieldRef io.fs.PathError go!"Err" pe ↦□ esErr xe ∗
    globalAddr _root_.Perennial.internal.oserror.ErrExist ↦□ esErr xe)

instance storageExistPath_persistent (err : GoInterface) :
    Persistent (storageExistPath (GF := GF) err) := by
  unfold storageExistPath; infer_instance

/-- An unwrapped storage error. -/
def storageBaseCause (err : GoInterface) : IProp GF :=
  iprop(⌜∃ x : Loc, err = esErr x⌝ ∨
    (∃ e : w64, ⌜e ≠ 0⌝ ∗ (⌜err = errnoErr e⌝ ∨ os.errnoPathErr err e)) ∨
    storageExistPath err)

instance storageBaseCause_persistent (err : GoInterface) :
    Persistent (storageBaseCause (GF := GF) err) := by
  unfold storageBaseCause; infer_instance

/-- Any child of a %w wrapper must be distinct from context.Canceled.
An unwrapped error can safely match at the root. -/
def storageChild (err : GoInterface) : IProp GF :=
  iprop(storageBaseCause err ∗
    □ ∀ xc : Loc, xc.[_root_.Perennial.errors.errorString, go!"s"] ↦□ go!"context canceled" -∗
      ⌜err ≠ esErr xc⌝)

instance storageChild_persistent (err : GoInterface) :
    Persistent (storageChild (GF := GF) err) := by
  unfold storageChild; infer_instance

/-- A storage error's dynamic value and enough fields to follow Unwrap.
The formatting witness is separate so logging clients can discard the cause. -/
def storageCause (err : GoInterface) : IProp GF :=
  iprop(storageBaseCause err ∨
    ∃ (ei : GoInterfaceOk) (c : GoInterface), ⌜err = .ok ei⌝ ∗ fmt.wrapsTo ei c ∗ storageChild c)

instance storageCause_persistent (err : GoInterface) :
    Persistent (storageCause (GF := GF) err) := by
  unfold storageCause; infer_instance

def storageErr (err : GoInterface) : IProp GF := iprop(fmtErrorOk err ∗ storageCause err)
instance storageErr_persistent (err : GoInterface) :
    Persistent (storageErr (GF := GF) err) := by unfold storageErr; infer_instance

def storageErrOrNil : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => storageErr (.ok ii)

instance storageErrOrNil_persistent (err : GoInterface) :
    Persistent (storageErrOrNil (GF := GF) err) := by
  cases err <;> unfold storageErrOrNil <;> infer_instance

theorem storageErr_fmt (err : GoInterface) :
    storageErr (GF := GF) err ⊢ fmtErrorOk err := by
  unfold storageErr
  iintro ⟨H, -⟩; iexact H

theorem storageErrOrNil_ne (err : GoInterface) (h : err ≠ GoInterface.nil) :
    storageErrOrNil (GF := GF) err ⊢ storageErr err := by
  cases err with
  | nil => exact absurd rfl h
  | ok ii => exact .rfl

theorem storageErrOrNil_of (err : GoInterface) :
    storageErr (GF := GF) err ⊢ storageErrOrNil err := by
  cases err with
  | nil => unfold storageErrOrNil; iintro -; itrivial
  | ok ii => exact .rfl

theorem storageErrOrNil_nil : ⊢ storageErrOrNil (GF := GF) interface.nil := by
  unfold storageErrOrNil; itrivial

theorem storageErrOrNil_fmt (err : GoInterface) :
    storageErrOrNil (GF := GF) err ⊢ fmtErrorOkOrNil err := by
  cases err with
  | nil => exact .rfl
  | ok ii => exact storageErr_fmt (.ok ii)

theorem storageErr_string (x : Loc) :
    fmtErrorOk (GF := GF) (esErr x) ⊢ storageErr (esErr x) := by
  unfold storageErr storageCause storageBaseCause
  iintro #H; iframe H
  ileft; ileft; ipureintro; exact ⟨x, rfl⟩

theorem storageErr_leaf (ei : GoInterfaceOk) (hptr : _root_.Perennial.errors.IsPointerError ei)
    (ht : ei.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty) :
    fmtErrorOk (GF := GF) (.ok ei) ⊢ storageErr (.ok ei) := by
  obtain ⟨_, x, -, hv⟩ := hptr
  have h : GoInterface.ok ei = esErr x := by
    obtain ⟨ty, v⟩ := ei
    cases ht
    cases hv
    rfl
  rw [h]; exact storageErr_string x

theorem storageErr_errno (e : w64) (he : e ≠ 0) :
    fmtErrorOk (GF := GF) (errnoErr e) ⊢ storageErr (errnoErr e) := by
  unfold storageErr storageCause storageBaseCause
  iintro #H; iframe H
  ileft; iright; ileft; iexists e
  isplitr; · ipureintro; exact he
  ileft; ipureintro; rfl

theorem storageErr_errnoPath (err : GoInterface) (e : w64) (he : e ≠ 0) :
    fmtErrorOk (GF := GF) err ∗ os.errnoPathErr err e ⊢ storageErr err := by
  unfold storageErr storageCause storageBaseCause
  iintro ⟨#H, #HP⟩; iframe H
  ileft; iright; ileft; iexists e
  isplitr; · ipureintro; exact he
  iright; iexact HP

theorem storageErr_existPath (err : GoInterface) (pe xe : Loc)
    (he : err = interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) :
    fmtErrorOk (GF := GF) err ∗ structFieldRef io.fs.PathError go!"Err" pe ↦□ esErr xe ∗
      globalAddr _root_.Perennial.internal.oserror.ErrExist ↦□ esErr xe ⊢ storageErr err := by
  unfold storageErr storageCause storageBaseCause storageExistPath
  iintro ⟨#H, #HE, #HX⟩; iframe H
  ileft; iright; iright; iexists pe, xe; iframe HE HX
  ipureintro; exact he

theorem storageErr_wrapPath (ei : GoInterfaceOk) (err : GoInterface) (e : w64) (he : e ≠ 0) :
    errOk (GF := GF) ei ∗ fmt.wrapsTo ei err ∗ os.errnoPathErr err e ⊢ storageErr (.ok ei) := by
  unfold storageErr storageCause storageChild storageBaseCause
  iintro ⟨#H, #Hw, #Hp⟩
  isplitr
  · iapply fmtErrorOk_of_errOk $$ H
  iright; iexists ei, err; iframe Hw
  isplitr; · ipureintro; rfl
  isplitr
  · iright; ileft; iexists e
    isplitr; · ipureintro; exact he
    iright; iexact Hp
  iintro !> %xc -
  iunfold os.errnoPathErr at Hp
  icases Hp with ⟨%pe, %op, %path, %herr, -⟩
  ipureintro
  rw [herr]
  intro h
  have hn := ((interface_mkOk_inj _ _ _ _).1 h).1
  injection hn with h
  rw [io.fs.PathError.ty.eq_1, _root_.Perennial.errors.errorString.ty.eq_1] at h
  injection h with h
  revert h; decide

theorem storageErr_wrapString [_root_.Perennial.errors.Assumptions]
    (ei : GoInterfaceOk) (x : Loc) (s : GoString) (h : s ≠ go!"context canceled") :
    errOk (GF := GF) ei ∗ fmt.wrapsTo ei (esErr x) ∗
      x.[_root_.Perennial.errors.errorString, go!"s"] ↦□ s ⊢ storageErr (.ok ei) := by
  unfold storageErr storageCause storageChild storageBaseCause
  iintro ⟨#H, #Hw, #Hs⟩
  isplitr
  · iapply fmtErrorOk_of_errOk $$ H
  iright; iexists ei, esErr x; iframe Hw
  isplitr; · ipureintro; rfl
  isplitr
  · ileft; ipureintro; exact ⟨x, rfl⟩
  iintro !> %xc #Hc
  ihave %hne := _root_.Perennial.errors.errorString_ne x xc _ _ h $$ Hs Hc
  ipureintro
  intro hEq
  exact hne (go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 hEq).2)

end Perennial.EtcdGrove
end
