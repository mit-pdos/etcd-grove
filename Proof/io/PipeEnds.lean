/-
The two ends of a measured pipe (`ends`), with what their errors are promised to be: the vocabulary of
`wp_pipe_exact` (`PipeExactLinked.lean`), stated here as `wp_pipe_exact.law` for the proofs that take it.
-/
module

public import Proof.io.PipeExact
public import Proof.io.ExactReader
public import Proof.io.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.io.PipeExact
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std
open _root_.Perennial.io (onceError pipe PipeReader PipeWriter ErrClosedPipe EOF)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.io.Assumptions]

/-- Errors visible from Write and Read respectively. -/
def writeErr (E : GoInterface → IProp GF) (e : GoInterface) : IProp GF :=
  iprop(⌜e ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil e ∗ E e)

abbrev readErr (F : GoInterface → IProp GF) (e : GoInterface) : IProp GF :=
  io.errAt (fun _ => F) [] e

/-- Evidence about the two possible default errors, shared between all pipes. -/
def defaults (E F : GoInterface → IProp GF) : IProp GF :=
  iprop((∃ e : GoInterface, globalAddr ErrClosedPipe ↦□ e ∗ □ writeErr E e ∗ readErr F e) ∗
    ∃ e : GoInterface, globalAddr EOF ↦□ e ∗ readErr F e)

instance defaults_persistent (E F : GoInterface → IProp GF) :
    Persistent (defaults E F) := by unfold defaults; infer_instance

omit [_root_.Perennial.io.Assumptions] in
/-- The tree property of a snapshot error supplies the typing evidence for Read.
Choose a pointer target of the error's own dynamic type when that type is a pointer. -/
theorem readErr_errStrOk (e : GoInterface) :
    http.errStrOk (GF := GF) e ⊢ readErr http.errStrOk e := by
  iintro #He
  unfold readErr io.errAt
  isplitr
  · iright; imodintro; iexact He
  iunfold http.errStrOk at He
  icases He with (%hn | ⟨%ei, %he, -, #Ht, -⟩)
  · subst e
    ipureintro; exact _root_.Perennial.io.ptrTyped_nil
  subst e
  by_cases h : ∃ t, ei.ty = go.GoType.PointerType t
  · obtain ⟨t, ht⟩ := h
    let i : GoInterfaceOk := ⟨go.GoType.PointerType t, #null⟩
    have hp : ∀ j, GoInterface.ok i = GoInterface.ok j →
        _root_.Perennial.errors.IsPointerError j := by
      intro j hj
      cases hj
      exact ⟨t, null, rfl, rfl⟩
    iunfold http.errTreeOk at Ht
    icases Ht $$ %(GoInterface.ok i) %hp with ⟨%S, %M, %hs, -⟩
    ipureintro
    intro j _ hj _
    cases hj
    exact hs.2 ei i hs.1 rfl ht
  ipureintro
  intro j t hj ht
  cases hj
  exact (h ⟨t, ht⟩).elim

theorem defaults_errStrOk :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢ defaults http.errStrOk http.errStrOk := by
  iintro #Hinit
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hinit
  icases Hi with ⟨-, -, -, -, #HEOF, -, -, -, -, #HCP, -⟩
  iunfold _root_.Perennial.errors.newVar at HEOF HCP
  icases HEOF with ⟨%x, #Hg, -, #HM⟩
  icases HCP with ⟨%y, #Hg', -, #HM'⟩
  ihave #Heof := http.errorString_errStrOk x _ $$ HM
  ihave #Hclosed := http.errorString_errStrOk y _ $$ HM'
  unfold defaults
  isplitr
  · iexists _
    iframe Hg'
    isplitr
    · imodintro
      unfold writeErr
      isplitr
      · ipureintro; simp [interface.mkOk]
      iframe Hclosed
      simp only [fmtErrorOkOrNil, interface.mkOk]
      iapply EtcdGrove.errorString_fmtErrorOk y _ $$ HM'
    iapply readErr_errStrOk $$ Hclosed
  iexists _
  iframe Hg
  iapply readErr_errStrOk $$ Heof

/-- CloseWithError takes the evidence that the opposite end needs for err. -/
def closeWith (i : GoInterfaceOk) (P : GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ e : GoInterface, {{ P e }}
    (App (Val #(methods i.ty go!"CloseWithError" i.v)) (Val #e))
    {{ RET #GoInterface.nil; True }})

instance closeWith_persistent (i : GoInterfaceOk) (P : GoInterface → IProp GF) :
    Persistent (closeWith i P) := by unfold closeWith; infer_instance

/-- The writer can run immediately. After Size the reader deposits T and may
read or close. Every WriteTo return supplies T and ready via returned, so the
writer goroutine can close the snapshot before closing the pipe. -/
def ends (pr pw : Loc) (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (E F : GoInterface → IProp GF) : IProp GF :=
  let w : GoInterfaceOk := ⟨go.GoType.PointerType PipeWriter.ty, #pw⟩
  let r : GoInterfaceOk := ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
  iprop(io.writerOkLeIf w size (writer γ T) (broken γ T) E
      (fun bs => bs.length = size → image bs) ∗ writer γ T false [] ∗
    □ (ready γ T -∗ io.rcCloseOk (GoInterface.ok w) ∗ closeWith w (readErr F)) ∗
    io.exactStream r (reader γ T size image) F ∗
    (T ={⊤}=∗ reader γ T size image [] ∗ io.rcCloseOk (GoInterface.ok r) ∗
      closeWith r (fun e => iprop(⌜e = GoInterface.nil⌝ ∨ □ writeErr E e))))

/-- `io.Pipe()` of a measured pipe (`wp_pipe_exact`). -/
abbrev wp_pipe_exact.law : Prop :=
  ∀ (T : IProp GF) (size : Nat) (image : List w8 → Prop) (E F : GoInterface → IProp GF), 0 < size →
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ defaults E F }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw); ∃ γ, ends pr pw γ T size image E F }}

end Perennial.EtcdGrove.io.PipeExact
