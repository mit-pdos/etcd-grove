/- Reader errors from a pipe closed by Close. The writer uses the
usual error contract. The reader retains the concrete error type and
message for errors.Is and subsequent translation to a gRPC status. -/
module

public import Proof.io.PipeExactLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.io.PipeExact
open Iris Iris.BI Iris.ProofMode
open _root_.Perennial.io (EOF ErrClosedPipe ErrUnexpectedEOF)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

def readLeaf (e : GoInterface) : IProp GF :=
  iprop(∃ (x : Loc) (m : GoString),
    ⌜e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x⌝ ∗
    □ ∀ Φ : val → IProp GF, ▷ Φ #m -∗
      WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
        go!"Error" #x)) (Val #())) {{ Φ }})

instance readLeaf_persistent (e : GoInterface) : Persistent (readLeaf (GF := GF) e) := by
  unfold readLeaf; infer_instance

variable [_root_.Perennial.io.Assumptions]

omit [_root_.Perennial.io.Assumptions] in
private theorem leaf_err (e : GoInterface) :
    readLeaf (GF := GF) e ⊢ readErr readLeaf e := by
  iintro #He
  unfold readErr io.errAt
  isplitr
  · iright; imodintro; iexact He
  iunfold readLeaf at He
  icases He with ⟨%x, %m, %he, -⟩
  subst e
  ipureintro
  intro i t hi _
  cases hi
  exact ⟨x, rfl⟩

theorem defaults_leaf :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢ defaults http.errStrOk readLeaf := by
  iintro #Hinit
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hinit
  icases Hi with ⟨-, -, -, -, #Heof, -, -, -, -, #Hcp, -⟩
  iunfold _root_.Perennial.errors.newVar at Heof Hcp
  icases Heof with ⟨%x, #Hg, -, #Hm⟩
  icases Hcp with ⟨%y, #Hg', -, #Hm'⟩
  unfold defaults
  isplitr
  · iexists _
    iframe Hg'
    isplitr
    · imodintro
      unfold writeErr
      isplitr
      · ipureintro; simp [interface.mkOk]
      isplitr
      · simp only [fmtErrorOkOrNil, interface.mkOk]
        iapply EtcdGrove.errorString_fmtErrorOk y _ $$ Hm'
      iapply http.errorString_errStrOk y _ $$ Hm'
    iapply leaf_err
    iunfold readLeaf
    iexists y, go!"io: read/write on closed pipe"
    iframe Hm'
    ipureintro; rfl
  iexists _
  iframe Hg
  iapply leaf_err
  iunfold readLeaf
  iexists x, go!"EOF"
  iframe Hm
  ipureintro; rfl

/-- A partial final buffer can replace EOF by ErrUnexpectedEOF. The
replacement also has a fixed message and no custom matching method. -/
theorem readFull_leaf (eof ueof : GoInterface) (r ys : List w8) (n : Nat) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ globalAddr ErrUnexpectedEOF ↦□ ueof ∗
      io.readFullRes (fun _ => readLeaf) eof ueof r ys n err ⊢
      ⌜err = interface.nil⌝ ∨ readLeaf (GF := GF) err := by
  iintro ⟨#Hinit, #Hu, #Hr⟩
  iunfold io.readFullRes at Hr
  icases Hr with (%h | ⟨%e, %h, #He⟩)
  · ileft; ipureintro; exact h.2
  iright
  by_cases hs : e = eof ∧ ys ≠ []
  · rw [h.2.2.1 hs]
    ihave #Hi := _root_.Perennial.io.isInit_access $$ Hinit
    icases Hi with ⟨-, -, -, -, -, #Hue, -⟩
    iunfold _root_.Perennial.errors.newVar at Hue
    icases Hue with ⟨%x, #Hg, -, #Hm⟩
    icombine Hu Hg gives %he
    iunfold readLeaf
    iexists x, go!"unexpected EOF"
    iframe Hm
    ipureintro; exact he
  · rw [h.2.2.2 hs]
    iexact He

end Perennial.EtcdGrove.io.PipeExact
