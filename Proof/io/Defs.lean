/-
**`io.Pipe`'s writer end** (names only in Perennial; D22 S-h, 2026-10-20; `notes/decisions.md`,
"D22 S-h carried out"): the vocabulary of the pipe's trust-boundary specs
(`Spec/io/Pipe.lean`, `Spec/io/PipeWriter__CloseWithError.lean`). Lean-first (no Rocq
counterpart).

* `pipeW pw Φ E T c bs` (opaque, exclusive): the right to write to, and to close, the writer end `pw`
  of a pipe whose reader's complete streams are promised to satisfy `Φ` and whose reader's errors
  are promised to satisfy `E` (#94 pinE, 2026-12-16: the pipe's creator chooses `E`; `CloseWithError`
  takes `E` of a non-nil error it closes with), the bytes `bs` written so far, `c` whether a `Write`
  has returned. It is the client predicate of the writer's contract
  (`backend.writerOk`, whose `Write` appends to `bs`); `CloseWithError(err)` takes it, with `Φ bs`
  if `err` is nil: the reader's complete stream is then `bs` (`io.Pipe` hands its bytes over
  unbuffered, in order, and its reader returns `io.EOF` only after the writer's close with a nil
  error). The reader's half is `backend.readerStreams` (`InvSnapshot.lean`).
* `T`, the pipe's **hand-over**: `io.Pipe` gives the reader's `readerStreams` only for `T` (a
  wand), and `CloseWithError` gives `T` back to the writer once a `Write` has returned (`c`):
  a pipe's `Write` returns only after its reader read or closed, which needs `readerStreams`. The
  sender passes its half of the backend snapshot this way (`T`: its share, after it read the
  snapshot's `Size`), so that the writer's goroutine closes the whole snapshot (`createMergedSnapshotMessage`,
  `newSnapshotReaderCloser`): the order Go gets from the pipe's blocking `Write`.
* `rcCloseOk r` (persistent; sweep repairs 1, S1): `r`'s `Close` returns, `nil` (F2b-1, 2026-12-05: `(*PipeReader).Close`
  is `CloseWithError(nil)`, which returns `nil`, Go `io/pipe.go`). The pipe's reader has it
  with its `readerStreams`, for `T`; `snap.NewMessage` takes it of its reader.
* `rcCloseWithErrOk r R` (persistent; #94 pinP, coordinator-E 7760013850): `r`'s `CloseWithError(e)`
  returns nil, for every `e` the pipe's creator admits (`R e`): the reader end's other close. The
  pipe's reader has it beside `rcCloseOk`, for `T`.
* `pipeWriteErr R err` (#94 pinP, E 7760013850): what a pipe's `Write` returns as a non-nil error:
  the value of `io.ErrClosedPipe`, or an error `e ≠ nil` the reader end was closed with
  (`CloseWithError(e)`, so `R e`). `writerOkErr w Wr E` is `io.writerOk` without its `fmt` clause
  (the pipe's `Write` makes no claim of its error's methods: the reader's close error has whatever
  type the reader passed); `pipeWriteErr_ok` gives back `io.writerOk`'s clauses when the reader end is
  closed only by `Close` (`R` empty).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.errors.ErrStr
public import Proof.errors.ErrorStringOk
public import Perennial.Proof.io

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace io

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The writer end `pw` of a pipe promised to `Φ`, its reader's errors to `E`, with the hand-over
`T`, at the bytes `bs` written, `c` whether a `Write` has returned** (opaque, exclusive; see the file
header). -/
opaque pipeW (pw : Loc) (Φ : List w8 → Prop) (E : GoInterface → IProp GF) (T : IProp GF) (c : Bool)
  (bs : List w8) : IProp GF

/-- **The `io.Closer` `r`'s `Close` returns** (persistent; sweep repairs 1, S1, 2026-11-08,
`notes/axiom-review/snap-stream.md`): `r` is a non-nil interface whose `Close()` returns (some
error), from any goroutine, any number of times, concurrently with a `Read`. `io.Pipe`'s reader
has it only with its `readerStreams`, once the pipe's hand-over `T` is given up (`Spec/io/Pipe.lean`):
closing the reader end lets the writer's `Write` return, which hands `T` to the writer. What
`snap.NewMessage` takes of its reader (the message's `CloseWithError` and its wrapper's `Close`
close it). -/
def rcCloseOk (r : GoInterface) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜r = GoInterface.ok ri⌝ ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ }})

instance rcCloseOk_persistent (r : GoInterface) : Persistent (rcCloseOk (GF := GF) r) := by
  unfold rcCloseOk; infer_instance

/-- **The `io.PipeReader`-like `r`'s `CloseWithError(e)` returns nil, for `R e`** (persistent; #94
pinP, coordinator-E 7760013850): `r` is a non-nil interface whose `CloseWithError(e)` returns `nil`
(Go `io/pipe.go:148-150`, `closeRead`, `:67-74`: the error stored once, `done` closed under a
`sync.Once`, `return nil`), from any goroutine, any number of times, for any `e` with `R e`: the
errors the pipe's creator lets its reader end be closed with, which a `Write` may then return
(`pipeWriteErr`). -/
def rcCloseWithErrOk (r : GoInterface) (R : GoInterface → Prop) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜r = GoInterface.ok ri⌝ ∗
    □ ∀ e : GoInterface, {{ ⌜R e⌝ }}
      (App (Val #(methods ri.ty go!"CloseWithError" ri.v)) (Val #e))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ }})

instance rcCloseWithErrOk_persistent (r : GoInterface) (R : GoInterface → Prop) :
    Persistent (rcCloseWithErrOk (GF := GF) r R) := by
  unfold rcCloseWithErrOk; infer_instance

/-- **A non-nil error a pipe's `Write` returns** (#94 pinP, coordinator-E 7760013850; see the file
header): Go's `pipe.write` returns `p.writeCloseError()` on every error path (`io/pipe.go:79, 92`),
which is the reader's close error `rerr` if the writer has not closed and `rerr ≠ nil`, else
`ErrClosedPipe` (`:117-122`); `rerr` is what the reader end's first `CloseWithError(e)` stored, with
a nil `e` (`Close`, `:139-141`) stored as `ErrClosedPipe` (`:67-71`). So: the value of the variable
`io.ErrClosedPipe` (which Go never writes after its initializer, `:36`), or an `e ≠ nil` the reader
end was closed with, whose type is whatever the reader passed (`R e`, `rcCloseWithErrOk`). -/
def pipeWriteErr (R : GoInterface → Prop) (err : GoInterface) : IProp GF :=
  iprop(globalAddr _root_.Perennial.io.ErrClosedPipe ↦□ err ∨ ⌜err ≠ GoInterface.nil ∧ R err⌝)

/-- **The `io.Writer` `w`'s contract, its errors `E`** (persistent; #94 pinP): `io.writerOk w Wr E`
without its clause `fmtErrorOkOrNil err` (no claim of the error's methods). -/
def writerOkErr (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ (p : GoSlice) (dq : DFrac) (chunk bs : List w8) (c : Bool),
    {{ p ↦*{dq} chunk ∗ Wr c bs }}
      (App (Val #(methods w.ty go!"Write" w.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ k : Nat, p ↦*{dq} chunk ∗ Wr true (bs ++ chunk.take k) ∗
          ⌜sint.Z n = k ∧ k ≤ chunk.length ∧ (err = GoInterface.nil → k = chunk.length)⌝ ∗
          (⌜err = GoInterface.nil⌝ ∨ E err) }})

instance writerOkErr_persistent (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF) : Persistent (writerOkErr w Wr E) := by
  unfold writerOkErr; infer_instance

/-- **`writerOkErr` is `io.writerOk`** when each `E`-error is `fmtErrorOk` and an `E'`-error. -/
theorem writerOkErr_writerOk (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E E' : GoInterface → IProp GF) :
    writerOkErr w Wr E ∗ □ (∀ e, E e -∗ fmtErrorOk e ∗ E' e) ⊢ io.writerOk w Wr E' := by
  iintro ⟨#Hw, #HE⟩
  unfold writerOkErr io.writerOk
  iintro !> %p %dq %chunk %bs %c
  iintro %Φ !> Hpre HΦ
  iapply Hw $$ Hpre
  inext
  iintro %n %err ⟨%k, Hp, HWr, %Hk, Herr⟩
  iapply HΦ
  iexists k
  iframe Hp HWr
  isplitr
  · ipureintro; exact Hk
  icases Herr with (%Hnil | HEe)
  · subst Hnil
    isplitr
    · simp only [fmtErrorOkOrNil]; itrivial
    · ileft; ipureintro; rfl
  · icases HE $$ HEe with ⟨Hf, HE'⟩
    isplitl [Hf]
    · cases err with
      | nil => simp only [fmtErrorOkOrNil]; itrivial
      | ok ii => simp only [fmtErrorOkOrNil]; iexact Hf
    · iright; iexact HE'

/-- **A pipe whose reader end is closed only by `Close`** (`R` empty): every `Write` error is the
`*errorString` `io.ErrClosedPipe` holds (`io`'s package fact, `errors.newVar`), so `fmtErrorOk` and
`http.errStrOk`. -/
theorem pipeWriteErr_ok [_root_.Perennial.io.Assumptions] [_root_.Perennial.errors.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢
      □ ∀ e, pipeWriteErr (fun _ => False) e -∗ fmtErrorOk e ∗ http.errStrOk e := by
  iintro #Hinit
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hinit
  iclear Hinit
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, #HCP, -⟩
  iunfold _root_.Perennial.errors.newVar at HCP
  icases HCP with ⟨%x, #Hg, -, #HM⟩
  iintro !> %e He
  unfold pipeWriteErr
  icases He with (#He | %He)
  · icombine Hg He gives %Heq
    subst Heq
    isplitl
    · iapply EtcdGrove.errorString_fmtErrorOk x _ $$ HM
    · iapply http.errorString_errStrOk x _ $$ HM
  · exact He.2.elim

/-- **The pipe's own reader errors are `http.errStrOk`** (#94 pinE, 2026-12-16): the values of
`io.EOF` and `io.ErrClosedPipe` (`errors.New` errors, `io`'s package facts), what a pipe's reader
returns of its own (`io/pipe.go:99-101, 108-114`), so `http.errStrOk` meets `io.Pipe`'s premises. -/
theorem pipeOwnErrs_errStrOk [_root_.Perennial.io.Assumptions] [_root_.Perennial.errors.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢
      □ (∀ e, globalAddr _root_.Perennial.io.EOF ↦□ e -∗ http.errStrOk e) ∗
      □ (∀ e, globalAddr _root_.Perennial.io.ErrClosedPipe ↦□ e -∗ http.errStrOk e) := by
  iintro #Hinit
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hinit
  iclear Hinit
  icases Hi with ⟨-, -, -, -, #HEOF, -, -, -, -, #HCP, -⟩
  iunfold _root_.Perennial.errors.newVar at HEOF HCP
  icases HEOF with ⟨%x, #Hg, -, #HM⟩
  icases HCP with ⟨%y, #Hg', -, #HM'⟩
  isplitl
  · iintro !> %e #He
    icombine Hg He gives %Heq
    subst Heq
    iapply http.errorString_errStrOk x _ $$ HM
  · iintro !> %e #He
    icombine Hg' He gives %Heq
    subst Heq
    iapply http.errorString_errStrOk y _ $$ HM'

end defs

end io
end EtcdGrove
end Perennial
