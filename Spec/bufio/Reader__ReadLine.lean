/-
`(*bufio.Reader).ReadLine()` (Go 1.27.3 `bufio.go`) over a reader by Perennial's `io.Reader` contract: the next bytes of
the stream without the end of the line, as a piece `line` of the reader's buffer, which the reader takes back.
* A whole line `l`: what was read is `l` and `"\n"` or `"\r\n"` (`bufio.lineOf`; one `"\r"` before the `"\n"` is dropped).
* `isPrefix`: the line is longer than the buffer; `l` is what was read.
* The stream ended in the line, by any error: `l`, not empty, is what was read, with **no indication** (`nil`, not
  `isPrefix`), a last `"\r"` kept.
* Nothing was read: an error, the underlying reader's or `io.ErrNoProgress` (`bufio.errE E`).
cmux's `HTTP1`, 2026-12-25.
-/
module

public import Proof.bufio.Own

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The bytes `raw` are the line `l` and its end: `l` has no `"\n"`, and does not end in `"\r"` if the end is `"\n"`. -/
def bufio.lineOf (raw l : List w8) : Prop :=
  W8 10 ∉ l ∧ (raw = l ++ [W8 13, W8 10] ∨ raw = l ++ [W8 10] ∧ l.getLast? ≠ some (W8 13))

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.bufio.Assumptions]

/-- See the file header. -/
abbrev bufio.Reader.ReadLine.spec : Prop :=
  ∀ (br : Loc) (ri : GoInterfaceOk) (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (R : List w8),
  {{ bufio.ownBufReader br ri Pre S E R }}
    (App (Val (br @!! go.GoType.PointerType _root_.Perennial.bufio.Reader.ty @!! go!"ReadLine")) (Val #()))
  {{ (line : GoSlice) (isPrefix : Bool) (err : GoInterface), RET (PairV (PairV #line #isPrefix) #err);
      ∃ raw l : List w8, line ↦* l ∗ (line ↦* l -∗ bufio.ownBufReader br ri Pre S E (R ++ raw)) ∗
      (⌜err = interface.nil ∧ isPrefix = false ∧ bufio.lineOf raw l⌝ ∨
       ⌜err = interface.nil ∧ raw = l ∧ W8 10 ∉ l ∧ (isPrefix = false → l ≠ [])⌝ ∨
       ⌜err ≠ interface.nil ∧ isPrefix = false ∧ raw = [] ∧ l = []⌝ ∗ □ bufio.errE E R err) }}

end spec

end EtcdGrove
end Perennial
