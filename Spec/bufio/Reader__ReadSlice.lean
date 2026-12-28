/-
`(*bufio.Reader).ReadSlice(delim)` (Go 1.27.3 `bufio.go`) over a reader by Perennial's `io.Reader` contract: the next bytes
`l` of the stream, as a piece of the reader's buffer that is lent (`bufio.ownBufReaderLent`), up to and with the first
`delim` and `nil`; or, before any `delim`, all it could get and an error: the underlying reader's or `io.ErrNoProgress`
(`bufio.errE E`), or `ErrBufferFull`. cmux's `HTTP1`, 2026-12-25.
-/
module

public import Proof.bufio.Lent

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.bufio.Assumptions]

/-- See the file header. -/
abbrev bufio.Reader.ReadSlice.spec : Prop :=
  ∀ (br : Loc) (ri : GoInterfaceOk) (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (R : List w8) (delim : w8),
  {{ bufio.ownBufReader br ri Pre S E R }}
    (App (Val (br @!! go.GoType.PointerType _root_.Perennial.bufio.Reader.ty @!! go!"ReadSlice")) (Val #delim))
  {{ (line : GoSlice) (err : GoInterface), RET (PairV #line #err);
      ∃ l : List w8, bufio.ownBufReaderLent br ri Pre S E R l line ∗
      (⌜err = interface.nil ∧ ∃ l0, l = l0 ++ [delim] ∧ delim ∉ l0⌝ ∨
       ⌜err ≠ interface.nil ∧ _root_.Perennial.io.ptrTyped err ∧ delim ∉ l⌝ ∗
        □ (bufio.errE E (R ++ l) err ∨ globalAddr _root_.Perennial.bufio.ErrBufferFull ↦□ err)) }}

end spec

end EtcdGrove
end Perennial
