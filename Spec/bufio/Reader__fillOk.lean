/-
`(*bufio.Reader).fill()` (Go 1.27.3 `bufio.go`) over a reader by Perennial's `io.Reader` contract, with the bytes `pend`
buffered (fewer than the buffer holds: Go panics otherwise) and no pending error: it slides them to the front and reads
once more after them, until the underlying reader returns a byte or an error (or `io.ErrNoProgress` after 100 empty
reads), which is left pending. What `ReadSlice` calls. (`bufio.Reader.fill.spec`: on an empty buffer, over a reader that
makes progress.) cmux's `HTTP1`, 2026-12-25.
-/
module

public import Proof.bufio.Own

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

/-- See the file header; `n` is the size of the buffer. -/
abbrev bufio.Reader.fill.specOk : Prop :=
  ∀ (br : Loc) (ri : GoInterfaceOk) (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (R pend : List w8) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.bufio ∗ _root_.Perennial.io.readerOk ri Pre S E ∗ S (R ++ pend) ∗
      bufio.readerRep br ri Pre S (bufio.errE E) (· = n) R pend interface.nil ∗ ⌜pend.length < n⌝ }}
    (App (Val (br @!! go.GoType.PointerType _root_.Perennial.bufio.Reader.ty @!! go!"fill")) (Val #()))
  {{ RET #(); ∃ (more : List w8) (perr : GoInterface), ⌜more ≠ [] ∨ perr ≠ interface.nil⌝ ∗
      S (R ++ (pend ++ more)) ∗ bufio.readerRep br ri Pre S (bufio.errE E) (· = n) R (pend ++ more) perr }}

end spec

end EtcdGrove
end Perennial
