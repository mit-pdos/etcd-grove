/-
**A `*bufio.Reader` that has lent a piece of its buffer** (cmux's `HTTP1`, 2026-12-25): `ReadSlice` returns the bytes it
read as a slice of the reader's own buffer, valid until the reader's next read. `bufio.ownBufReaderLent br ri Pre S E R l
line`: `br` (`bufio.ownBufReader`, `Proof/bufio/Own.lean`) has returned `R ++ l`, and `line`, held here, is the piece of
its buffer that holds `l`. Giving `line` back gives the reader (`bufio.ownBufReaderLent_line`).
-/
module

public import Proof.bufio.Own

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
def bufio.ownBufReaderLent (br : Loc) (ri : GoInterfaceOk) (Pre : List w8 → Nat → Prop)
    (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF) (R l : List w8) (line : GoSlice) :
    IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.bufio ∗ _root_.Perennial.io.readerOk ri Pre S E ∗
    ∃ (buf : GoSlice) (r w lb lrs : w64) (perr : GoInterface) (pre pend post : List w8),
      S (R ++ l ++ pend) ∗
      br ↦ _root_.Perennial.bufio.Reader.mk buf (interface.ok ri) r w perr lb lrs ∗
      line ↦* l ∗ (line ↦* l -∗ buf ↦* (pre ++ l ++ pend ++ post)) ∗
      ⌜sint.Z r = pre.length + l.length ∧ sint.Z w = pre.length + l.length + pend.length ∧
        0 < (pre ++ l ++ pend ++ post).length ∧ _root_.Perennial.io.ptrTyped perr⌝ ∗
      bufio.preUpTo S Pre (pre ++ l ++ pend ++ post).length ∗
      _root_.Perennial.io.errAt (bufio.errE E) (R ++ l ++ pend) perr)

/-- The line, and the reader once it is given back. -/
theorem bufio.ownBufReaderLent_line (br : Loc) (ri : GoInterfaceOk) (Pre : List w8 → Nat → Prop)
    (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF) (R l : List w8) (line : GoSlice) :
    bufio.ownBufReaderLent br ri Pre S E R l line ⊢
      line ↦* l ∗ (line ↦* l -∗ bufio.ownBufReader br ri Pre S E (R ++ l)) := by
  unfold bufio.ownBufReaderLent
  iintro ⟨#Hpkg, #Hrd, %buf, %r, %w, %lb, %lrs, %perr, %pre, %pend, %post, HS, Hb, Hl, Hback, %h, #Hpu, #Herr⟩
  iframe Hl
  iintro Hl
  ihave Hbuf := Hback $$ Hl
  unfold bufio.ownBufReader bufio.ownBufReaderE bufio.readerRep
  iframe Hpkg Hrd
  iexists pend, perr
  iframe HS
  iexists buf, r, w, lb, lrs, pre ++ l, post
  iframe Hb Hbuf Hpu Herr
  ipureintro
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, h3, trivial, h4⟩ <;> simp only [List.length_append] <;> omega

end defs

end EtcdGrove
end Perennial
