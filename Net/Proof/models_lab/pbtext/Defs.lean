/-
The ownership of a `pbtext.Encoder` (`ownEncoderN`, `ownEncoder`): the struct and its output buffer with the buffer's
capacity, and a bound on the output's length. Not what it wrote: the callers of a generated `String()` only log the
string, or join it with others (`strings.Join` panics when the length overflows, hence the bound).
-/
module

public import Net.Proof.models_lab.pbtext.Base
public import Net.Proof.models_lab.pbcodec.ReadDefs
public import Perennial.Proof.internal.strconv.FormatBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.pbtext

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An `*Encoder` in use**, its output at most `n` bytes: the struct, and its output owned with its capacity. -/
def ownEncoderN (e : Loc) (n : Nat) : IProp GF :=
  iprop(∃ (enc : models_lab.pbtext.Encoder) (bs : List w8),
    e ↦ enc ∗ enc.out' ↦* bs ∗ ownSliceCap w8 enc.out' (DFrac.own 1) ∗ ⌜bs.length ≤ n⌝)

theorem ownEncoderN_mono (e : Loc) {n m : Nat} (h : n ≤ m) : ownEncoderN (GF := GF) e n ⊢ ownEncoderN e m := by
  unfold ownEncoderN
  iintro ⟨%enc, %bs, He, Hbs, Hcap, %Hn⟩
  iexists enc, bs
  iframe
  ipureintro; omega

/-- **An `*Encoder` in use**, its output of any length. -/
def ownEncoder (e : Loc) : IProp GF := iprop(∃ n, ownEncoderN e n)

theorem ownEncoder_intro (e : Loc) (n : Nat) : ownEncoderN (GF := GF) e n ⊢ ownEncoder e := by
  unfold ownEncoder
  iintro H
  iexists n
  iexact H

end def_

/-! ## Lengths of formatted numbers -/

theorem fmtInt10_length_le (n : w64) : (_root_.Perennial.internal.strconv.fmtInt n (W64 10)).length ≤ 21 := by
  unfold _root_.Perennial.internal.strconv.fmtInt
  split
  · have := _root_.Perennial.internal.strconv.fmtUint10_length_le (-n); simp only [List.length_cons]; omega
  · have := _root_.Perennial.internal.strconv.fmtUint10_length_le n; omega

theorem fmtUint16_length_le (n : w64) : (_root_.Perennial.internal.strconv.fmtUint n (W64 16)).length ≤ 16 := by
  unfold _root_.Perennial.internal.strconv.fmtUint
  rw [dite_eq_left (by decide)]
  simp only [List.length_map]
  exact _root_.Perennial.internal.strconv.baseDigits_length_le_pow _ _ 15 n.toNat (by have := n.isLt; simp at this ⊢; omega)

end models_lab.pbtext
end Perennial
