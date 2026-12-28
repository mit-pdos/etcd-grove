/-
Proof of `Spec/fmt/SprintfLen.lean`: Perennial's `fmt.Sprintf.wp_proof`, with the length of the printer's buffer
(`p.buf`, one `[]byte` it owns, whose cells are at distinct addresses below `maxAddr`) read off before the conversion
to a string. Lean-first.
-/
module

public import Spec.fmt.SprintfLen
public import Perennial.Proof.fmt.Results
public import Perennial.Golang.Theory.SliceBounds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace fmt

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A fully owned slice of bytes has fewer than `maxAddr` elements. -/
theorem ownSlice_bytes_length_lt_maxAddr (s : GoSlice) (bs : List w8) :
    (s ↦* bs : IProp GF) ⊢ ⌜(bs.length : Int) < maxAddr⌝ :=
  ownSlice_length_lt_maxAddr_of_cells (fun l v => typedPointsto_split l v _) s bs

variable [fmt_sem : fmt.Assumptions]

theorem Sprintf.wp_proofLen [HasExt reflectExt] : EtcdGrove.fmt.SprintfLen.spec (GF := GF) (hG := hG) := by
  intro format ps args_sl xs args dq hf hfits
  wp_start as ⟨Hsl, Hargs⟩
  wp_auto
  wp_apply fmt.wp_newPrinter as %p Hp
  wp_apply fmt.pp.wp_doPrintf p [] format ps args_sl xs args dq hf hfits $$ [Hp Hsl Hargs]
    as ⟨%out, %hout, Hp, Hsl, Hargs⟩
  · iframe
  unfold fmt.isPrinterAny fmt.isPrinter fmt.isPrinterA fmt.bufferOwn
  icases Hp with ⟨%hnn, %F, %wid, %prec, %x', ⟨%sl, Hb, Hbs, Hcap⟩, Hrest⟩
  wp_auto
  ihave %hlen := ownSlice_bytes_length_lt_maxAddr sl ([] ++ out) $$ Hbs
  wp_apply wp_bytes_to_string sl ([] ++ out) (DFrac.own 1) $$ Hbs as Hbs
  wp_apply fmt.pp.wp_free p ([] ++ out) $$ [Hb Hbs Hcap Hrest]
  · iframe
    unfold fmt.isPrinterAny fmt.isPrinter fmt.isPrinterA fmt.bufferOwn
    isplitr
    · ipureintro; exact hnn
    iexists F, wid, prec, x'
    iframe
  iapply HΦ
  iframe
  ipureintro
  exact ⟨by simpa using hout, by simpa using hlen⟩

end

end fmt

namespace EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

theorem fmt.SprintfLen.wp_proof [HasExt reflectExt] : fmt.SprintfLen.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.fmt.Sprintf.wp_proofLen

end proof

end EtcdGrove
end Perennial
