/-
The proof of `fmt.Appendf`, over Perennial's results for the real printer (`fmt.wp_newPrinter`,
`fmt.pp.wp_doPrintf`, `fmt.pp.wp_free`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.fmt.Appendf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

theorem fmt.Appendf.wp_proof : fmt.Appendf.spec (GF := GF) (hG := hG) :=
    fun b bs format ps args_sl xs args dq hf hfits => by
  wp_start as ⟨Hb, Hcap, Hsl, Hargs⟩
  wp_auto
  wp_apply _root_.Perennial.fmt.wp_newPrinter as %p Hp
  wp_apply _root_.Perennial.fmt.pp.wp_doPrintf p [] format ps args_sl xs args dq hf hfits
      $$ [Hp Hsl Hargs] as ⟨%out, %hout, Hp, Hsl, Hargs⟩
  · iframe
  unfold _root_.Perennial.fmt.isPrinterAny _root_.Perennial.fmt.isPrinter
    _root_.Perennial.fmt.isPrinterA _root_.Perennial.fmt.bufferOwn
  icases Hp with ⟨%hnn, %F, %wid, %prec, %x', ⟨%sl, Hpb, Hbs, Hpcap⟩, Hrest⟩
  try wp_auto
  wp_apply wp_slice_append (V := w8) b bs sl ([] ++ out) (DFrac.own 1) $$ [Hb Hcap Hbs]
    as %b' ⟨Hb', Hcap', Hbs⟩
  · iframe
  try wp_auto
  wp_apply _root_.Perennial.fmt.pp.wp_free p ([] ++ out) $$ [Hpb Hbs Hpcap Hrest]
  · iframe
    unfold _root_.Perennial.fmt.isPrinterAny _root_.Perennial.fmt.isPrinter
      _root_.Perennial.fmt.isPrinterA _root_.Perennial.fmt.bufferOwn
    isplitr
    · ipureintro; exact hnn
    iexists F, wid, prec, x'
    iframe
  try wp_auto
  iapply HΦ
  iexists ([] ++ out)
  iframe
  ipureintro; simpa using hout

end proof

end EtcdGrove
end Perennial
