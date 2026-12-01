/-
The proof of `fmt.Appendln`, over Perennial's results for the printer (`fmt.wp_newPrinter`,
`fmt.wp_pp_doPrintln`, `fmt.pp.wp_free`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.fmt.Appendln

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

theorem fmt.Appendln.wp_proof : fmt.Appendln.spec (GF := GF) (hG := hG) :=
    fun b bs args_sl xs dq R => by
  wp_start as ⟨Hb, Hcap, Hsl, Hok, HR⟩
  wp_auto
  wp_apply _root_.Perennial.fmt.wp_newPrinter as %p Hp
  wp_apply (_root_.Perennial.fmt.wp_pp_doPrintln _root_.Perennial.fmt.buffer.wp_writeString
      _root_.Perennial.internal.gomodel.wp_Choose _root_.Perennial.internal.gomodel.wp_ChooseUint64
      p [] args_sl xs dq R) $$ [$Hp $Hsl $Hok $HR] as ⟨%out, Hp, Hsl, HR⟩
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

end proof

end EtcdGrove
end Perennial
