/- The proof of `Spec/net/netip/Addr__appendTo4.lean`. -/
module
public import Spec.net.netip.Addr__appendTo4
public import Spec.net.netip.Addr__v4
public import Spec.net.netip.appendDecimal

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem Addr.appendTo4.wp_proof
    (wp_v4 : Addr.v4.spec (GF := GF) (hG := hG))
    (wp_appendDecimal : appendDecimal.spec (GF := GF) (hG := hG)) : Addr.appendTo4.spec (GF := GF) (hG := hG) := by
  intro b a sl bs hlo
  wp_start as ⟨Hs, Hcap⟩
  wp_auto
  wp_apply wp_v4 b a (W8 0) b.b0 hlo rfl
  try wp_auto
  wp_apply wp_appendDecimal sl _ b.b0 $$ [$Hs $Hcap] as %d0 ⟨Hs, Hcap⟩
  try wp_auto
  wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 46]
  isplitr
  · ipureintro; rfl
  iintro %c0 ⟨Hc, -⟩
  wp_auto
  wp_apply wp_slice_append (V := w8) d0 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc] as %e0 ⟨Hs, Hcap, -⟩
  · iframe
  try wp_auto
  wp_apply wp_v4 b a (W8 1) b.b1 hlo rfl
  try wp_auto
  wp_apply wp_appendDecimal e0 _ b.b1 $$ [$Hs $Hcap] as %d1 ⟨Hs, Hcap⟩
  try wp_auto
  wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 46]
  isplitr
  · ipureintro; rfl
  iintro %c1 ⟨Hc, -⟩
  wp_auto
  wp_apply wp_slice_append (V := w8) d1 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc] as %e1 ⟨Hs, Hcap, -⟩
  · iframe
  try wp_auto
  wp_apply wp_v4 b a (W8 2) b.b2 hlo rfl
  try wp_auto
  wp_apply wp_appendDecimal e1 _ b.b2 $$ [$Hs $Hcap] as %d2 ⟨Hs, Hcap⟩
  try wp_auto
  wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 46]
  isplitr
  · ipureintro; rfl
  iintro %c2 ⟨Hc, -⟩
  wp_auto
  wp_apply wp_slice_append (V := w8) d2 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc] as %e2 ⟨Hs, Hcap, -⟩
  · iframe
  try wp_auto
  wp_apply wp_v4 b a (W8 3) b.b3 hlo rfl
  try wp_auto
  wp_apply wp_appendDecimal e2 _ b.b3 $$ [$Hs $Hcap] as %d3 ⟨Hs, Hcap⟩
  try wp_auto
  iapply HΦ
  iframe Hcap
  unfold V4.text
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  iexact Hs

end net.netip
end Perennial
