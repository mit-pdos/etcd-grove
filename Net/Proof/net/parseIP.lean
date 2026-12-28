/- The proof of `Net/Spec/net/parseIP.lean`: `ParseAddr` and two methods of its result. -/
module

public import Net.Spec.net.parseIP
public import Spec.net.netip.ParseAddr
public import Spec.net.netip.Addr__Zone
public import Spec.net.netip.Addr__As16

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem parseIP.wp_proof
    (wp_ParseAddr : net.netip.ParseAddr.spec (GF := GF) (hG := hG))
    (wp_Zone : net.netip.Addr.Zone.spec (GF := GF) (hG := hG))
    (wp_As16 : net.netip.Addr.As16.spec (GF := GF) (hG := hG)) : parseIP.spec (GF := GF) (hG := hG) := by
  intro s hs
  wp_start as -
  wp_auto
  wp_apply wp_ParseAddr s hs as %a %b ⟨#Ha, %hb⟩
  try wp_auto
  ihave #Hv := net.netip.isAddr4_isV4 b a $$ Ha
  wp_apply wp_Zone a $$ [$Hv]
  try wp_auto
  wp_apply wp_As16 b a $$ [$Ha]
  try wp_auto
  iapply HΦ
  ipureintro; exact hb

end proof

end net
end Perennial
