/- The proof of `Spec/net/netip/Addr__AppendTo.lean`. -/
module
public import Spec.net.netip.Addr__AppendTo
public import Spec.net.netip.Addr__appendTo4

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem Addr.AppendTo.wp_proof
    (wp_appendTo4 : Addr.appendTo4.spec (GF := GF) (hG := hG)) : Addr.AppendTo.spec (GF := GF) (hG := hG) := by
  intro b a sl bs
  wp_start as ⟨#Ha, Hs, Hcap⟩
  ihave %hlo := isAddr4_lo b a $$ Ha
  unfold isAddr4
  icases Ha with ⟨%p, #Hz4, #Hp, %ha⟩
  ihave #Hi := netipInit_access $$ Hpkg
  unfold netipInit
  icases Hi with ⟨#Hz0, -⟩
  unfold unique.handleOf
  ihave %hp := typedPointsto_not_null p _ _ $$ Hp
  subst ha
  wp_auto
  rw [decide_eq_false hp]
  wp_auto
  try rw [decide_eq_true (rfl : p = p)]
  try wp_auto
  wp_apply wp_appendTo4 b _ sl bs hlo $$ [$Hs $Hcap] as %sl' ⟨Hs, Hcap⟩
  try wp_auto
  iapply HΦ
  iframe

end net.netip
end Perennial
