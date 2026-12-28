/- The proof of `Spec/net/netip/Addr__Zone.lean`. -/
module
public import Spec.net.netip.Addr__Zone

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem Addr.Zone.wp_proof : Addr.Zone.spec (GF := GF) (hG := hG) := by
  intro a
  wp_start as #Ha
  ihave #Hi := netipInit_access $$ Hpkg
  unfold netipInit
  icases Hi with ⟨#Hz0, %p, #Hz4, #Hp⟩
  wp_auto
  by_cases hn : a.z'.value' = null
  · rw [decide_eq_true hn]
    wp_auto
    iapply HΦ
    itrivial
  · rw [decide_eq_false hn]
    wp_auto
    unfold isV4 unique.handleOf
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
    itrivial

end net.netip
end Perennial
