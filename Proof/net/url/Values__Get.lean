/-
The proof of `Values.Get.spec` (`Spec/net/url/Values__Get.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.net.url.Values__Get

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

theorem Values.Get.wp_proof :
    Values.Get.spec (GF := GF) (hG := hG) := by
  intro mp dq m key hk
  wp_start as Hm
  wp_auto
  wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp m key dq) $$ Hm as Hm
  rw [hk]
  simp only [Option.getD_none]
  rw [decide_eq_true (show (zero_val GoSlice).len = W64 0 from rfl)]
  wp_auto
  iapply HΦ
  iframe

end proof

end net.url
end Perennial
