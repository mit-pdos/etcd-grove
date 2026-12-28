/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/Get.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Get
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.TODO

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

theorem traceutil.Get.wp_proof
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG)) :
    traceutil.Get.spec (GF := GF) (hG := hG) := by
  intro ctx o
  wp_start as #Hctx
  wp_auto
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold traceutil.ctxTraceIs at Hctx
  wp_apply _root_.Perennial.context.ctxValue_Value ctx traceutil.traceKeyVal (traceutil.traceValIs · o) $$ [] as %v %Hv
  · iframe #
  cases o with
  | some t =>
    obtain ⟨Htn, rfl⟩ := Hv
    wp_auto
    rw [decide_eq_false Htn]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact ⟨Htn, rfl⟩
  | none =>
    rcases Hv with rfl | ⟨ii, rfl, Hii⟩
    · wp_auto
      wp_apply hTODO as %t ⟨%Htn, Ht⟩
      iapply HΦ
      iframe
      ipureintro; exact Htn
    · wp_auto
      by_cases hty : ii.ty = go.GoType.PointerType traceutil.Trace.ty
      · have hv : ii.v = #(null : Loc) := by
          rcases Hii with h | h
          · exact absurd hty h
          · exact h
        simp only [hty, hv, ↓reduceIte, decide_true]
        wp_auto
        wp_apply hTODO as %t ⟨%Htn, Ht⟩
        iapply HΦ
        iframe
        ipureintro; exact Htn
      · simp only [hty, ↓reduceIte, decide_false]
        wp_auto
        wp_apply hTODO as %t ⟨%Htn, Ht⟩
        iapply HΦ
        iframe
        ipureintro; exact Htn

end proof

end EtcdGrove
end Perennial
