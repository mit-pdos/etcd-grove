/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.rangeSortOrder

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.txn
  go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

theorem txn.rangeSortOrder.wp_proof : txn.rangeSortOrder.spec (GF := GF) (hG := hG) := by
  intro r o
  wp_start as #Hr
  ihave #Hr2 := Hr
  iunfold txn.rangeRequestIs at Hr2
  icases Hr2 with ⟨%Hnn, %ksl, %esl, %k, %e, %rev, %limit, %order, %target, %ser, %ko, %co, %minM, %maxM, %minC, %maxC, #Hk, #Hks, #He, #Hes, #Hlim, #Hrev, #Hord, #Htgt, #Hser, #Hko, #Hco, #HminM, #HmaxM, #HminC, #HmaxC, %Ho, -⟩
  have ht : o.sortTarget = W64 (sint.Z target) := by subst Ho; rfl
  have ho : o.sortOrder = W64 (sint.Z order) := by subst Ho; rfl
  rw [txn.rangeSortOrderOf_w32 o target order ht ho]
  wp_auto
  wp_if_destruct
  · simp only [ne_eq, not_true_eq_false, _root_.false_and, ↓reduceIte]
    iapply HΦ; itrivial
  · wp_if_destruct
    · simp only [ne_eq, Hif, not_false_eq_true, _root_.and_self, ↓reduceIte]
      iapply HΦ; itrivial
    · simp only [Hif, _root_.and_false, ↓reduceIte]
      iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
