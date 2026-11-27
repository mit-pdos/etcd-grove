/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart; etcd-io/etcd#22616).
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
  have ht0 : (o.sortTarget = W64 0) ↔ target = W32 0 := by
    rw [ht]; exact sext32_eq target 0 (by omega) (by omega)
  have ho0 : (o.sortOrder = W64 0) ↔ order = W32 0 := by
    rw [ho]; exact sext32_eq order 0 (by omega) (by omega)
  wp_auto
  wp_if_destruct <;> (try wp_auto) <;> (try wp_if_destruct) <;> (try wp_auto)
  all_goals
    iapply HΦ
    ipureintro
    unfold txn.srvSortOrder
    simp only [ne_eq, ht0, ho0]
    simp_all

end proof

end EtcdGrove
end Perennial
