/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.rangeLimit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.IsDefaultOrdering
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.HasRevisionFilters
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

theorem txn.rangeLimit.wp_proof
    (hIsDef : txn.IsDefaultOrdering.spec (GF := GF) (hG := hG))
    (hHas : txn.HasRevisionFilters.spec (GF := GF) (hG := hG))
    (hSO : txn.rangeSortOrder.spec (GF := GF) (hG := hG)) :
    txn.rangeLimit.spec (GF := GF) (hG := hG) := by
  intro r dq o
  wp_start as Hr
  iunfold txn.rangeRequestAt at Hr
  icases Hr with ⟨%Hnn, %ksl, %esl, %k, %e, %rev, %limit, %order, %target, %ser, %ko, %co, %minM, %maxM, %minC, %maxC, Hk, #Hks, #He, #Hes, Hlim, Hrev, #Hord, #Htgt, #Hser, #Hko, #Hco, #HminM, #HmaxM, #HminC, #HmaxC, %Ho, %Hkb, %Hend⟩
  wp_auto
  -- `Limit` read: put the request back together
  ihave Hr : txn.rangeRequestAt r dq o $$ [Hk Hlim Hrev]
  · iunfold txn.rangeRequestAt
    isplitr
    · ipureintro; exact Hnn
    iexists ksl, esl, k, e, rev, limit, order, target, ser, ko, co, minM, maxM, minC, maxC
    iframe Hk Hlim Hrev
    iframe #
    ipureintro; exact ⟨Ho, Hkb, Hend⟩
  wp_apply (hSO r dq o) $$ [$Hr] as Hr
  wp_apply hIsDef
  have hso := txn.rangeSortOrderOf_sext o target order (by subst Ho; rfl) (by subst Ho; rfl)
  have hdef : txn.isDefaultOrd o.sortTarget (txn.rangeSortOrderOf o) =
      decide (W32 (sint.Z (txn.rangeSortOrderOf o)) = W32 0 ∨
        (target = W32 0 ∧ W32 (sint.Z (txn.rangeSortOrderOf o)) = W32 1)) := by
    have hback : ∀ so : w32, W32 (sint.Z (W64 (sint.Z so))) = so := fun so => by word
    have ht : o.sortTarget = W64 (sint.Z target) := by subst Ho; rfl
    rw [hso, hback, ht]; exact txn.isDefaultOrd_sext target _
  have hlimo : o.base.limit = limit := by subst Ho; rfl
  wp_if_destruct
  · rename_i Hdef
    wp_apply (hHas r dq o) $$ [$Hr] as Hr
    cases hh : txn.hasRevFilters o
    · wp_auto
      wp_if_destruct <;> (try wp_auto) <;> (try wp_if_destruct) <;> (try wp_auto)
      all_goals
        ihave H := HΦ $$ [Hr]
        · iexact Hr
        iExactEq H
        congr 2
        unfold txn.rangeLimitOf
        simp only [hdef, hlimo, hh]
        split <;> simp_all <;> word
    · wp_auto
      ihave H := HΦ $$ [Hr]
      · iexact Hr
      iExactEq H
      congr 2
      unfold txn.rangeLimitOf
      simp only [hh, _root_.or_true, ↓reduceIte]
      rfl
  · ihave H := HΦ $$ [Hr]
    · iexact Hr
    iExactEq H
    congr 2
    unfold txn.rangeLimitOf
    simp only [hdef, Hif, decide_false, _root_.true_or, ↓reduceIte]
    rfl

end proof

end EtcdGrove
end Perennial
