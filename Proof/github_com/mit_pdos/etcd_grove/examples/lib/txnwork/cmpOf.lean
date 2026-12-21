/-
Lean-first (no Rocq counterpart).

The proof of `cmpOf`: the operator (`resultOp`), then `Compare` of the kind's comparison.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.resultOp
public import Spec.go_etcd_io.etcd.client.v3.Value
public import Spec.go_etcd_io.etcd.client.v3.Version
public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Spec.go_etcd_io.etcd.client.v3.ModRevision
public import Spec.go_etcd_io.etcd.client.v3.LeaseValue
public import Spec.go_etcd_io.etcd.client.v3.Cmp__WithRange
public import Spec.go_etcd_io.etcd.client.v3.Compare

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

set_option hygiene false in
/-- `cmpOf`'s tail: `WithRange(End)` when `End` is set (the comparison so far `c1`, `cmpBaseM c`). -/
local macro "cmpOf_tail" : tactic => `(tactic| (
    (try wp_auto)
    wp_if_destruct <;> first
      | (rw [go_etcd_io.etcd.client.v3.Cmp.TypeAssumptions.ptr_WithRange_unfold.method_unfold]
         (try wp_auto)
         wp_apply hWithRange c1 (cmpBaseM c) c.End' $$ [] as %c2 #Hc2
         · iframe #
         (try wp_auto)
         iapply HΦ
         unfold cmpM
         rw [if_neg (show ¬ c.End' = [] by first | exact Hif | simpa using Hif)]
         iexact Hc2)
      | (iapply HΦ
         unfold cmpM
         rw [if_pos (show c.End' = [] by first | exact Hif | simpa using Hif)]
         iexact Hc1)))

theorem cmpOf.wp_proof (wp_resultOp : resultOp.spec (GF := GF) (hG := hG))
    (hValue : EtcdGrove.Value.spec (GF := GF) (hG := hG))
    (hVersion : EtcdGrove.Version.spec (GF := GF) (hG := hG))
    (hCreate : EtcdGrove.CreateRevision.spec (GF := GF) (hG := hG))
    (hLease : EtcdGrove.LeaseValue.spec (GF := GF) (hG := hG))
    (hMod : EtcdGrove.ModRevision.spec (GF := GF) (hG := hG))
    (hCompare : EtcdGrove.Compare.spec (GF := GF) (hG := hG))
    (hWithRange : EtcdGrove.Cmp.WithRange.spec (GF := GF) (hG := hG)) :
    cmpOf.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start as #Pc
  (try wp_auto)
  wp_apply wp_resultOp c.Result'
  (try wp_auto)
  wp_if_destruct
  · wp_apply hValue c.Key' as %c0 #Hc0
    wp_apply hCompare c0 _ (resultOpL c.Result') (cmpOpL c.Result') _ (.str c.Val') $$ [] as %c1 #Hc1
    · iframe #
      ipureintro
      exact ⟨cmpOpOf_resultOpL _, ⟨c.Val', rfl, rfl⟩⟩
    ihave #Hc1 : cmpAt c1 (cmpBaseM c) $$ []
    · unfold cmpBaseM; rw [if_pos Hif]; iexact Hc1
    cmpOf_tail
  (try wp_auto)
  have h0 := Hif
  clear Hif
  wp_if_destruct
  · wp_apply hVersion c.Key' as %c0 #Hc0
    wp_apply hCompare c0 _ (resultOpL c.Result') (cmpOpL c.Result') _ (.num c.Num') $$ [] as %c1 #Hc1
    · iframe #
      ipureintro
      exact ⟨cmpOpOf_resultOpL _, ⟨c.Num', Or.inl rfl, rfl⟩⟩
    ihave #Hc1 : cmpAt c1 (cmpBaseM c) $$ []
    · unfold cmpBaseM; rw [if_neg h0, if_pos Hif]; iexact Hc1
    cmpOf_tail
  (try wp_auto)
  have h1 := Hif
  clear Hif
  wp_if_destruct
  · wp_apply hCreate c.Key' as %c0 #Hc0
    wp_apply hCompare c0 _ (resultOpL c.Result') (cmpOpL c.Result') _ (.num c.Num') $$ [] as %c1 #Hc1
    · iframe #
      ipureintro
      exact ⟨cmpOpOf_resultOpL _, ⟨c.Num', Or.inl rfl, rfl⟩⟩
    ihave #Hc1 : cmpAt c1 (cmpBaseM c) $$ []
    · unfold cmpBaseM; rw [if_neg h0, if_neg h1, if_pos Hif]; iexact Hc1
    cmpOf_tail
  (try wp_auto)
  have h3 := Hif
  clear Hif
  wp_if_destruct
  · wp_apply hLease c.Key' as %c0 #Hc0
    wp_apply hCompare c0 _ (resultOpL c.Result') (cmpOpL c.Result') _ (.num c.Num') $$ [] as %c1 #Hc1
    · iframe #
      ipureintro
      exact ⟨cmpOpOf_resultOpL _, ⟨c.Num', Or.inl rfl, rfl⟩⟩
    ihave #Hc1 : cmpAt c1 (cmpBaseM c) $$ []
    · unfold cmpBaseM; rw [if_neg h0, if_neg h1, if_neg h3, if_pos Hif]; iexact Hc1
    cmpOf_tail
  (try wp_auto)
  wp_apply hMod c.Key' as %c0 #Hc0
  wp_apply hCompare c0 _ (resultOpL c.Result') (cmpOpL c.Result') _ (.num c.Num') $$ [] as %c1 #Hc1
  · iframe #
    ipureintro
    exact ⟨cmpOpOf_resultOpL _, ⟨c.Num', Or.inl rfl, rfl⟩⟩
  ihave #Hc1 : cmpAt c1 (cmpBaseM c) $$ []
  · unfold cmpBaseM; rw [if_neg h0, if_neg h1, if_neg h3, if_neg Hif]; iexact Hc1
  cmpOf_tail

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
