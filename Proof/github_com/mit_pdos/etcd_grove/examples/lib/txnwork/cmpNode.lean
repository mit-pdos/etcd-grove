/-
Lean-first (no Rocq counterpart).

The proof of `cmpNode`: its three slices.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpCmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpTOps

@[expose] public section

set_option linter.iris.style.nameCheck false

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

theorem cmpNode.wp_proof (wp_cmpCmps : cmpCmps.spec (GF := GF) (hG := hG))
    (wp_cmpTOps : cmpTOps.spec (GF := GF) (hG := hG)) :
    cmpNode.spec (GF := GF) (hG := hG) := by
  intro a b am bm
  wp_start as ⟨#Ha, #Hb⟩
  unfold nodeOwn
  icases Ha with ⟨#Hac, #Hat, #Hae⟩
  icases Hb with ⟨#Hbc, #Hbt, #Hbe⟩
  simp only [cmpNodeO, compareLex, cmpOn]
  wp_auto
  wp_apply wp_cmpCmps a.Cmps' b.Cmps' am.cmps bm.cmps DFrac.discard DFrac.discard $$ [$Hac $Hbc]
  iintro ⟨-, -⟩
  (try wp_auto)
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpTOps a.Then' b.Then' am.thn bm.thn DFrac.discard DFrac.discard $$ [$Hat $Hbt]
  iintro ⟨-, -⟩
  (try wp_auto)
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpTOps a.Else' b.Else' am.els bm.els DFrac.discard DFrac.discard $$ [$Hae $Hbe]
  iintro ⟨-, -⟩
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
