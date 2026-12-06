/-
Lean-first (no Rocq counterpart).

The proof of `genFrom`: `genAny` with the pick `rnd() % m`, until `liveBugShape` passes (`GenIn`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.genFrom
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.genAny
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.liveBugShape
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenRec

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

theorem genFrom.wp_proof (wp_genAny : genAny.spec (GF := GF) (hG := hG))
    (wp_liveBugShape : liveBugShape.spec (GF := GF) (hG := hG)) :
    genFrom.spec (GF := GF) (hG := hG) := by
  intro rnd
  wp_start as #Hrnd
  wp_auto
  ipersist rnd
  ihave #Hpk : pickSpec (func.mk BAnon (BNamed "m")
      (let: "$res0" := (GoAlloc go.uint64) ((GoZeroVal go.uint64) #()) in
        exceptionDo
            (let: "m" := (GoAlloc go.uint64) "m" in
              let: "$r0" :=
                ![go.FunctionType (go.Signature [] false [go.uint64])] #rnd_ptr #() %⟨go.uint64⟩ ![go.uint64] "m" in
                do: "$res0" <-[go.uint64] "$r0" ;;; return: #()) ;;
          ![go.uint64] "$res0")) $$ []
  · iunfold pickSpec
    iintro %m !> %Φ' %hm HΦ'
    wp_auto
    iunfold rndSpec at Hrnd
    wp_apply Hrnd $$ [] as %n -
    (try wp_auto)
    rw [if_neg hm]
    (try wp_auto)
    iapply HΦ'
    ipureintro
    have hm0 : 0 < uint.Z m := by have := hm; word
    have : uint.Z (n % m) = uint.Z n % uint.Z m := by word
    rw [this]
    exact Int.emod_lt_of_pos _ hm0
  wp_for
  wp_apply wp_genAny $$ [] as %x %m ⟨#Hx, %Hm⟩
  · iexact Hpk
  (try wp_auto)
  wp_apply wp_liveBugShape x m $$ []
  · isplitl []
    · iexact Hx
    · ipureintro; exact Hm.2.2.2.2.2.1
  cases hl : liveBugShapeL m
  · (try wp_auto)
    wp_for_post
    iapply HΦ
    isplitl []
    · iexact Hx
    · ipureintro; exact ⟨Hm, hl⟩
  · (try wp_auto)
    wp_for_post
    iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
