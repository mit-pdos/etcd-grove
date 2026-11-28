/-
`hraftnet.chooseN0`'s proof: `1 + rnd(ns)`; its result's zero value and its addition are counted steps,
each with a receipt (`wp_go_step_receipt'`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.chooseN0
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rnd

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

set_option goose.wp.extras true

theorem chooseN0.wp_proof (wp_rnd : rnd.spec (GF := GF)) : chooseN0.spec (GF := GF) := by
  intro ns hns
  wp_start as -
  wp_alloc r0 as Hr0
  wp_pures
  wp_alloc np as Hn
  wp_pures
  wp_load
  wp_pure
  wp_pure
  wp_bind (App (Val (GoInstruction (FuncResolve rnd []))) (Val #()))
  iapply wp_go_step_receipt'
  · exact isPanic_intoVal _
  inext
  iintro Hr1 -
  iapply wp_value'
  wp_apply +noauto (wp_rnd ns hns) as %x %Hx
  wp_pure
  wp_bind (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Val _))
  iapply wp_go_step_receipt'
  · rfl
  inext
  iintro Hr2 -
  iapply wp_value'
  wp_auto
  iapply HΦ
  have hx : uint.Z x < uint.Z ns := Hx
  iexists uint.nat x + 1
  isplitr
  · ipureintro
    refine ⟨by word, ?_⟩
    unfold N0Ok; constructor <;> word
  iapply (receipt_add 1 1).2
  iframe Hr1 Hr2
