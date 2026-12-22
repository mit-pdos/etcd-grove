/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/learnerCheck.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.learnerCheck

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.learnerCheck.wp_proof
    (hIsLearner : EtcdServer.IsLearner.spec (GF := GF) (hG := hG)) :
    etcdhttp.learnerCheck.spec (GF := GF) (hG := hG) := by
  intro s c
  wp_start as ⟨#Hsc, #Hc⟩
  iapply wp_fupd
  wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ srv with #srv
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h
  iintro !> %ctx %Ψ HΨ
  wp_auto
  wp_apply EtcdServer.IsLearner.spec_static hIsLearner s c $$ []
  · iframe #
  iapply HΨ

end proof

end EtcdGrove
end Perennial
