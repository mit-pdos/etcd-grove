/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapClusterRestart.lean` (bootstrap restart S4-B,
2026-12-02): the switch's third case (`bwal != nil && bwal.haveWAL`), `bootstrapClusterWithWAL.spec`, then
the error check. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterRestart
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterWithWAL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrapCluster.wp_proofRestart
    (hWW : bootstrapClusterWithWAL.spec (GF := GF) (hG := hG)) :
    bootstrapCluster.specRestart (GF := GF) (hG := hG) := by
  intro cfg w dq bw dqm mt prt Hhw
  wp_start as ⟨%Hcfg, #Hzlg, Hpr, Hw, Hm⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
  iStructNamedPrefix Hw "W"
  wp_auto
  try rw [decide_eq_false Hwnn]
  try wp_auto
  try rw [decide_eq_false Hwnn]
  try wp_auto
  try rw [Hhw]
  try wp_auto
  try rw [decide_eq_false Hwnn]
  try wp_auto
  wp_apply (hWW cfg bw.meta' dqm mt) $$ [Hpr Hm] as %c %err ⟨Hm, Hres⟩
  · iframe Hpr Hm; iframe #; ipureintro; exact Hcfg
  ihave Hw : (w ↦{dq} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hwnn
    simp only [TypedPointsto.typedPointstoDef, Hhw]
    iframe
  try wp_auto
  icases Hres with (%Hne | ⟨%Heq, Hok⟩)
  · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hw Hm
    ileft; ipureintro; exact Hne
  subst Heq
  try wp_auto
  iapply HΦ
  iframe Hw Hm
  iright
  isplitr
  · ipureintro; rfl
  iexact Hok

end proof

end EtcdGrove
end Perennial
