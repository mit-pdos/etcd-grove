/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapStorage.lean` (claim #34, stage 4,
2026-11-25): `wal == nil`, so `bootstrapNewWAL` (`bootstrapNewWAL.spec`), then the record; (bootstrap
restart S4-B, 2026-12-02) `wal != nil`, the record alone. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapNewWAL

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

/-- (link-holes, 2026-12-12) The restart arm: the record, `wal == nil` false; no callee. -/
theorem bootstrapStorage.wp_proofRestart : bootstrapStorage.specRestart (GF := GF) (hG := hG) := by
  intro cfg bkl wl c hw
  wp_start
  wp_auto
  try rw [decide_eq_false hw]
  try wp_auto
  iapply HΦ
  iframe

theorem bootstrapStorage.wp_proof (hNew : bootstrapNewWAL.spec (GF := GF) (hG := hG)) :
    bootstrapStorage.spec (GF := GF) (hG := hG) := by
  intro cfg bkl wl c bc dq dqc cid Hnf a Q1 Q2
  by_cases hw : wl = null
  · -- a first start: `bootstrapNewWAL`, then the record
    subst hw
    have Hnf := Hnf rfl
    simp only [↓reduceIte]
    wp_start as ⟨#Hzlg, Hwp, Hus, Hc, Hcid⟩
    wp_auto
    wp_apply (hNew cfg c bc dq dqc cid Hnf a Q1 Q2) $$ [Hwp Hus Hc Hcid]
      as %w ⟨%bw, Hw, %Hbw, Hboot, Hc, Hcid⟩
    · iframe Hwp Hus Hc Hcid; iframe #
    try wp_auto
    iapply HΦ
    iexists (bootstrappedStorage.mk bkl w), bw
    iframe
    ipureintro
    exact ⟨rfl, Hbw⟩
  · -- a restart: the record, `wal == nil` false (`wp_proofRestart`)
    simp only [hw, ↓reduceIte]
    exact bootstrapStorage.wp_proofRestart cfg bkl wl c hw

end proof

end EtcdGrove
end Perennial
