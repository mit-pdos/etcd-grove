/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/corruptionChecker__handleConsistentHash.lean`
(#99, 2026-12-19). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__handleConsistentHash
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Int64
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
  CorruptionCheck

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem corruptionChecker.handleConsistentHash.wp_proof
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hZInt64 : zap.Int64.spec (GF := GF) (hG := hG)) :
    corruptionChecker.handleConsistentHash.spec (GF := GF) (hG := hG) := by
  intro cm hz h n m
  wp_start
  iunfold CorruptionCheck.checkerOk at Hpre
  icases Hpre with ⟨%lg, #Hlg, #Hlgok, #Hhz, #Hguard⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · -- every peer checked
    wp_apply hZInt as %f1 -
    wp_apply hZInt64 as %f2 -
    wp_apply hZInt64 as %f3 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hInfo lg _ _ $$ []
    · iframe #
    (try wp_auto)
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, HP⟩
    iunfold CorruptionCheck.latestP at HP
    icases HP with ⟨%v, Hv, %hv⟩
    (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk Hv]
      · iunfold CorruptionCheck.latestP
        iexists _; iframe
        ipureintro; word
      (try wp_auto)
      iapply HΦ
      ipureintro; simp_all
    · (try wp_auto)
      wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk Hv]
      · iunfold CorruptionCheck.latestP
        iexists _; iframe
        ipureintro; exact hv
      (try wp_auto)
      iapply HΦ
      ipureintro; simp_all
  · wp_apply hZInt as %f1 -
    wp_apply hZInt as %f2 -
    wp_apply hZInt64 as %f3 -
    wp_apply hZInt64 as %f4 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hWarn lg _ _ $$ []
    · iframe #
    (try wp_auto)
    iapply HΦ
    ipureintro; simp_all

end proof

end EtcdGrove
end Perennial
