/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/snapshotReceives__stop.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotReceives__stop
public import Perennial.Spec.time.Now
public import Spec.net.http.ResponseController__SetReadDeadline
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.snapshotReceives.stop.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (hSRD : http.ResponseController.SetReadDeadline.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZError : zap.Error.spec (GF := GF) (hG := hG)) :
    rafthttp.snapshotReceives.stop.spec (GF := GF) (hG := hG) := by
  intro s γv γf Sh q0 lg
  wp_start as ⟨#Hs, #Hlgz, Hstop⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgz
  ihave #Hzp : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold snapRecvOk at Hs
  icases Hs with ⟨⟨%γm, #Hmu⟩, #Hsp⟩
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HP⟩
  iunfold recvLockP at HP
  icases HP with ⟨%st, stopped, Hrun, Hf, Hrest⟩
  iunfold recvStop at Hstop
  ihave %Hst := ghostVar_agree γf _ _ _ _ $$ Hstop Hf
  subst Hst
  imod ghostVar_update_halves true γf _ _ $$ Hstop Hf with ⟨-, Hf⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hrest with ⟨%n, %q, %P, Had, Hsh, Himp⟩
  (try wp_auto)
  -- the running receives' read deadlines
  iunfold recvRunning at Hrun
  icases Hrun with (running | ⟨%m, %M, %Hm, #running, HM, #Hks⟩)
  · (try wp_auto)
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    try simp only [show (null : Loc) = map.nil from rfl]
    wp_call
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped running Hf]
    · inext; iunfold recvLockP; iexists true
      iframe stopped Hf
      isplitl
      · iunfold recvRunning; ileft; rw [show (null : Loc) = map.nil from rfl]; iexact running
      simp only [↓reduceIte]; itrivial
    (try wp_auto)
    iapply wp_ncfupd_post _ _ (by rfl)
    wp_apply recvJoin.wp_Wait γv _ n P $$ [$Had] as ⟨HP, -⟩
    (try wp_auto)
    iapply ncfupd_wand
    isplitl [Himp HP Hsh]
    · iapply Himp $$ HP Hsh
    iintro H
    iapply HΦ $$ H
  · (try wp_auto)
    ipersist lg
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply wp_map_for_range (fun (_ : List Loc) (_ : Int) => iprop(∃ v : Loc, rc_ptr ↦ v))
      _ _ _ m M (DFrac.own 1) $$ HM
    iintro %keys %Hkeys
    isplitl [rc]
    · iexists _; iexact rc
    isplitr
    · imodintro
      iintro %i %k %u %Hk ⟨%v, rc⟩
      ihave ⟨%w, #Hkw, #Hkd⟩ := Hks $$ %k %(by rw [Hk.2]; rfl)
      wp_auto
      imod machineClockLb_min with #Hmclk
      wp_apply (wp_Now _) $$ [$Hmclk] as %t0 -
      (try wp_auto)
      wp_apply hSRD k w t0 $$ [] as %err -
      · iframe #
      cases err with
      | nil =>
        (try wp_auto)
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iexists _; iexact rc
      | ok ei =>
        (try wp_auto)
        rw [_root_.decide_eq_false Hlgnn]
        (try wp_auto)
        wp_apply hZError as %fe -
        (try wp_auto)
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hWarn lg _ _ $$ []
        · iframe #
        (try wp_auto)
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iexists _; iexact rc
    iintro - HM
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped HM Hf]
    · inext; iunfold recvLockP; iexists true
      iframe stopped Hf
      isplitl
      · iunfold recvRunning; iright; iexists m, M
        iframe HM running Hks
        ipureintro; exact Hm
      simp only [↓reduceIte]; itrivial
    (try wp_auto)
    iapply wp_ncfupd_post _ _ (by rfl)
    wp_apply recvJoin.wp_Wait γv _ n P $$ [$Had] as ⟨HP, -⟩
    (try wp_auto)
    iapply ncfupd_wand
    isplitl [Himp HP Hsh]
    · iapply Himp $$ HP Hsh
    iintro H
    iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
