/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorKVHash.lean`: `s.monitorKVHash()` (`server.go`).
At period `0` it returns at once; positive (#99 boot, 2026-12-19), `time.NewTicker(t)` (its `Stop` deferred), the
log line (`Logger()`, `MemberID().String()`), then the loop: `stopping` (its line, the return) or a tick; the
backend verified under `bemu.RLock` (`ETCD_VERIFY` off from the backend's facts, `srvBeRO_etcdVerifyOff`); on the
leader the checker's `PeriodicCheck()` with the goroutine's `R`, its error logged. Until #99 only at `0`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorKVHash
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__isLeader
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.VerifyBackendConsistency
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Perennial.Spec.time.NewTicker
public import Perennial.Spec.time.Ticker__Stop
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

set_option hygiene false in
/-- After `PeriodicCheck()` (and its error's line, if any): the next iteration. -/
local macro "kv_tail" : tactic => `(tactic| (
  (try wp_auto)
  wp_for_post
  (try unfold named)
  iunfold srvBemuReaderAt
  iframe))

set_option maxHeartbeats 4000000 in
theorem EtcdServer.monitorKVHash.wp_proof
    (hNT : _root_.Perennial.time.NewTicker.spec (GF := GF) (hG := hG))
    (hStop : _root_.Perennial.time.Ticker.Stop.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hMid : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZD : zap.Duration.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hV : backend.VerifyBackendConsistency.spec (GF := GF) (hG := hG))
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.monitorKVHash.spec (GF := GF) (hG := hG) := by
  intro on s E γr t R ht
  wp_start as ⟨#Ht, HR, Hres⟩
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_if_destruct
  · -- off: returns at once
    (try wp_auto)
    iapply HΦ
    iexact HR
  -- (#99 boot) on: a positive period and the running monitor's resources
  icases Hres with (%h0 | Hres)
  · exfalso; simp_all
  have hpos : 0 < sint.Z t := by
    have hne : t ≠ W64 0 := by assumption
    rcases Int.lt_or_eq_of_le ht with h | h
    · exact h
    · exfalso
      apply hne
      word
  iunfold srvKVHashRes at Hres
  icases Hres with ⟨Hmon, #Hck, Hbr⟩
  iunfold srvCheckMonRes at Hmon
  icases Hmon with ⟨#Hr, #HlgOk, Hlgr, ⟨%id, #Hid⟩, #Hlead⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hstf, #Hstc, -⟩
  iunfold stopChan at Hstc
  icases Hstc with ⟨%γst, #Hstc⟩
  iunfold srvPeriodicOk at Hck
  icases Hck with ⟨%cc, #Hccf, #HPC⟩
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlf, #Hzl⟩
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, ⟨%g, #Hg, #Hgs⟩, ⟨%bsl, #Hbsl⟩, -⟩
  ihave #Pbe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (hNT t) as %tk %tch %γt #Htk
  · iframe #
    ipureintro; exact hpos
  ihave #Htk' := Htk
  iunfold time.isTicker at Htk'
  icases Htk' with ⟨#HtC, #HtI, #HtR, #Htbag⟩
  (try wp_auto)
  -- `lg := s.Logger()`, the line with the member id and the interval
  wp_apply (hLg s l) $$ [Hlgr] as ⟨-, Hlgr⟩
  · iframe #; iframe Hlgr
  (try wp_auto)
  wp_apply (hMid s id) $$ []
  · iframe #
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_apply_core hIDS id
  · iframe #
  iintro %ids -
  (try wp_auto)
  wp_apply hZS as %f0 -
  (try wp_auto)
  wp_apply hZD as %f1 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
  isplitr
  · ipureintro; rfl
  iintro %fs ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo l _ _ $$ []
  · iframe #
  (try wp_auto)
  ihave IH : iprop(srvBemuReaderAt s E.γbe E.γlv ∗ R) $$ [Hbr HR]
  · iframe
  wp_for_core
  first
    | wp_auto_lc 2
    | (wp_auto_lc 1; irename Hlc1 => HlcA; cleanup_bool_decide; wp_auto_lc 1;
       irename Hlc1 => Hlc2; irename HlcA => Hlc1)
  (try cleanup_bool_decide)
  (try wp_auto)
  icases IH with ⟨Hbr, HR⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `s.stopping`: the line, the return, the deferred `Stop`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.stopping, γst
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownStopChan_is_chan $$ Hstc
    iapply stop_chan_receive _ _ _ _ _ $$ Hstc
    iintro ⟨-, -⟩
    (try wp_auto)
    wp_apply hInfo l _ _ $$ []
    · iframe #
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    wp_apply (hStop tk) $$ []
    · iexists tch, γt; iunfold time.isTicker; iframe #
    (try wp_auto)
    iapply HΦ
    iexact HR
  iapply BigAndL.bigAndL_singleton.2
  -- a tick
  simp only [chan.blockingClausePre]
  iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply is_bag_is_chan $$ Htbag
  iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htbag
  inext
  iintro %tm0 -
  (try wp_auto)
  -- `s.bemu.RLock()`, `VerifyBackendConsistency(s.be, lg, false, schema.AllBuckets...)`, `RUnlock()`
  iunfold srvBemuReaderAt at Hbr
  wp_apply sync.RWMutex.wp_RLock $$ [$Hbr] as ⟨Hlk, HP⟩
  iunfold bemuP at HP
  icases HP with ⟨%d, Hb, Hgv, #Hro, Hop⟩
  ihave #Hvoff := srvBeRO_etcdVerifyOff d $$ Hro
  (try wp_auto)
  wp_apply hV _ l false bsl $$ []
  · iframe #
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hgv Hop] as Hbr
  · inext; iunfold bemuP; iexists d; iframe Hb Hgv Hro Hop
  (try wp_auto)
  -- `if !s.isLeader() { continue }`
  wp_apply (hIsL s id) $$ [] as %bl -
  · iframe #
  cases bl
  · kv_tail
  -- (#99 boot4) a later credit from the branch's pure steps, for the check's borrow
  wp_auto_lc 1
  -- `s.corruptionChecker.PeriodicCheck()`, its error logged
  wp_apply HPC $$ [$Hlc1 $HR] as %e HR
  (try wp_auto)
  by_cases he : e = GoInterface.nil
  · subst he
    kv_tail
  · obtain ⟨ei, rfl⟩ : ∃ ei, e = GoInterface.ok ei := by
      cases e with
      | nil => exact absurd rfl he
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    wp_apply hZE as %f2 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
    isplitr
    · ipureintro; rfl
    iintro %fs2 ⟨-, -⟩
    (try wp_auto)
    wp_apply hWarn l _ _ $$ []
    · iframe #
    kv_tail

end proof

end EtcdGrove
end Perennial
