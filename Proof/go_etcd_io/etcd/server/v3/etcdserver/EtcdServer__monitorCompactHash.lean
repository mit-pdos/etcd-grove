/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorCompactHash.lean`: `s.monitorCompactHash()`
(`server.go`): `s.FeatureEnabled(CompactHashCheck)` (stepped into: `s.Cfg.ServerFeatureGate.Enabled(f)`); off, it
returns at once; on (#99 boot, 2026-12-19), the loop: `time.After(t)` or `stopping` (the `Logger()`, its line, the
return), then on the leader (`isLeader`) the checker's `CompactHashCheck()` with the goroutine's `R`. Until
prove-etcdserver (2026-11-20) a names-only trust-boundary axiom; until #99 only off.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorCompactHash
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__isLeader
public import Spec.go_uber_org.zap.Logger__Info
public import Perennial.Spec.time.After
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

theorem EtcdServer.monitorCompactHash.wp_proof
    (wp_After : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG)) :
    EtcdServer.monitorCompactHash.spec (GF := GF) (hG := hG) := by
  intro on s E γr fg b R
  wp_start as ⟨#Hfg, #Hb, HR, Hres⟩
  wp_auto
  -- `s.FeatureEnabled(f)`, stepped into (its spec asks for the whole gate's contract)
  wp_method_call
  wp_call
  wp_auto
  iunfold featureIs at Hb
  icases Hb with ⟨%fi, %Hfi, #HEn⟩
  subst Hfi
  wp_auto
  wp_apply HEn
  cases b
  · -- off: returns at once
    (try wp_auto)
    iapply HΦ
    iexact HR
  -- (#99 boot) on: the running monitor's resources
  icases Hres with (%hb | Hres)
  · cases hb
  iunfold srvCompactHashRes at Hres
  icases Hres with ⟨Hmon, #Hck, %t, #Ht⟩
  iunfold srvCheckMonRes at Hmon
  icases Hmon with ⟨#Hr, #HlgOk, Hlgr, ⟨%id, #Hid⟩, #Hlead⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hstf, #Hstc, -⟩
  iunfold stopChan at Hstc
  icases Hstc with ⟨%γst, #Hstc⟩
  iunfold srvCompactOk at Hck
  icases Hck with ⟨%cc, #Hccf, #HCH⟩
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlf, #Hzl⟩
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  (try wp_auto)
  ihave IH : iprop(srvLgReader s ∗ R) $$ [Hlgr HR]
  · iframe
  wp_for_core
  first
    | wp_auto_lc 2
    | (wp_auto_lc 1; irename Hlc1 => HlcA; cleanup_bool_decide; wp_auto_lc 1;
       irename Hlc1 => Hlc2; irename HlcA => Hlc1)
  (try cleanup_bool_decide)
  (try wp_auto)
  icases IH with ⟨Hlgr, HR⟩
  wp_apply (time.After.spec_pkgInit wp_After _) as %tch %γa #Htch
  (try wp_auto)
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the period elapsed: on the leader, `CompactHashCheck()`
    simp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γa
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Htch
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
    inext
    iintro %tm0 -
    (try wp_auto)
    wp_apply (hIsL s id) $$ [] as %bl -
    · iframe #
    cases bl
    · (try wp_auto)
      wp_for_post
      (try unfold named)
      iframe
    · -- (#99 boot4) a later credit from the branch's pure steps, for the check's borrow
      wp_auto_lc 1
      wp_apply HCH $$ [$Hlc1 $HR] as HR
      (try wp_auto)
      wp_for_post
      (try unfold named)
      iframe
  iapply BigAndL.bigAndL_singleton.2
  -- `s.stopping`: the line, the return
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.stopping, γst
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownStopChan_is_chan $$ Hstc
  iapply stop_chan_receive _ _ _ _ _ $$ Hstc
  iintro ⟨-, -⟩
  (try wp_auto)
  wp_apply (hLg s l) $$ [Hlgr] as ⟨-, -⟩
  · iframe #; iframe Hlgr
  (try wp_auto)
  wp_apply hInfo l _ _ $$ []
  · iframe #
  (try wp_auto)
  wp_for_post
  (try wp_auto)
  iapply HΦ
  iexact HR

end proof

end EtcdGrove
end Perennial
