/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/newHealthNotifier.lean` (item 4, the server
start). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newHealthNotifier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.healthNotifier__initServingStatuses
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ElectionTimeout
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__FeatureEnabled

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option goose.wp.extras true in
/-- The builtin `max` of two `time.Duration`s returns (`noLeaderVetoWindow`'s). -/
private theorem wp_max_dur (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [_root_.Perennial.time.Duration.ty, _root_.Perennial.time.Duration.ty]))
        (Val #x)) (Val #y))
    {{ (m : w64), RET #m; True }} := by
  wp_start
  wp_if_destruct
  · iapply HΦ; itrivial
  · iapply HΦ; itrivial

theorem v3rpc.newHealthNotifier.wp_proof
    (hInitS : v3rpc.healthNotifier.initServingStatuses.spec (GF := GF) (hG := hG))
    (hLogger : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hFE : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (hET : config.ServerConfig.ElectionTimeout.spec (GF := GF) (hG := hG))
    (hDur : zap.Duration.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    v3rpc.newHealthNotifier.spec (GF := GF) (hG := hG) := by
  intro hs s lg fg et tm hct
  wp_start as ⟨%Hhs, #Hh, #Hlg, #Hlgn, Hlr, #Hfg, #Hgate, #Het, #Htm, #Hhct⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · contradiction
  (try wp_auto)
  wp_apply (hLogger s lg) $$ [Hlr] as ⟨-, Hlr⟩
  · iframe; iframe #
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := _root_.Perennial.time.Time) go.string
    _root_.Perennial.time.Time.ty) as %mr -
  (try wp_auto)
  wp_apply (hET (srvCfgAddr s) et tm) as %d -
  · iframe #
  -- `noLeaderVetoWindow(d)`: `max(30s, 10*d)`
  wp_func_call; wp_call
  (try wp_auto)
  wp_apply (wp_max_dur _ _) as %vw -
  (try wp_auto)
  wp_apply (hFE s fg _ none) as %b1 -
  · iframe #; ipureintro; simp [serverFeatures]
  (try wp_auto)
  wp_apply (hFE s fg _ none) as %b2 -
  · iframe #; ipureintro; simp [serverFeatures]
  (try wp_auto)
  iStructNamed «$r0»
  ipersist hs
  ipersist lg
  ipersist noLeaderVeto
  ipersist serverHealthCheck
  (try wp_auto)
  cases b2
  · (try wp_auto)
    wp_apply (hInitS «$r0_ptr» hs lg)
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro; exact ⟨_, rfl⟩
  · (try wp_auto)
    wp_apply (hDur _ _) as %f1 -
    (try wp_auto)
    wp_apply (hET (srvCfgAddr s) et tm) as %d2 -
    · iframe #
    wp_apply (hDur _ _) as %f2 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) (l := [f1, f2])
    isplitr
    · ipureintro; rfl
    iintro %zsl ⟨-, -⟩
    (try wp_auto)
    wp_apply (hInfo lg _ _)
    · iframe #
    (try wp_auto)
    -- `hc.warnOnBlindVeto(s.Cfg.HealthCheckTimeout)`: returns at once, or warns
    wp_method_call; wp_call
    (try wp_auto)
    all_goals (try wp_if_destruct)
    all_goals (try wp_if_destruct)
    all_goals (try wp_auto)
    all_goals (try (
      wp_apply (hDur _ _) as %f3 -
      (try wp_auto)
      wp_apply (hDur _ _) as %f4 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) (l := [f3, f4])
      isplitr
      · ipureintro; rfl
      iintro %zsl2 ⟨-, -⟩
      (try wp_auto)
      wp_apply (hWarn lg _ _)
      · iframe #))
    all_goals (try wp_auto)
    all_goals ((wp_apply (hInitS «$r0_ptr» hs lg)); (iframe #))
    all_goals ((try wp_auto); iapply HΦ; iframe; ipureintro; exact ⟨_, rfl⟩)

end proof

end EtcdGrove
end Perennial
