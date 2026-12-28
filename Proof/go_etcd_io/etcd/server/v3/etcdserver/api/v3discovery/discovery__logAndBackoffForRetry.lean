/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__logAndBackoffForRetry.lean` over `logAndBackoffForRetry` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__logAndBackoffForRetry
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Duration

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem discovery.logAndBackoffForRetry.wp_proof (wp_Warn : EtcdGrove.zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : EtcdGrove.zap.Duration.spec (GF := GF) (hG := hG)) :
    discovery.logAndBackoffForRetry.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup step
  wp_start as Hd
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  ihave #Hinit := discInit_of_isPkgInit $$ Hpkg
  iunfold discInit at Hinit
  icases Hinit with ⟨-, -, #Hmax⟩
  ihave %hci := clockwork.clockOk_ok _ clk $$ Hclko
  obtain ⟨ci, rfl⟩ := hci
  ihave #Hsl : (∀ dd : time.Duration, {{ True }} (App (Val #(methods ci.ty go!"Sleep" ci.v)) (Val #dd))
      {{ RET #(); True }} : IProp GF) $$ []
  · iintro %dd
    iapply clockwork.clockOk_Sleep _ ci dd $$ Hclko
  wp_auto
  wp_if_destruct
  all_goals
    try wp_auto
    wp_apply wp_String as %f1 -
    try wp_auto
    wp_apply wp_Duration as %f2 -
    try wp_auto
    wp_apply wp_slice_literal (l := [f1, f2])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply wp_Warn lg _ _ $$ []
    · iframe #
    try wp_auto
    wp_apply Hsl
    try wp_auto
    iapply HΦ
    iunfold ownDisc
    iexists lg, cl, _, _
    iframe
    iframe #

end proof

end v3discovery
end EtcdGrove
end Perennial
