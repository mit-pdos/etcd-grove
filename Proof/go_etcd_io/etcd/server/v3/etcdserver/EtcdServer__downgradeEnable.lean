/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__downgradeEnable.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__downgradeEnable
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DowngradeAdapter
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.convertToClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Version
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_etcd_io.etcd.api.v3.version.Cluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Manager__DowngradeEnable
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.downgradeEnable.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hConv : convertToClusterVersion.spec (GF := GF) (hG := hG))
    (hSV : EtcdServer.Version.spec (GF := GF) (hG := hG))
    (hLRN : serverVersionAdapter.LinearizableReadNotify.spec (GF := GF) (hG := hG))
    (hGCV : serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG))
    (hGDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hME : version.Manager.DowngradeEnable.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.downgradeEnable.spec (GF := GF) (hG := hG) := by
  intro s γr ctx cd r c
  wp_start as ⟨#Hview, #Hctx, Htok, #Hr, %hna⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #HEv, -⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Pav : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Psv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #Pmb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #NCV := EtcdGrove.errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrClusterVersionUnavailable)
    (m := go!"etcdserver: cluster version not found during downgrade")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HEv
  ihave #LCV := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NCV
  ihave ⟨%eCV, #HeCV, #HaCV⟩ := errVarLeaf_get _ $$ LCV
  ihave #Hview' := Hview
  iunfold srvDgView at Hview'
  icases Hview' with ⟨⟨%l, #Hlgf, #Hlgok⟩, ⟨%cl, #Hcl, #Hrc, #Hmono⟩, -⟩
  iunfold srvDgTok at Htok
  icases Htok with ⟨Hlr, Hrr⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  iunfold downgradeReqRoC at Hr
  icases Hr with ⟨-, #Hrc', -, -⟩
  iunfold downgradeReqCells, downgradeReqFields at Hrc'
  icases Hrc' with ⟨-, #Hrv⟩
  wp_auto
  wp_apply hLg s l $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply (hConv c.version) $$ [$Hpkg] as %t %err H
  icases H with (⟨%he, %ma, %mi, %o, %hdv, #Ht⟩ | ⟨%he, #Hae, -⟩)
  rotate_left
  · obtain ⟨-, hne, -⟩ := he
    cases err with
    | nil => exact (hne rfl).elim
    | ok e =>
    (try wp_auto)
    wp_apply hZE as %f0 -
    (try wp_auto)
    wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0])
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hWarn l _ _ $$ []
    · iframe #
    (try wp_auto)
    iapply HΦ
    iunfold srvDgTok
    iframe Hlr Hrr Hae
    ipureintro
    exact ⟨rfl, nofun⟩
  subst he
  (try wp_auto)
  wp_apply hSV s l $$ [Hlr] as %m ⟨Hlr, %sv, #Hm, #Hsv⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  ihave #Hmg := srvManagerOk hLRN hGCV hGDI s γr ctx cd sv $$ []
  · iframe #
  -- the target is not an allowed one: the manager's validation fails, and nothing is proposed
  have hno : ¬ ((∃ cv, apply.clusterMMOk cv ∧ version.allowedFrom cv
      (github_com.Masterminds.semver.v3.Version.mk ma mi (W64 0) go!"" go!"" o)) ∧ false = false) :=
    fun h => hna (srvDgAllowed_of hdv h.1)
  wp_apply (hME (srvReadReader s γr) ctx apply.clusterMMOk (fun en => en = false) (fun _ => iprop(False)) iprop(False)
    m sv t _) $$ [Hrr] as %err ⟨Hrr, #Hae, %hok⟩
  · iframe #; iframe Hrr
    iintro %h
    exact (hno h).elim
  (try wp_auto)
  cases err with
  | nil => exact (hno (hok rfl)).elim
  | ok e =>
  (try wp_auto)
  wp_apply hZE as %f0 -
  (try wp_auto)
  wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0])
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply hWarn l _ _ $$ []
  · iframe #
  (try wp_auto)
  iapply HΦ
  iunfold srvDgTok
  iframe Hlr Hrr Hae
  ipureintro
  exact ⟨rfl, nofun⟩

end proof

end EtcdGrove
end Perennial
