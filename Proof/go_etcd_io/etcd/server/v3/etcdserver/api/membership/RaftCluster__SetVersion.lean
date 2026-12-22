/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__SetVersion.lean`
(cluster-writers, 2026-12-08). Under the cluster's mutex (the apply thread's share of the version slot
holds it): a log line, `c.version = ver` (the slot's ghost variable set to `true`, both halves),
`MustParse(version.Version)` and `MustDetectDowngrade` (the version accepted: `semverAtMostServer`, through
`apply.clusterVersion_load`), with `shouldApplyV3` the backend's save by the caller's triple, the version
gauges (`ClusterVersionMetrics`, membership's package fact), `Notify` (a notifier, or nil) and `onSet`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetVersion
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_etcd_io.etcd.api.v3.version.Cluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.MustDetectDowngrade
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Spec.go_etcd_io.etcd.pkg.v3.notify.Notifier__Notify
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ClusterVersionLoad
public import Proof.github_com.prometheus.client_golang.prometheus.Labels
public import Proof.github_com.mit_pdos.etcd_grove.FirstCallee

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- One version gauge's update: `ClusterVersionMetrics.With(Labels{"cluster_version": version.Cluster(v.String())}).Set(_)`. -/
local macro "metric_set" : tactic => `(tactic| (
  repeat' (first_callee
    | "String" => (wp_apply hStr $$ [] as -; iframe #)
    | wp_auto)
  wp_apply hCl as %cs %Hcs
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := GoString)) as %am Ham
  wp_apply wp_mapInsert go.string am _ _ _ $$ [Ham] as Ham
  · iframe Ham
  (try wp_auto)
  wp_apply Hcvml.2 am _ _ $$ [Ham] as %g ⟨%gi, %Hgi, #Hgset, -⟩
  · iframe #; iframe Ham; ipureintro
    exact (prometheus.labelMapOk_one _ _ (utf8Valid_of_ascii _ (Hcs (semver.semverStr_render _))))
  subst Hgi
  (try wp_auto)
  wp_apply Hgset
  (try wp_auto)))

set_option hygiene false in
/-- `onSet(c.lg, ver)`, the deferred `Unlock` (the slot at `ver`, `true`) and the post. -/
local macro "sv_finish" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply HonSet
  (try wp_auto)
  wp_method_call
  wp_call
  icases membership.rcVersion_halve c ver $$ Hvp with ⟨Hvp, Hva⟩
  wp_apply sync.Mutex.wp_Unlock $$ [HrcM Hlocked Hmem Hrf Hrm Hdg Hvp Ha]
  · iframe HrcM Hlocked
    inext
    iunfold membership.rcLockInv
    iexists ms, mem
    iframe Hmem
    isplitr
    · ipureintro; exact Hsz
    isplitr
    · ipureintro; exact Hav
    isplitr
    · iunfold membership.rcLocalIn; iexists lid; iframe Hlid; ipureintro; exact Hlidin
    iexists rp
    iframe Hrf Hrm Hdg
    iunfold membership.rcVerSlot
    iexists ver, true
    iframe Hvp Ha
    iright
    isplitr
    · ipureintro; rfl
    iexists x; iframe Hver; ipureintro; exact hval
  (try wp_auto)
  iapply HΦ
  iframe Hbe Hva
  try iframe Hd
  iunfold membership.rcVerAppAt
  iframe Hhalf
  iexists U; iexact HrcV))

set_option maxHeartbeats 2000000 in
theorem membership.RaftCluster.SetVersion.wp_proof
    (wp_IDStr : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hCl : version.Cluster.spec (GF := GF) (hG := hG))
    (hMDD : version.MustDetectDowngrade.spec (GF := GF) (hG := hG))
    (hWith : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (hNotify : notify.Notifier.Notify.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.SetVersion.spec (GF := GF) (hG := hG) := by
  intro c γcv b ver x s onSet v3 lg cid n dqb bi Ps Qs vpa hps hat hvnn
  wp_start as ⟨Happ, Hva, #Hver, #Hlg, #Hlgnn, #Hcid, #Hvc, #Hnot, #HonSet, Hbe, Hd⟩
  -- the accepted version: the server accepts it, its rendering parses
  obtain ⟨x0, xs0, hx0, hxs0, hacc, hlen, hmm⟩ := hat
  rw [hps] at hx0; cases hx0
  have hval : apply.clusterStrOk (semver.render x) :=
    ⟨_, semver.parse_render_of_parse hps hlen, hmm⟩
  iunfold membership.rcVerAppAt at Happ
  icases Happ with ⟨⟨%U, #HrcV⟩, Hhalf⟩
  ihave #HrcM := HrcV
  iunfold membership.isRaftClusterV at HrcM
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hpsem : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hpsver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #Hpnot : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInitSome (PROP := IProp GF)
      pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨#HVer, -⟩
  ihave Hmi : (go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨⟨%cvm, #Hcvmf, %Hcvml⟩, -⟩
  wp_apply wp_with_defer as %defer defer
  wp_method_call
  wp_call
  icases HrcM with ⟨%γHrcM, #HrcM⟩
  wp_apply sync.Mutex.wp_Lock $$ [$HrcM] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInv at Hinv
  icases Hinv with ⟨%ms, %mem, Hmem, %Hsz, %Hav, #Hloc, %rp, Hrf, Hrm, Hslot, Hdg⟩
  iunfold membership.rcLocalIn at Hloc
  icases Hloc with ⟨%lid, #Hlid, %Hlidin⟩
  iunfold membership.rcVerSlot at Hslot
  icases Hslot with ⟨%vp, %b', Hvp, Ha, #Hvold⟩
  -- the field whole, from the slot's half and the caller's
  icases membership.rcVersion_join c vp vpa $$ [Hvp Hva] with ⟨%Hvv, Hvp⟩
  · iframe
  subst Hvv
  -- the slot's ghost variable at `true` (both shares)
  imod membership.rcVerSh_update γcv b' b true (fun _ => rfl) $$ [Ha Hhalf] with ⟨Ha, Hhalf⟩
  · iframe
  (try wp_auto)
  -- the log line (of the old version, if set, and the new one)
  icases Hvold with (⟨%Hvn, -⟩ | ⟨-, %xo, #Hxo, %Hxov⟩)
  all_goals (try subst Hvn)
  all_goals (try (ihave %Hvpnn := typedPointsto_not_null _ _ _ $$ Hxo))
  all_goals wp_if_destruct
  all_goals (try (exfalso; simp_all; done))
  all_goals
    repeat' (first_callee
      | "String" => (wp_apply wp_IDStr $$ [] as %_ ⟨-, -⟩; iframe #)
      | "String" => (wp_apply hStr $$ [] as -; iframe #)
      | "version.Cluster" => (wp_apply hCl as %_ -)
      | "zap.String" => (wp_apply wp_String as %_ -)
      | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field); isplitr; (ipureintro; rfl);
         iintro %_ ⟨-, -⟩)
      | "Info" => (wp_apply wp_Info $$ []; iexact Hlgnn)
      | wp_auto)
  all_goals
    -- `sv := semver.MustParse(version.Version)`
    wp_apply hMP as %rr Hr
    icases Hr with (⟨%svp, %xs, %Hrv, #Hxs, %Hxsp⟩ | %Hbad)
    rotate_left
    · exact absurd (show apply.semverValid go!"3.8.0-alpha.0" by decide)
        (apply.not_semverValid_of_parse Hbad.1)
    obtain ⟨rfl, Hsvnn⟩ := Hrv
    have hxs : semver.parse apply.serverVersionStr = some xs := Hxsp
    rw [hxs] at hxs0
    cases hxs0
    (try wp_auto)
    -- `serverversion.MustDetectDowngrade(c.lg, sv, c.version)`: the version accepted
    wp_apply (hMDD lg svp ver xs0) $$ []
    · iframe #
      iright; ipureintro; exact hacc
    (try wp_auto)
  -- with `shouldApplyV3`, the backend's save by the caller's triple
  all_goals cases v3
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals (try (
      icases Hd with ⟨#Hsave, HPs⟩
      iunfold membership.beSaveVerOk at Hsave
      (try wp_auto)
      wp_bind (App (Val #(methods bi.ty go!"MustSaveClusterVersionToBackend" bi.v)) (Val #ver))
      iapply Hsave $$ [HPs]
      · iframe; iframe #
      inext
      iintro Hd))
  all_goals
    (try wp_auto)
    -- the version gauges (the old version's, if set, to 0; the new one's to 1)
    (try wp_if_destruct)
    all_goals (try (exfalso; simp_all; done))
    metric_set
    (try metric_set)
    -- `c.versionChanged.Notify()` if it is not nil
    icases Hnot with (%Hn0 | #Hisn)
    · (try wp_if_destruct)
      all_goals (try (exfalso; simp_all; done))
      all_goals sv_finish
    · wp_if_destruct
      · sv_finish
      · wp_apply hNotify $$ []
        · iframe #
        sv_finish

end proof

end EtcdGrove
end Perennial
