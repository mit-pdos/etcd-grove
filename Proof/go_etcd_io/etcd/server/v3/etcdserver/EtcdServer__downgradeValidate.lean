/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__downgradeValidate.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__downgradeValidate
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DowngradeAdapter
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.convertToClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Version
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_etcd_io.etcd.api.v3.version.Cluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Manager__DowngradeValidate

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

theorem EtcdServer.downgradeValidate.wp_proof
    (hConv : convertToClusterVersion.spec (GF := GF) (hG := hG))
    (hCV : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (hSV : EtcdServer.Version.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hClu : version.Cluster.spec (GF := GF) (hG := hG))
    (hLRN : serverVersionAdapter.LinearizableReadNotify.spec (GF := GF) (hG := hG))
    (hGCV : serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG))
    (hGDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hMV : version.Manager.DowngradeValidate.spec (GF := GF) (hG := hG)) :
    EtcdServer.downgradeValidate.spec (GF := GF) (hG := hG) := by
  intro s γr ctx cd v
  wp_start as ⟨#Hview, #Hctx, Htok⟩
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
  wp_auto
  wp_apply (hConv v) $$ [$Hpkg] as %t %err H
  icases H with (⟨%he, %ma, %mi, %o, %hdv, #Ht⟩ | ⟨%he, #Hae, -⟩)
  rotate_left
  · obtain ⟨-, hne, -⟩ := he
    cases err with
    | nil => exact (hne rfl).elim
    | ok e =>
    (try wp_auto)
    iapply HΦ
    iunfold srvDgTok
    iframe Hlr Hrr
    iunfold srvDgOut
    iright
    iframe #
    ipureintro
    exact ⟨rfl, nofun⟩
  subst he
  (try wp_auto)
  wp_apply hCV s cl none $$ [] as %cv ⟨#Hcv, -, -⟩
  · iframe #
    unfold membership.rcVerTok
    itrivial
  (try wp_auto)
  icases Hcv with (%hcv | ⟨%hcn, %xc, #Hxc, %hmm⟩)
  · subst hcv
    (try wp_auto)
    iapply HΦ
    iunfold srvDgTok
    iframe Hlr Hrr
    iunfold srvDgOut
    iright
    iframe #
    ipureintro
    exact ⟨rfl, nofun⟩
  rw [decide_eq_false hcn]
  (try wp_auto)
  wp_apply (hStr cv DFrac.discard xc) $$ [$Hsp $Hxc] as -
  (try wp_auto)
  wp_apply (hClu (semver.render xc)) $$ [$Pav] as %vs %hvs
  (try wp_auto)
  wp_apply hSV s l $$ [Hlr] as %m ⟨Hlr, %sv, #Hm, #Hsv⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  ihave #Hmg := srvManagerOk hLRN hGCV hGDI s γr ctx cd sv $$ []
  · iframe #
  wp_apply (hMV (srvReadReader s γr) ctx apply.clusterMMOk (fun en => en = false) (fun _ => iprop(False)) iprop(False)
    m sv t _) $$ [$Psv $Hm $Hmg $Hrr $Ht] as %err ⟨Hrr, #Hae, %hok⟩
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    iapply HΦ
    iunfold srvDgTok
    iframe Hlr Hrr
    iunfold srvDgOut
    iright
    iframe #
    ipureintro
    exact ⟨rfl, nofun⟩
  | nil =>
  (try wp_auto)
  -- the response, its header nil and its unknown fields empty
  iapply HΦ
  iunfold srvDgTok
  iframe Hlr Hrr
  iunfold srvDgOut
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, srvDgAllowed_of hdv (hok rfl).1⟩
  iexists vs
  isplitr
  · ipureintro; exact hvs (semver.semverStr_render xc)
  ihave Hown := downgradeRespOwnC_intro (GF := GF) «$r0_ptr» _ none (DFrac.own 1) [] (ufWire_nil _) $$ [«$r0»]
  · iframe «$r0»
    isplitl
    · simp only [optHdr]; ipureintro; rfl
    · iapply ownSlice_nil
  iexact Hown

end proof

end EtcdGrove
end Perennial
