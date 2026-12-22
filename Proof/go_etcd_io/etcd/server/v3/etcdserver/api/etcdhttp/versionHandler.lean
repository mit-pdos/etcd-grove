/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/versionHandler.lean`.
Lean-first (no Rocq counterpart); #85 (2026-12-04).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StorageVersion
public import Spec.github_com.Masterminds.semver.v3.Version__String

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
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 4000000 in
theorem etcdhttp.versionHandler.wp_proof
    (hCV : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (hSV : EtcdServer.StorageVersion.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hServe : etcdhttp.serveVersion.spec (GF := GF) (hG := hG)) :
    etcdhttp.versionHandler.spec (GF := GF) (hG := hG) := by
  intro H a sp lg γbe γlv rv Hproto
  wp_start as ⟨#Hsrv, #Hlga, #Hlgz⟩
  iapply wp_fupd
  wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ fn with #fn
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ server with #server
  imodintro
  iunfold etcdhttp.verSrvOk at Hsrv
  icases Hsrv with ⟨%cl, #Hcl, #Hmono⟩
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h
  iintro !> %pats
  unfold http.handlerFnFor
  iintro !> %wi %r %R %γk %rd #HR %Hroute #Hreq Htk Hbody Hw Hhd %Hfl HRs
  have Hpath : R.path = etcdhttp.verPath := etcdhttp.verPath_of_muxRoute pats R Hroute.2
  -- the live-bemu resource comes under a later: the call's first step strips it
  wp_auto_lc 1
  iunfold etcdhttp.verReqRes at HRs
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HRs with ⟨Hbr, Hlv, Htok0⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Psemver : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_apply hCV sp cl none $$ [] as %cv ⟨Hcv, -, -⟩
  · iframe #
    simp only [membership.rcVerTok]
    itrivial
  try wp_auto
  wp_apply (hSV sp lg γbe γlv rv) $$ [$Hbr $Hlv $Htok0] as %sv ⟨Hbr, Hlv, Htok0, Hsv⟩
  · iframe #
  try wp_auto
  icases Hcv with (%Hcn | ⟨%Hcn, %x, #Hx, -⟩) <;> icases Hsv with (%Hsn | ⟨%Hsn, %y, #Hy⟩)
  all_goals
    repeat' (first
      | (wp_if_destruct <;> (try (exfalso; simp_all; done)))
      | (wp_apply (hStr cv DFrac.discard x) $$ [] as -
         iframe #)
      | (wp_apply (hStr sv DFrac.discard y) $$ [] as -
         iframe #)
      | wp_auto)
  all_goals
    wp_apply (hServe H a wi r R γk rd _ _ Hproto Hpath) $$ [$Hw $Hhd] as Hres
    · iframe #
    try wp_auto
    isplitl [Hbr Hlv Htok0]
    · iunfold etcdhttp.verReqRes; inext; iframe Hbr Hlv Htok0
    unfold http.handlerDone
    ileft
    icases Hres with (⟨-, %w', Hw⟩ | ⟨-, %k, Hw⟩) <;> iexists _, _ <;> iexact Hw

end proof

end EtcdGrove
end Perennial
