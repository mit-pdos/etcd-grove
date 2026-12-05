/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__DowngradeEnabledHandler.lean`, over
the handler's `ServeHTTP` (#85, 2026-12-04). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__DowngradeEnabledHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.downgradeEnabledHandler__ServeHTTP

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.DowngradeEnabledHandler.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hServe : downgradeEnabledHandler.ServeHTTP.spec (GF := GF) (hG := hG)) :
    EtcdServer.DowngradeEnabledHandler.spec (GF := GF) (hG := hG) := by
  intro s lg γr F
  wp_start as ⟨#Hlg, #Hzl, Hlgr, #Hsrv⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hsrv' := Hsrv
  iunfold dgSrvOk at Hsrv'
  icases Hsrv' with ⟨%cl, %cid, %et, %tm, %rdp, #Hclf, -, -, -, -, -, -⟩
  wp_auto
  wp_apply hLg s lg $$ [Hlgr] as ⟨-, Hlgr⟩
  · iframe #; iframe Hlgr
  (try wp_auto)
  wp_alloc hp as Hhp
  ipersist Hhp
  wp_auto
  iapply HΦ
  iframe Hlgr
  isplitr
  · ipureintro; exact http.handlerRegOk_ptr _ hp
  iintro !> %H %a %pats %hP
  iunfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd #Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  have hpath := dgPath_of_muxRoute pats R Hr.2
  iapply wp_wand $$ [Hra Hw Hhd HRs]
  · iapply (hServe H a s γr F hp wi r R γk rd hP hpath) $$ Hpkg [] Hra Hw Hhd HRs
    iunfold dgHandlerOk
    iexists _, cl
    iframe Hhp Hclf Hsrv
    ipureintro; exact ⟨rfl, rfl⟩
  -- the slot given back, under the later the route lends it at
  iintro %v ⟨HR, Hd⟩
  iframe Hd
  inext
  iexact HR

end proof

end EtcdGrove
end Perennial
