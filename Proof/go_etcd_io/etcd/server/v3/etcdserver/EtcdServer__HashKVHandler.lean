/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__HashKVHandler.lean`, over the
handler's `ServeHTTP` (#85 hashkv3, 2026-12-05; #99, 2026-12-19: with the answer contract `Hk`). Lean-first (no
Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.hashKVHandler__ServeHTTP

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

theorem EtcdServer.HashKVHandler.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hServe : hashKVHandler.ServeHTTP.spec (GF := GF) (hG := hG)) :
    EtcdServer.HashKVHandler.spec (GF := GF) (hG := hG) := by
  intro _ s lg γ Hk
  wp_start as ⟨#Hlg, #Hzl, Hlgr, #Hsrv, #Hsrc⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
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
  have hpath := hkvPath_of_muxRoute pats R Hr.2
  ihave Hb := http.reqBody_fixed H a R γk rd (hP.2.2.2 R hpath) $$ Hbody
  icases HRs with ⟨Htk0, Hrt⟩
  iapply (hServe H a s γ hp wi r R γk rd Hk hP hpath) $$ Hpkg [] Hsrc Hra Hb Hw Hhd Htk0 Hrt
  iunfold hkvHandlerOk
  iexists _
  iframe Hhp Hsrv
  isplitr
  · ipureintro; rfl
  iexact Hzl

end proof

end EtcdGrove
end Perennial
