/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/newPeerMembersHandler.lean`, over the handler's
`ServeHTTP` (#85, 2026-12-05). Lean-first (no Rocq counterpart). Not linked (the assembly links it).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerMembersHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP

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
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.newPeerMembersHandler.wp_proof (clusterOk : GoInterface → IProp GF)
    (hServe : etcdhttp.peerMembersHandler.ServeHTTP.spec clusterOk) :
    etcdhttp.newPeerMembersHandler.spec clusterOk := by
  intro lg cl
  wp_start as Hpre
  icases Hpre with ⟨#Hzl, Hcl⟩
  iintuitionistic Hcl
  wp_auto
  wp_alloc hp as Hhp
  ipersist Hhp
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact http.handlerRegOk_ptr _ hp
  iintro !> %H %a %Rs %pats %hP
  iunfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  iapply (hServe H a Rs hp _ wi r R γk rd hP Hr.1) $$ Hpkg Hhp Hzl Hcl Hra Htk Hbody Hw Hhd %Hfl HRs

end proof

end EtcdGrove
end Perennial
