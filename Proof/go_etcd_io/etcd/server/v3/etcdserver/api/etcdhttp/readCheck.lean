/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/readCheck.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.readCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Range
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthRoot
public import Proof.go_etcd_io.etcd.server.v3.auth.WhyDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.readCheck.wp_proof
    (hRange : EtcdServer.Range.spec (GF := GF) (hG := hG))
    (hAuthStore : EtcdServer.AuthStore.spec (GF := GF) (hG := hG))
    (hWithRoot : auth.authStore.WithRoot.spec (GF := GF) (hG := hG))
    (hWithRootOn : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG)) :
    etcdhttp.readCheck.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr serializable
  wp_start as #Hs
  ihave #Hs' := Hs
  iunfold etcdhttp.healthReadSrv at Hs'
  icases Hs' with ⟨#Hreq, #Hrd, #Halb, -, -, -⟩
  ihave #Pauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave ⟨%stl, #Hast, #HWR⟩ := etcdhttp.healthReadSrv_withRoot hWithRoot hWithRootOn s E ρ γr $$ []
  · iframe #
  ihave %hon := isServerReadM_authOn _ s E γr $$ Hrd
  have hany : E.authMode ≠ .any := by obtain ⟨γa, h⟩ := hon; rw [h]; intro h'; cases h'
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ srv with #srv
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ serializable with #serializable
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h
  iintro !> %ctx %c %Q %F %Ψ !> ⟨#Hctx, Hcall, #Hdep, #HF⟩ HΨ
  iapply wp_fupd
  wp_auto
  wp_apply hAuthStore s (auth.authIface stl) $$ []
  · iframe #
  (try wp_auto)
  ihave ⟨HRD, Hback⟩ := srvRdCall_rd s E γr c $$ Hcall
  wp_apply HWR $$ %ctx [HRD] as %rctx ⟨HRD, #Hrctx⟩
  · iframe HRD; iexact Hctx
  ihave Hcall := Hback $$ HRD
  (try wp_auto)
  imod etcdhttp.healthReqIs_alloc «$a1_ptr» _ serializable rfl $$ [$«$a1»] with ⟨#Hreqis, #HreqC⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub0
  ihave ⟨⟨%cd1, #Hisc⟩, #Hlib, #Htr⟩ := etcdhttp.healthCtx_range rctx $$ []
  · iframe #
  ihave ⟨%tok, #Htok⟩ := auth.ctxToken_of_libCtxOk rctx $$ Hlib
  ihave #HtokN : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok rctx) tok) $$ []
  · iintro !> -; iexact Htok
  wp_apply (hRange s E ρ γr c rctx cd1 tok «$a1_ptr» (etcdhttp.healthOp serializable) none false Q F 0 hany)
      $$ [Hcall] as %resp %err ⟨Hcall, Hout⟩
  · iframe Hcall
    iframe Hreq Hrd Halb Hpub0 Hisc Hlib HtokN Htr Hreqis HreqC HF
    isplitl []; · iunfold traceutil.ownTraceOpt; itrivial
    isplitl []; · ipureintro; exact etcdhttp.healthOp_sortTarget serializable
    iExactEq Hdep; rfl
  icases Hout with (⟨⟨%he, -⟩, -, Hok⟩ | ⟨⟨-, %he⟩, -, -, -, #Hw, -⟩)
  · subst he
    ihave #Hok' := etcdhttp.healthReadOk_of s E _ γr c F serializable resp Q $$ Hrd Hok
    (try wp_auto)
    imodintro
    iapply HΨ
    iframe Hcall
    ileft; iframe Hok'
    ipureintro; rfl
  · (try wp_auto)
    imod etcdhttp.healthRead_err s E ρ γr 0 tok serializable err he $$ Hs Hw with #He
    imodintro
    iapply HΨ
    iframe Hcall
    iright; iexact He

end proof

end EtcdGrove
end Perennial
