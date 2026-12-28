/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/readCheck.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.readCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkRange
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
    (hCheck : etcdhttp.checkRange.spec (GF := GF) (hG := hG))
    (hAuthStore : EtcdServer.AuthStore.spec (GF := GF) (hG := hG))
    (hWithRoot : auth.authStore.WithRoot.spec (GF := GF) (hG := hG))
    (hWithRootOn : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG)) :
    etcdhttp.readCheck.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr fl serializable
  wp_start as #Hs
  ihave #Hs' := Hs
  iunfold etcdhttp.healthReadSrv at Hs'
  icases Hs' with ⟨#Hreq, #Hrd, #Halb, -, -, -⟩
  ihave #Pauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave ⟨%stl, #Hast, #HWR⟩ := etcdhttp.healthReadSrv_withRoot hWithRoot hWithRootOn s E ρ γr fl $$ []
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
  iintro !> %ctx %γg %nv %c %Q %F %Ψ !> ⟨#Hctx, Hcall, #Hdep, #HF⟩ HΨ
  iapply wp_fupd
  wp_auto
  wp_apply hAuthStore s (auth.authIface stl) $$ []
  · iframe #
  (try wp_auto)
  ihave ⟨HRD, Hback⟩ := etcdhttp.healthCall_rd s E γr c fl γg nv $$ Hcall
  wp_apply HWR $$ %ctx [HRD] as %rctx ⟨HRD, #Hrctx⟩
  · iframe HRD; iexact Hctx
  ihave Hcall := Hback $$ HRD
  (try wp_auto)
  wp_apply hCheck rctx s E ρ γr fl serializable γg nv c Q F $$ [$Hcall] as %err ⟨Hcall, #Hout⟩
  · iframe Hs Hrctx HF
    iExactEq Hdep; rfl
  (try wp_auto)
  imodintro
  iapply HΨ
  iframe Hcall
  iexact Hout

end proof

end EtcdGrove
end Perennial
