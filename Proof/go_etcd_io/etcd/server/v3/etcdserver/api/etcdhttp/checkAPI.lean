/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/checkAPI.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkAPI
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkRange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthRoot
public import Proof.go_etcd_io.etcd.server.v3.auth.WhyDefs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Config
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Debug
public import Perennial.Spec.context.WithTimeout
public import Perennial.Spec.fmt.Sprintf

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

/-- The pieces of `"RANGE ERROR:%s"`. -/
abbrev etcdhttp.rangeErrPieces : List _root_.Perennial.fmt.Piece :=
  [.lit go!"RANGE ERROR:", .dir none _root_.Perennial.fmt.verb_s]

theorem etcdhttp.checkAPI.wp_proof
    (hCheck : etcdhttp.checkRange.spec (GF := GF) (hG := hG))
    (hAuthStore : EtcdServer.AuthStore.spec (GF := GF) (hG := hG))
    (hWithRoot : auth.authStore.WithRoot.spec (GF := GF) (hG := hG))
    (hWithRootOn : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG))
    (hConfig : EtcdServer.Config.spec (GF := GF) (hG := hG))
    (hReqTimeout : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hWithTimeout : _root_.Perennial.context.WithTimeout.spec (GF := GF) (hG := hG))
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG)) :
    etcdhttp.checkAPI.spec (GF := GF) (hG := hG) := by
  intro ctx lg s E ρ γr fl serializable γg nv c Q F
  wp_start as ⟨#Hlg, #Hs, #Hctx, Hcall, #Hdep, #HF⟩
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
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave ⟨%cfg, #Hcfg⟩ : ∃ cfg : go_etcd_io.etcd.server.v3.config.ServerConfig, srvCfgAddr s ↦□ cfg $$ []
  · iunfold isServerReadM at Hrd
    icases Hrd with ⟨%w, #Hw⟩
    iunfold srvReadFieldsAtM at Hw
    icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hro, -⟩
    iunfold srvStatusRO at Hro
    icases Hro with ⟨#Hc, -⟩
    iexact Hc
  wp_auto
  wp_apply hConfig s _ cfg $$ [] as -
  · iframe #
  (try wp_auto)
  wp_apply hAuthStore s (auth.authIface stl) $$ []
  · iframe #
  (try wp_auto)
  ihave ⟨HRD, Hback⟩ := etcdhttp.healthCall_rd s E γr c fl γg nv $$ Hcall
  wp_apply HWR $$ %ctx [HRD] as %rctx ⟨HRD, #Hrctx⟩
  · iframe HRD; iexact Hctx
  ihave Hcall := Hback $$ HRD
  (try wp_auto)
  iStructNamed cfg
  ipersist ElectionTicks
  ipersist TickMs
  wp_apply hReqTimeout cfg_ptr cfg.ElectionTicks' cfg.TickMs' $$ [] as %d -
  · iframe #
  (try wp_auto)
  ihave #Hctx' := Hrctx
  iunfold etcdhttp.healthCtx at Hctx'
  icases Hctx' with ⟨⟨%cd, #Hcd⟩, -⟩
  wp_apply hWithTimeout rctx cd d $$ [] as %cctx' %γ' %cancel %dl ⟨#Hcancel, #Hcc, #Hfrom⟩
  · iframe #
  ihave #Hctx2 := etcdhttp.healthCtx_from rctx cctx' _ $$ [$Hrctx $Hcc $Hfrom]
  (try wp_auto)
  wp_apply hCheck cctx' s E ρ γr fl serializable γg nv c Q F $$ [$Hcall] as %err ⟨Hcall, #Hout⟩
  · iframe Hs Hctx2 HF
    iExactEq Hdep; rfl
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  icases Hout with (⟨%he, #Hok'⟩ | #He)
  · subst he
    (try wp_auto)
    wp_apply hDebug lg _ _ $$ []
    · iframe Hlg
    (try wp_auto)
    iapply HΦ
    iframe Hcall
    ileft; iframe Hok'
    ipureintro; rfl
  · ihave %he : ⌜err ≠ GoInterface.nil⌝ $$ []
    · iunfold etcdhttp.healthReadErr at He
      icases He with ⟨%he, -⟩
      ipureintro; exact he
    ihave %hb : ⌜serializable = false ∨ fl = true⌝ $$ []
    · iunfold etcdhttp.healthReadErr at He
      icases He with ⟨-, (⟨%h, -⟩ | ⟨%h, -⟩)⟩ <;> ipureintro
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl he
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr; · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    (try wp_auto)
    wp_apply (hSprintf go!"RANGE ERROR:%s" etcdhttp.rangeErrPieces _ [_]
        [.method fun _ => True] _ (by fmt_encode) (by fmt_fits)) $$ [$Hsl] as %msg ⟨-, -, %hout⟩
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl
      · iapply etcdhttp.healthReadErr_isArg fl serializable ei
        iframe Perr Pauth He
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
    (try wp_auto)
    wp_apply hError (GoInterface.ok ei) as %fld -
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr; · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    (try wp_auto)
    wp_apply hWarn lg _ _ $$ []
    · iframe Hlg
    (try wp_auto)
    iapply HΦ
    iframe Hcall
    iright
    ipureintro
    refine ⟨hb, ?_⟩
    cases hout with
    | lit _ _ _ out _ => exact ⟨out, rfl⟩

end proof

end EtcdGrove
end Perennial
