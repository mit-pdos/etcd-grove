/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/NewHealthHandler.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewHealthHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.getQuerySet
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.getSerializableFlag
public import Spec.encoding.json.MarshalHealth
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.Logger__Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

set_option maxHeartbeats 4000000 in
theorem etcdhttp.NewHealthHandler.wp_proof
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hWH : ∀ H : http.HttpNet GF, http.respWriteHeader_spec H)
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hCtx : http.ReqContextCtx_spec (GF := GF))
    (hQS : etcdhttp.getQuerySet.spec (GF := GF) (hG := hG))
    (hSF : etcdhttp.getSerializableFlag.spec (GF := GF) (hG := hG))
    (hMarshal : encoding.json.MarshalHealth.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG)) :
    etcdhttp.NewHealthHandler.spec (GF := GF) (hG := hG) := by
  intro _ _ _ H a Rs G pat lg hf Hpat Hproto
  wp_start as ⟨#Hlg, #Hf⟩
  unfold http.ReqContextCtx_spec at hCtx
  ihave Hi : (go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.etcdhttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.etcdhttpInit at Hi
  icases Hi with ⟨⟨%cs, #Hcs, #HCs⟩, ⟨%cf, #Hcf, #HCf⟩, -, -⟩
  iunfold prometheus.metric.counterSpec at HCs
  iunfold prometheus.metric.counterSpec at HCf
  icases HCs with ⟨#HCs, -⟩
  icases HCf with ⟨#HCf, -⟩
  iapply wp_fupd
  wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ lg with #lg
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ hfunc with #hfunc
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h
  iintro !> %pats
  unfold http.handlerFnFor
  iintro !> %wi %r %R %γk %rd #HR %Hroute #Hreq - - Hw Hhd %Hfl HRs
  have Hpath : R.path = pat := etcdhttp.path_of_muxRoute pats pat R Hpat Hroute.2
  obtain ⟨Hresp, Hrhdr⟩ := Hproto R Hpath
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Pjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #HR' := HR
  iunfold http.reqAt at HR'
  icases HR' with ⟨#HMeth, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · -- not a `GET`: `Allow` and a `405`
    try wp_auto
    wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm ⟨Hhm, Hhcl⟩
    wp_apply hHeaderSet hm [] $$ [$Hhm] as Hhm
    ihave Hhd := Hhcl $$ Hhm
    (try wp_auto)
    wp_apply hError H _ a R γk $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hresp γk _).1
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe Hhd
      ipureintro
      refine ⟨Hrhdr _ ?_, http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)⟩
      intro kv hkv; simp [http.hdrSet] at hkv; subst hkv; decide
    repeat (first
      | wp_apply hStr _ _ as %_ -
      | wp_apply hInt _ _ as %_ -
      | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
         isplitr
         · ipureintro; rfl
         iintro %fsl -)
      | wp_auto)
    wp_apply hWarn lg _ _ $$ []
    · iframe #
    (try wp_auto)
    iframe HRs
    unfold http.handlerDone
    ileft; iexists _, _; iexact Hw
  try wp_auto
  wp_apply hQS r R rd go!"exclude" $$ [] as %em Hem
  · iframe #
  (try wp_auto)
  wp_apply hSF r R rd $$ [$HR]
  (try wp_auto)
  wp_apply hCtx r R rd $$ [] as %ctx #Hctx
  · iframe #
  (try wp_auto)
  -- `h := hfunc(ctx, excludedAlarms, serializableFlag)`
  wp_bind (App (App (App (Val #hf) _) _) _)
  iunfold etcdhttp.healthHfuncOk at Hf
  iapply Hf $$ %γk %ctx %em %_ Hctx Hem HRs
  iintro %h HRs #Hv
  wp_auto
  wp_apply hMarshal h as %d Hd
  (try wp_auto)
  icases Hv with (⟨%hst, #HG⟩ | ⟨%hst, #HG⟩)
  · -- healthy: `WriteHeader(200)`, `Write(d)`
    simp only [hst, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply hWH H _ wi a R γk (W64 200) rfl $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hresp γk _).2.1; iexact HG
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe Hhd
      ipureintro
      exact ⟨Hrhdr _ (by intro kv hkv; cases hkv), http.respHdrsOk_nil⟩
    (try wp_auto)
    wp_apply hWrite H _ wi a R γk (some (W64 200)) [] d _ (DFrac.own 1) rfl $$ [$Hw $Hd]
      as %n %werr ⟨%k, -, Hw, -⟩
    · simp only [Option.getD_some, http.hdrsReady]
      isplitl
      · imodintro; iapply (Hresp γk _).2.1; iexact HG
      · itrivial
    (try wp_auto)
    repeat (first
      | wp_apply hStr _ _ as %_ -
      | wp_apply hInt _ _ as %_ -
      | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
         isplitr
         · ipureintro; rfl
         iintro %fsl -)
      | wp_auto)
    wp_apply hDebug lg _ _ $$ []
    · iframe #
    (try wp_auto)
    simp only [hst, decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply HCs
    (try wp_auto)
    iframe HRs
    unfold http.handlerDone
    ileft; iexists _, _; iexact Hw
  · -- unhealthy: `503`
    simp only [hst, decide_false, Bool.not_false, ↓reduceIte]
    wp_auto
    wp_apply (wp_bytes_to_string) $$ Hd as Hd
    (try wp_auto)
    wp_apply hError H _ a R γk $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hresp γk _).2.2; iexact HG
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe Hhd
      ipureintro
      exact ⟨Hrhdr _ (by intro kv hkv; cases hkv), http.respHdrsOk_nil⟩
    (try wp_auto)
    wp_apply (wp_bytes_to_string) $$ Hd as Hd
    repeat (first
      | wp_apply hStr _ _ as %_ -
      | wp_apply hInt _ _ as %_ -
      | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
         isplitr
         · ipureintro; rfl
         iintro %fsl -)
      | wp_auto)
    wp_apply hWarn lg _ _ $$ []
    · iframe #
    (try wp_auto)
    simp only [hst, decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_apply HCf
    (try wp_auto)
    iframe HRs
    unfold http.handlerDone
    ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
