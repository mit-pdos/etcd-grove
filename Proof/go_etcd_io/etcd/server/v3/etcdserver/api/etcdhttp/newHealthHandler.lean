/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/newHealthHandler.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newHealthHandler
public import Spec.net.url.URL__Query
public import Perennial.Spec.fmt.Fprint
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

/-- The writer of a `200` for `fmt.Fprint`: what it writes is some body the protocol admits with `G true`. -/
private theorem write200 (H : http.HttpNet GF) (hW : http.respWrite_spec H) (a : GoString) (wi : GoInterfaceOk)
    (R : http.HReq) (γk : GName) (G : Bool → IProp GF)
    (h200 : ∀ w, □ G true ⊢ (H.proto a).resp R γk (W64 200) w) :
    □ G true ⊢ _root_.Perennial.fmt.writeSpec wi
      iprop(http.respWriter H (GoInterface.ok wi) a R γk none [] ∗ http.hdrsReady H (GoInterface.ok wi) a R none)
      (fun _ _ _ => iprop(∃ w, http.respWriter H (GoInterface.ok wi) a R γk (some (W64 200)) w)) := by
  unfold _root_.Perennial.fmt.writeSpec
  iintro #HG %sl %bs %Φ ⟨Hw, Hr⟩ Hsl HΦ
  iapply (hW _ wi a R γk none [] sl bs (DFrac.own 1) rfl) $$ [Hw Hr Hsl]
  · iframe Hw Hr Hsl
    simp only [Option.getD_none, List.nil_append]
    imodintro
    iapply h200
    iexact HG
  inext
  iintro %n %err ⟨%k, Hsl, Hw, -, -⟩
  iapply HΦ $$ Hsl
  simp only [Option.getD_none, List.nil_append]
  iexists _
  iexact Hw

set_option maxHeartbeats 4000000 in
theorem etcdhttp.newHealthHandler.wp_proof
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hQuery : net.url.URL.Query.spec (GF := GF) (hG := hG))
    (hFprint : fmt.Fprint.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    etcdhttp.newHealthHandler.spec (GF := GF) (hG := hG) := by
  intro _ _ _ H a Rs G pth pat lg hf Hpat Hproto
  wp_start as ⟨#Hlg, #Hf⟩
  iapply wp_fupd
  wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ path with #path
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
  ihave #Purl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  ihave #Pfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #HR' := HR
  iunfold http.reqAt at HR'
  icases HR' with ⟨#HMeth, ⟨%u, #HU, -, #HQ⟩, -⟩
  wp_auto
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
  -- `h := hfunc(r)`
  try wp_auto
  wp_bind (App (Val #hf) (Val _))
  iunfold etcdhttp.healthFnOk at Hf
  iapply Hf $$ %γk %r %R %rd %_ HR HRs
  iintro %h HRs #Hv
  wp_auto
  iunfold etcdhttp.healthVerdict at Hv
  icases Hv with (⟨%hst, #HG⟩ | ⟨%hst, #HG⟩)
  · -- success
    rw [hst]
    wp_auto
    wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm ⟨Hhm, Hhcl⟩
    wp_apply hHeaderSet hm [] $$ [$Hhm] as Hhm
    ihave Hhd := Hhcl $$ Hhm
    (try wp_auto)
    wp_apply hRespHeader _ wi _ rfl $$ [$Hhd] as %hm2 ⟨Hhm, Hhcl⟩
    wp_apply hHeaderSet hm2 _ $$ [$Hhm] as Hhm
    ihave Hhd := Hhcl $$ Hhm
    (try wp_auto)
    wp_apply (hQuery u DFrac.discard) $$ [] as %mp ⟨-, Hmp⟩
    · iframe #
    wp_apply (wp_map_lookup2 (K := GoString) (V := GoSlice) go.string) $$ Hmp as -
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    (try wp_auto)
    wp_apply hFprint _ _ _ _
        iprop(http.respWriter H (GoInterface.ok wi) a R γk none [] ∗ http.hdrsReady H (GoInterface.ok wi) a R none)
        iprop(True)
        (fun _ _ _ => iprop(∃ w, http.respWriter H (GoInterface.ok wi) a R γk (some (W64 200)) w))
        $$ [Hasl Hw Hhd] as %n1 %e1 ⟨-, -, %s1, %w1, Hw⟩
    · iframe #; iframe Hasl Hw
      isplitr
      · iapply (_root_.Perennial.fmt.printArgsOk_of_argsWf _ (.cons_string _ _ .nil))
      isplitl [Hhd]
      · simp only [http.hdrsReady]
        iexists _; iframe Hhd
        ipureintro
        refine ⟨Hrhdr _ ?_, http.respHdrsOk_hdrSet _ _ _ (http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil
          (by decide) (by decide)) (by decide) (by decide)⟩
        intro kv hkv
        have e : http.hdrSet (http.hdrSet [] go!"Content-Type" go!"text/plain; charset=utf-8")
          go!"X-Content-Type-Options" go!"nosniff" = [(go!"Content-Type", go!"text/plain; charset=utf-8"),
          (go!"X-Content-Type-Options", go!"nosniff")] := by decide
        rw [e] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> decide
      iexists wi
      isplitr
      · ipureintro; rfl
      iapply (write200 H (hWrite H) a wi R γk (G γk) (fun w => (Hresp γk w).2.1)) $$ HG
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
    iframe HRs
    unfold http.handlerDone
    ileft; iexists _, _; iexact Hw
  · -- failure: `503`
    rw [hst]
    wp_auto
    wp_apply hError H _ a R γk $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hresp γk _).2.2; iexact HG
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe Hhd
      ipureintro
      exact ⟨Hrhdr _ (by intro kv hkv; cases hkv), http.respHdrsOk_nil⟩
    repeat (first
      | wp_apply hStr _ _ as %_ -
      | wp_apply hInt _ _ as %_ -
      | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
         isplitr
         · ipureintro; rfl
         iintro %fsl -)
      | wp_auto)
    wp_apply hErr lg _ _ $$ []
    · iframe #
    (try wp_auto)
    iframe HRs
    unfold http.handlerDone
    ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
