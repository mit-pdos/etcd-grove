/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__RangeStream.lean`. Lean-first (no Rocq
counterpart); auth-mediation M3 (2026-11-21), over the trust boundary `EtcdServer.rangeStream`
(names only) and `doSerialize`'s spec; the model is `EtcdServer.Range`'s proof.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RangeStream
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__rangeStream
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__doSerialize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetKey
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetRangeEnd
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetRevision
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetLimit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetCountOnly
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Step
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.«attribute».String
public import Spec.go_opentelemetry_io.otel.«attribute».Int64
public import Spec.go_opentelemetry_io.otel.«attribute».Bool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamChunk
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.StreamErr

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- `get`'s triple: `err = s.rangeStream(ctx, r, rs)` (the trust boundary), at the check `HC` the
caller's chunks carry (`rangeStreamPassed`, persistent). -/
local macro "rs_get" : tactic => `(tactic| (
  wp_auto
  ihave #HrdF := Hrd
  iunfold isServerReadM at HrdF
  iunfold srvReadFieldsAtM at HrdF
  icases HrdF with ⟨%vR, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%F0, #HF0, -⟩, -⟩⟩
  wp_apply (hRS ctx2 _ trc r o _ Ψ Ξ F0 C) $$ [Hmr Hlr Hown0 HK Hlim Hrev HCur Htk]
    as %errv ⟨Hmr, Hlr, Htk, -, Hback, Hres⟩
  · iframe # Hmr Hlr Hown0 Htk
    isplitl [HK Hlim Hrev]
    · iunfold rangeRequestOwn
      isplitr
      · ipureintro; exact Hrn
      iexists ksl, esl, k, e, rev0, limit, order, target, ser, ko, co, minM, maxM, minC, maxC
      iframe HK Hlim Hrev
      iframe #
      ipureintro; exact ⟨Ho, Hkb, Hend⟩
    isplitr
    · ipureintro; exact Hvst
    isplitl [HCur]
    · iexact HCur
    iintro !> %osv %k %sv %c %resp HC0 Hch
    iapply HΨ $$ %F0 %osv %k %sv %c %resp HC0 Hch HC
  (try wp_auto)
  iapply HΦ'
  try simp only [mvcc.weakK_errIs]
  iexists errv
  iframe err Hmr Hlr Hback Htk
  icases Hres with (⟨%He, -⟩ | ⟨%He, #HeE, #HeR, -⟩ | HΞ)
  · ileft; ipureintro; exact He
  · iright; ileft; iframe HeE HeR; ipureintro; exact He
  · iright; iright; iexact HΞ))

set_option hygiene false in
/-- `doSerialize`'s reason (`HsW0`) as `rangeWhyOut` (`HsW`): the check's refusal at `n` or the
revision re-check (as `Range`'s). -/
local macro "rs_why" : tactic => `(tactic| (
  ihave %Hel := ownSlice_len _ _ _ $$ Hes
  have he : e = o.base.rangeEnd := by
    rw [Ho]; simp only [txn.rangeOpOf.proj_base]; exact apply.authEnd_eq esl e Hel.1 Hend
  ihave #HsW1 := rangeWhy_of_serialWhy s E.authMode n n (Nat.le_refl _) _ o e he
    (GoInterface.ok sei) (by intro h; cases h) $$ HsW0
  ihave #HsW : rangeWhyOut (GF := GF) s E.authMode n tok o (GoInterface.ok sei) mvcc.weakK.errIs $$ []
  · iapply rangeWhyOut_of_whyStopped s E.authMode n tok o _ mvcc.weakK.errIs $$ HsW1))

set_option hygiene false in
/-- From `doSerialize`'s result on: its error, or `rangeStream`'s. -/
local macro "rs_out" : tactic => `(tactic| (
  icases Hds with ⟨Hard, (⟨%Hs0, -, %errv, err, Hmr, Hlr, Hback, Htk, Hres⟩ |
    ⟨%Hs0, #HsE, HsW0, Hg⟩)⟩
  · subst Hs0
    wp_auto
    wp_apply HEnd
    (try wp_auto)
    iapply HΦ
    try simp only [mvcc.weakK_errIs]
    isplitl [Hmr Hlr Hrr Hard]
    · iunfold srvRdCall; iframe Hmr Hlr Hcal Hrr Hard
    iframe Hback Htk
    icases Hres with (%He | ⟨%He, #HeE, #HeR⟩ | HΞ)
    · ileft; ipureintro; exact He
    · iright; ileft
      iframe HeE
      isplitr
      · ipureintro; exact He
      iapply rangeWhyOut_of_rangeReadErr $$ HeR
    · iright; iright; iexact HΞ
  · cases serr with
    | nil => exact absurd rfl Hs0
    | ok sei =>
      rs_why
      ihave #HsE0 := apply.authChkErrIs_apply _ _ $$ HsE
      ihave #HsE1 := reqErrIs_apply mvcc.weakK _ $$ HsE0
      icases Hg with (⟨⟨err, Hmr, Hlr, HK, Hlim, Hrev, -, Htk⟩, -⟩ |
        ⟨%errv, err, Hmr, Hlr, Hback, Htk, -⟩)
      · wp_auto
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        try simp only [mvcc.weakK_errIs]
        isplitl [Hmr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hmr Hlr Hcal Hrr Hard
        isplitl [HK Hlim Hrev]
        · iunfold rangeRequestBack
          iexists ksl, rev0, limit
          iframe HK Hlim Hrev
        iframe Htk
        iright; ileft
        iframe HsE1 HsW
        ipureintro; intro h; cases h
      · wp_auto
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        try simp only [mvcc.weakK_errIs]
        isplitl [Hmr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hmr Hlr Hcal Hrr Hard
        iframe Hback Htk
        iright; ileft
        iframe HsE1 HsW
        ipureintro; intro h; cases h))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem EtcdServer.RangeStream.wp_proof [_root_.Perennial.errors.Assumptions]
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hAS : «attribute».String.spec (GF := GF) (hG := hG))
    (hAI64 : «attribute».Int64.spec (GF := GF) (hG := hG))
    (hAB : «attribute».Bool.spec (GF := GF) (hG := hG))
    (hGK : RangeRequest.GetKey.spec (GF := GF) (hG := hG))
    (hGE : RangeRequest.GetRangeEnd.spec (GF := GF) (hG := hG))
    (hGR : RangeRequest.GetRevision.spec (GF := GF) (hG := hG))
    (hGL : RangeRequest.GetLimit.spec (GF := GF) (hG := hG))
    (hGC : RangeRequest.GetCountOnly.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hET : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hStep : traceutil.Trace.Step.spec (GF := GF) (hG := hG))
    (hDS : EtcdServer.doSerialize.spec (GF := GF) (hG := hG))
    (hRS : EtcdServer.rangeStream.spec (GF := GF) (hG := hG)) :
    EtcdServer.RangeStream.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr c ctx cd tok r o rs Ψ Ξ ot te n C hany
  wp_start as ⟨#Hsrv, #Hrd, #HaLb, #Hpub, Hcall, #HrsC, #Hctx, Htk, #Hlib, #Hspc, #HtokC, #Hct, Hto, Hr, %Hvst,
    #Hsend, HCur, #HΨ⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨#Hread, #HisRead, #Hkvf, #HisKV, %Hkveq0, #Hlef, #Hle, #Hauf, #Hau, #Hlgf,
    #Hlgn, #Hwad, #Hterm, -, #Hainv, #Hkvi, -⟩
  ihave #HlgnO := zapLoggerOk_orNil _ $$ Hlgn
  iunfold srvRdCall at Hcall
  icases Hcall with ⟨Hmr, Hlr, #Hcal, Hrr, Hard⟩
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  iunfold rangeRequestOwn at Hr
  icases Hr with ⟨%Hrn, %ksl, %esl, %k, %e, %rev0, %limit, %order, %target, %ser, %ko, %co, %minM,
    %maxM, %minC, %maxC, HK, #Hks, #HE, #Hes, Hlim, Hrev, #Hord, #Htgt, #Hser, #Hko, #Hco, #HminM,
    #HmaxM, #HminC, #HmaxC, %Ho, %Hkb, %Hend⟩
  -- `ctx := rs.Context()`
  iunfold rangeStreamCtx at HrsC
  icases HrsC with ⟨%si, %Hsi, #HCtx⟩
  subst Hsi
  wp_auto
  wp_bind (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
  iapply HCtx
  · itrivial
  iintro !> -
  wp_auto
  -- the span's attributes
  wp_apply hGK r ksl (DFrac.own 1) $$ [HK] as HK
  · iframe #; iframe HK; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [Hks] as -
  · iexact Hks
  (try wp_auto)
  wp_apply hAS as %a1 -
  (try wp_auto)
  wp_apply hGE r esl $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [Hes] as -
  · iexact Hes
  (try wp_auto)
  wp_apply hAS as %a2 -
  (try wp_auto)
  wp_apply hGR r rev0 (DFrac.own 1) $$ [Hrev] as Hrev
  · iframe #; iframe Hrev; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAI64 as %a3 -
  (try wp_auto)
  wp_apply hGL r limit (DFrac.own 1) $$ [Hlim] as Hlim
  · iframe #; iframe Hlim; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAI64 as %a4 -
  (try wp_auto)
  wp_apply hGC r co $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAB as %a5 -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨-, -⟩
  (try wp_auto)
  wp_apply hWA as %opt -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨-, -⟩
  (try wp_auto)
  ihave #Hlib' := Hlib
  iunfold context.libCtxOk at Hlib'
  icases Hlib' with ⟨-, -, -, #HspV⟩
  ihave #HctxD : iprop(mvcc.txnCtx ctx cd ∨ srvCtxWeak ctx cd) $$ []
  · iright; iexact Hctx
  wp_apply (hTS tr ctx cd _ _) $$ [] as %ctx1 %sp ⟨-, #HwW1, #Hctr1, #Hmd1, #Hsp, -, -, #Hlibw, -⟩
  · iframe #
  ihave #Hctx1 := HwW1 $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
  iunfold trace.isSpanRaw at HspR
  icases HspR with ⟨%si', %Hsi', #HEnd, -, -⟩
  subst Hsi'
  (try wp_auto)
  -- the trace
  wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [Hks] as -
  · iexact Hks
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [Hes] as -
  · iexact Hes
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨Hfl, Hflc⟩
  (try wp_auto)
  -- the stream's context is a request context at `weakK` (`rpctypes`' no-leader error is `fmtErrorOk`)
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #HnlF := v3rpc.noLeader_fmtErrorOk $$ Hpr
  ihave #Hrq1 := mvcc.reqCtx_of_srvCtxWeak ctx1 cd $$ Hctx1 HnlF
  wp_apply hET ctx1 cd ot te w.lg _ _ $$ [Hto Hfl Hflc]
    as %ctx2 %trc ⟨⟨%Htrc, -⟩, Hown0, #Hct2, #Hmd2, %vs2, -, #Hrq2W, -, -, #Hlibw2⟩
  · iframe #
    isplitr
    · iapply Hctr1 $$ Hct
    iframe Hto
    iunfold traceutil.ownFields
    iexists _
    iframe Hfl Hflc
    ipureintro
    exact traceutil.fieldsWf_cons_string _ _ _
      (traceutil.fieldsWf_cons_string _ _ _ traceutil.fieldsWf_nil)
  ihave #HrqC2 := Hrq2W $$ %mvcc.weakK %false Hrq1
  ihave #HdaDS := mvcc.reqCtx_ctxDoneAny _ _ _ _ $$ HrqC2
  ihave #Hlib2 := Hlibw2 $$ Hlib1
  ihave #HtokC2 : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
  · ihave #Htok1 := auth.ctxToken_transfer_gate ρ.kv.au ctx ctx1 tok $$ [$Hmd1 $HtokC]
    iapply auth.ctxToken_transfer_gate ρ.kv.au ctx1 ctx2 tok $$ [$Hmd2 $Htok1]
  (try wp_auto)
  ipersist s
  ipersist r
  ipersist rs
  ipersist ctx
  have Hser : o.base.serializable = ser := by subst Ho; rfl
  ihave #HisRead' := HisRead
  iunfold isReadNotify at HisRead'
  ihave #HisW := HisRead' $$ %mvcc.weakK
  simp only [mvcc.weakK_tok]
  -- `if !r.Serializable { err := s.read.LinearizableReadNotify(ctx); trace.Step(..); if err != nil
  -- { return err } }`
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ trace_ptr ↦ trc ∗ srvReadReader s γr ∗ traceutil.ownTrace trc false ∗
        «$res0_ptr» ↦ GoInterface.nil ∗ levelTok v3rpc.ctxErrLvl) ∨
      (∃ rei : GoInterfaceOk, ⌜v = returnVal #()⌝ ∗ trace_ptr ↦ trc ∗ srvReadReader s γr ∗
        traceutil.ownTrace trc false ∗ reqErrIs mvcc.weakK (GoInterface.ok rei) ∗
        rangeWhyOut s E.authMode n tok o (GoInterface.ok rei) mvcc.weakK.errIs ∗
        «$res0_ptr» ↦ (GoInterface.ok rei : GoInterface) ∗ levelTok v3rpc.ctxErrLvl)))
    at next with [Hrr Hown0 trace «$res0» Htk]
  · cases ser
    · -- linearizable: the read index first
      (try wp_auto)
      iunfold srvReadReader at Hrr
      icases Hrr with ⟨%rd, #Hrd0, Hrr⟩
      icombine Hread Hrd0 gives %Hrdeq
      subst Hrdeq
      imod saved_pred_alloc (fun _ : List EntryModel => iprop(True : IProp GF)) DFrac.discard trivial
        with ⟨%g, #Hg⟩
      wp_apply HisW $$ %ctx2 %_ %c %g %(fun _ : List EntryModel => iprop(True : IProp GF)) [Hrr Htk]
        as %rerr ⟨Hrr, Htk, #HrE, -⟩
      · iframe #; iframe Hrr Htk
        iunfold kvDep; iright; ipureintro; rfl
      ihave Hrr : srvReadReader s γr $$ [Hrr]
      · iunfold srvReadReader; iexists _; iframe Hread Hrr
      (try wp_auto)
      wp_apply hStep trc false _ slice.nil $$ [$Hown0] as Hown0
      · iapply traceutil.ownFields_nil
      (try wp_auto)
      cases rerr with
      | ok rei =>
        wp_auto
        iright
        iexists rei
        isplitr
        · ipureintro; rfl
        ihave #HrQ : reqErrIs (GF := GF) mvcc.weakK (GoInterface.ok rei) $$ []
        · iapply reqErrIs_of_read
          simp only [mvcc.weakK_errIs]
          iexact HrE
        ihave #HrW : rangeWhyOut (GF := GF) s E.authMode n tok o (GoInterface.ok rei)
            mvcc.weakK.errIs $$ []
        · icases HrE with (⟨-, #Hrd1⟩ | #Hce)
          · iapply rangeWhyOut_read s E.authMode n tok o _ mvcc.weakK.errIs $$ Hrd1
          · iapply rangeWhyOut_ctxErr s E.authMode n tok o _ mvcc.weakK.errIs
            simp only [mvcc.weakK_errIs]
            iexact Hce
        iframe trace Hrr Hown0 HrQ HrW «$res0» Htk
      | nil =>
        wp_auto
        ileft
        isplitr
        · ipureintro; rfl
        iframe trace Hrr Hown0 «$res0» Htk
    · (try wp_auto)
      ileft
      isplitr
      · ipureintro; rfl
      iframe trace Hrr Hown0 «$res0» Htk
  iintro (⟨%Hv, trace, Hrr, Hown0, «$res0», Htk⟩ |
    ⟨%rei, %Hv, trace, Hrr, Hown0, #HrQ, #HrW, «$res0», Htk⟩)
  rotate_left
  · -- the read index's error: return it
    subst Hv
    wp_auto
    wp_apply HEnd
    (try wp_auto)
    iapply HΦ
    try simp only [mvcc.weakK_errIs]
    isplitl [Hmr Hlr Hrr Hard]
    · iunfold srvRdCall; iframe Hmr Hlr Hcal Hrr Hard
    isplitl [HK Hlim Hrev]
    · iunfold rangeRequestBack
      iexists ksl, rev0, limit
      iframe HK Hlim Hrev
    iframe Htk
    iright; ileft
    iframe HrQ HrW
    ipureintro; intro h; cases h
  subst Hv
  wp_auto
  -- (no-mode N3 m5a, 2026-12-06) one path at either auth setting `ρ.kv.au`: the store runs at
  -- `.on γa` (the proposer's view; the premise excludes `.any`)
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  obtain ⟨γa, hM⟩ : ∃ γa, E.authMode = .on γa := by
    cases hM : E.authMode with
    | offN γo => rw [apply.AEnv.authOn_eq, hM] at hEon; cases hEon
    | any => exact absurd hM hany
    | on γa => exact ⟨γa, rfl⟩
  -- the store's range check at the reader's lower bound `n`
  ihave #HaLbS := HaLb
  iunfold srvAuthLb at HaLb
  icases HaLb with ⟨%au, #Hauf2, #HLb⟩
  icombine Hauf Hauf2 gives %Hau2
  subst Hau2
  ihave #HLb' : iprop(□ ∀ n : Nat, auth.authPubLbM (.on γa) n -∗
      apply.isAuthStoreRangeLbR w.auth E.RD (.on γa) n) $$ []
  · iapply authStoreLbM_rangeR γa w.auth E.RD
    rw [← hM]; iexact HLb
  ihave #Hpub' : auth.authPubLbM (GF := GF) (.on γa) n $$ []
  · rw [← hM]; iexact Hpub
  ihave #Hau' := HLb' $$ %n Hpub'
  iunfold apply.isAuthStoreRangeLbR at Hau'
  icases Hau' with ⟨%aui, %Haui, #HIRP⟩
  iunfold apply.permCheck3LbR at HIRP
  have hDS := hDS s E ρ γr
  have hRS := hRS s E ρ γr mvcc.weakK
  simp only [mvcc.weakK_tok] at hRS
  wp_apply (hDS ctx2 tok _ _
    iprop(err_ptr ↦ GoInterface.nil ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗
      structFieldRef etcdserverpb.RangeRequest go!"Key" r ↦ ksl ∗
      structFieldRef etcdserverpb.RangeRequest go!"Limit" r ↦ limit ∗
      structFieldRef etcdserverpb.RangeRequest go!"Revision" r ↦ rev0 ∗ C none 0 false ∗
      levelTok v3rpc.ctxErrLvl)
    iprop(∃ errv : GoInterface, err_ptr ↦ errv ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗
      rangeRequestBack r ∗ levelTok v3rpc.ctxErrLvl ∗
      (⌜errv = GoInterface.nil⌝ ∨ (⌜errv ≠ GoInterface.nil⌝ ∗ reqErrIs mvcc.weakK errv ∗
        rangeReadErr errv mvcc.weakK.errIs) ∨
        ∃ resp : Loc, Ξ resp errv))
    (fun info => apply.rangeClassFrom E.authMode n info o)
    (fun info err => iprop(auth.permRefusalM E.authMode n info o.key e .read err ∨ auth.authStopped E.authMode err)) trc false n)
      $$ [err Hmr Hlr HK Hlim Hrev Hown0 Hard HCur Htk] as %serr Hds
  · iframe #
    isplitr
    · iintro %a %info %dq !> %Φ' ⟨Ha, Hard, ⟨err, Hmr, Hlr, HK, Hlim, Hrev, HCur, Htk⟩⟩ HΦ'
      wp_auto
      rw [Haui]
      (try wp_auto)
      wp_bind (App (App (App (Val _) (Val #a)) (Val #ksl)) (Val #esl))
      iapply HIRP $$ [Ha Hard]
      · iframe Ha Hks Hes Hard; ipureintro; exact Hkb
      inext
      iintro %perr ⟨Ha, -, -, Hard, #Hck⟩
      ihave ⟨#HpE1, #Hn, #Hor⟩ := apply.authCheckOut_split _ _ _ $$ Hck
      ihave #HpE0 : apply.authChkErrIs E.authMode perr $$ []
      · rw [hM]; iexact HpE1
      wp_auto
      iapply HΦ'
      iframe Ha Hard HpE0 err Hmr Hlr HK Hlim Hrev HCur Htk
      isplitr
      · iintro %Hpn
        subst Hpn
        ihave ⟨#Hpv, -⟩ := Hn $$ %rfl
        ihave %Hel := ownSlice_len _ _ _ $$ Hes
        unfold apply.rangeClassFrom
        iexists e
        isplitl []
        · ipureintro; rw [Ho]; simp only [txn.rangeOpOf.proj_base]
          exact apply.authEndOf_of_eq _ _ (apply.authEnd_eq esl e Hel.1 Hend)
        · rw [Ho, hM]; simp only [txn.rangeOpOf.proj_key]
          iexact Hpv
      · iintro %_
        rw [Ho, hM]; simp only [txn.rangeOpOf.proj_key]
        icases Hor with (⟨-, #Hpr⟩ | #Hs)
        · ileft; iexact Hpr
        · iright; iexact Hs
    isplitr
    · iintro !> %Φ' ⟨⟨err, Hmr, Hlr, HK, Hlim, Hrev, HCur, Htk⟩, Hown0, %infoc, #Hcls, #Hib⟩ HΦ'
      ihave #HC : rangeStreamPassed ρ.kv.au s E n tok o $$ []
      · iunfold rangeStreamPassed
        iexists infoc, n
        isplitr
        · ipureintro; exact Nat.le_refl _
        iframe Hcls Hib Hpub
      rs_get
    iframe
  rs_out

end proof

end EtcdGrove
end Perennial
