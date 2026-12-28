/-
Proof of `Spec/go_etcd_io/etcd/client/v3/watcher__Watch.lean` (the watch slice's unit W-C).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.watcher__Watch
public import Spec.go_etcd_io.etcd.client.v3.watcher__newWatcherGRPCStream
public import Spec.go_etcd_io.etcd.client.v3.streamKeyFromCtx
public import Spec.go_etcd_io.etcd.client.v3.OpWatch
public import Proof.go_etcd_io.etcd.client.v3.WatchApiLemmas
public import Proof.go_etcd_io.etcd.client.v3.WatchFire
public import Proof.go_etcd_io.etcd.client.v3.WatchCompl

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 0 in
/-- **`Watch`'s proof, at a first firing `σ0` of the read update and either element** (#92 watchdist S3, option C):
`watcher.Watch.spec`'s triple over `isClientWatcherR` with `□ Q σ0` in place of the firing capability, its channel's
element `outcElem d` (`d = false`: the in-process element; `d = true`: `Watch_dist`'s, `watchStateElemPD` with no
row) at the watch's names, its second cursor as the cursor. `wp_proof` and `wp_proofD` are this. -/
theorem watcher.Watch.wp_proofCore
    (wp_OpWatch : OpWatch.spec (GF := GF) (hG := hG))
    (wp_key : streamKeyFromCtx.spec (GF := GF) (hG := hG))
    (wp_newStream : watcher.newWatcherGRPCStream.spec (GF := GF) (hG := hG)) (d : Bool)
    (Rw : GoString → GoString → IProp GF) :
    ∀ (w : Loc) (V : WEnv GF) (γ : KVNames) (ctx : GoInterfaceOk)
      (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd) (key : GoString) (opts_sl : GoSlice)
      (opts : List (OpFull → OpFull)) (rev : w64) (Q : KVState → IProp GF) (n : Nat) (σ0 : KVState),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClientWatcherR V w ∗ ⌜V.kst = γ.st⌝ ∗
        EtcdGrove.context.watchCtx ctx ctx_desc ∗ metadata.outMD ctx om ∗ optsAt opts_sl opts ∗
        ⌜(opWatchModel key opts).isRangeWatchP rev = true ∧ ¬ opWatchPanics key opts ∧
          1 ≤ sint.Z rev ∧ watchSizeOk (opWatchModel key opts)⌝ ∗
        wsPre d V om n Rw ∗
        □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∗ □ Q σ0 }}
      (App (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty @!!
          go!"Watch")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
    {{ (ch : Loc) (γw : EtcdWatchNames), RET #ch;
        isSpsc γw.spsc ch (outcElem d V.kv γw (opWatchModel key opts).watchNorm Q
          (if d then iprop(□ Rw (opWatchModel key opts).key (opWatchModel key opts).base.rangeEnd)
          else iprop(□ (⌜V.nm = 1⌝ → watchCheckOk (V.mem 0).2.tag (V.mem 0).2.s V.conn
            om n (opWatchModel key opts).key (opWatchModel key opts).base.rangeEnd))))
          (fun _ => iprop(True)) ∗
        spscConsumer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListIdxOwn γw.cur2 0 (rev - W64 1) }} := by
  intro w V γ ctx cs om key sl gs rev Q n σ0
  wp_start as ⟨#Hw, %Hkst, #Hctx, #Hom, #Hopts, %Hreq, #Hbound, #Hau, #HQ0⟩
  obtain ⟨Hrw, Hnp, Hrev1, Hsz⟩ := Hreq
  have Hrev : 0 ≤ sint.Z rev := by omega
  -- (G2) the watch's events are of its range with an empty key read as `"\x00"`, which the
  -- server registers exactly
  have hcpl : cplCond true (opWatchModel key gs).watchNorm rev = true := by
    rw [cplCond_iff]
    refine ⟨rfl, rangeExact_of_ne _ _ (OpFull.watchNorm_key_ne _), ?_⟩
    intro h; rw [h] at Hrev1; simp at Hrev1
  have HrwN : (opWatchModel key gs).watchNorm.isRangeWatchP rev = true := by
    rw [isRangeWatchP_watchNorm]; exact Hrw
  have HnpN : ¬ (opWatchModel key gs).watchNorm.watchPanics := by
    rw [OpFull.watchNorm_watchPanics]; exact Hnp
  have HbaseN := OpFull.watchNorm_base (opWatchModel key gs)
  ihave #Hsrd : startOk V true rev $$ []
  · unfold startOk; itrivial
  ihave #Hw' := Hw
  iunfold isClientWatcherR at Hw'
  icases Hw' with ⟨%callSl, %vs, %Hwnn, #Hrem, #Hco, #Hvs, #Hok, #Hlg, #Hmu, #Hf, #Hlgok, %Hlgb⟩
  wp_auto
  wp_apply wp_OpWatch key sl gs $$ [] as %op #Hop
  · iframe #; ipureintro; exact Hnp
  iunfold opFullAt at Hop
  icases Hop with ⟨#Hopat, #Hkeysl, %Hof, #Hvalsl, #Hsort⟩
  iunfold opAt at Hopat
  icases Hopat with ⟨%Hfields, #Hendsl⟩
  have Hrw' := Hrw
  unfold OpFull.isRangeWatchP at Hrw'
  simp only [decide_eq_true_eq] at Hrw'
  obtain ⟨Ht1, Hrv⟩ := Hrw'
  have Hpk : (opWatchModel key gs).base.prevKV = (opWatchModel key gs).watchNorm.base.prevKV :=
    (watchNorm_prevKV _).symm
  -- (I-W, #101 item 11) the request's `fragment`, the op's (`WithFragment`)
  have Hfrn : (opWatchModel key gs).base.fragment = (opWatchModel key gs).watchNorm.base.fragment := by
    rw [OpFull.watchNorm_base]
  obtain ⟨-, Hfpk, -, -, -, -, -, -, Hffr, Hfcn, Hffp, Hffd, Hfrev, -, Hfpn⟩ := Hfields
  -- the request's filter types (I-W, `watch.go:307-313`): `NOPUT` for `filterPut`, then `NODELETE`
  -- for `filterDelete` (`opFilterTypes`)
  rw [Hffp]
  ihave Hfn := ownSlice_nil (GF := GF) (V := w32) (DFrac.own 1)
  ihave Hfc := ownSliceCap_nil (GF := GF) (V := w32)
  rw [show zero_val GoSlice = slice.nil from rfl]
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ fsl : GoSlice,
      "filters" ∷ filters_ptr ↦ fsl ∗
      "Hfsl" ∷ fsl ↦* (if (opWatchModel key gs).base.filterPut then [W32 0] else ([] : List w32)) ∗
      "Hfcap" ∷ ownSliceCap w32 fsl (DFrac.own 1))) $$ [filters Hfn Hfc]
  · cases (opWatchModel key gs).base.filterPut
    · wp_auto
      isplitr
      · itrivial
      iexists slice.nil
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe filters Hfn Hfc
    · wp_auto
      wp_apply wp_slice_literal (V := w32) (l := [W32 0])
      isplitr
      · ipureintro; rfl
      iintro %zsl ⟨Hz, -⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [Hz] as %s1 ⟨Hs1, Hc1, -⟩
      · iframe Hfn Hfc
        iexact Hz
      (try wp_auto)
      isplitr
      · itrivial
      iexists s1
      simp only [↓reduceIte, List.nil_append]
      iframe
  iintro %v ⟨%Hv, %fsl0, filters, Hfsl, Hfcap⟩
  subst Hv
  wp_auto
  rw [Hffd]
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ fsl : GoSlice,
      "filters" ∷ filters_ptr ↦ fsl ∗
      "Hfsl" ∷ fsl ↦* opFilterTypes (opWatchModel key gs) ∗
      "Hfcap" ∷ ownSliceCap w32 fsl (DFrac.own 1))) $$ [filters Hfsl Hfcap]
  · unfold opFilterTypes
    cases (opWatchModel key gs).base.filterDelete
    · wp_auto
      isplitr
      · itrivial
      iexists fsl0
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      iframe
    · wp_auto
      wp_apply wp_slice_literal (V := w32) (l := [W32 1])
      isplitr
      · ipureintro; rfl
      iintro %zsl ⟨Hz, -⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [$Hfsl $Hfcap $Hz] as %s2 ⟨Hs2, Hc2, -⟩
      (try wp_auto)
      isplitr
      · itrivial
      iexists s2
      simp only [↓reduceIte]
      iframe
  iintro %v ⟨%Hv, %fsl, filters, Hfsl, -⟩
  subst Hv
  ipersist Hfsl
  wp_auto
  wp_apply wp_bytes_to_string op.key' (opWatchModel key gs).key DFrac.discard $$ [$Hkeysl] as -
  wp_apply wp_bytes_to_string op.end' (opWatchModel key gs).base.rangeEnd DFrac.discard $$ [$Hendsl] as -
  wp_apply chan.wp_make2 (V := Loc) (W64 1) as %retc %γret ⟨#Hretc, %Hcap, Hreto⟩
  · ipureintro; word
  -- the watch's values: its events' range, the request's own key and range end, the bound
  let P0 : WsPrm GF := ⟨(opWatchModel key gs).watchNorm, rev, ctx, cs, (opWatchModel key gs).key,
    (opWatchModel key gs).base.rangeEnd, op.createdNotify', op.progressNotify',
    op.watchBufLogEnabled', fsl, retc, γret, null, ⟨⟨γret, 0, 0⟩, 0, 0, false⟩, null,
    null, ⟨γret, 0, 0⟩, 0, 0, 0, true, 0, γ, Q, n, (if d then n else V.bdOf n), om, d, Rw⟩
  imod wsBdOk_of_pre V P0 rfl $$ Hbound with #Hbd
  -- the spec's row is the watch's (`wsRow_eq`; a table client's, the caller's `Rw`)
  have hrow : (if d then iprop(□ Rw (opWatchModel key gs).key (opWatchModel key gs).base.rangeEnd)
      else iprop(□ (⌜V.nm = 1⌝ → watchCheckOk (V.mem 0).2.tag (V.mem 0).2.s V.conn
      om n (opWatchModel key gs).key (opWatchModel key gs).base.rangeEnd))) =
      wsRow (GF := GF) V P0 := by
    unfold wsRow; cases d <;> rfl
  imod start_bag (retcP V d (opWatchModel key gs).watchNorm rev true Q (wsRow V P0)) _ retc γret
    (by trivial) $$ Hretc Hreto with #Hbret
  irename ctx => Hctxp
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hwrnn⟩
  iStructNamed «$r0»
  irename : iprop("_" ∷ True) => Hjunk
  iclear Hjunk
  ipersist ctx
  ipersist key
  ipersist end'
  ipersist rev
  ipersist createdNotify
  ipersist progressNotify
  ipersist fragment
  ipersist watchBufLogEnabled
  ipersist filters
  ipersist prevKV
  ipersist retc
  have HrevEq : op.rev' = rev := Hfrev.trans Hrv
  rw [HrevEq] at *
  rw [Hffr, Hfrn] at *
  rw [Hfpk, Hpk] at *
  ihave #HreqP : reqP V (streamKeyOf om)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.watchRequest.ty)
      #«$r0_ptr») $$ []
  · unfold reqP
    ileft
    iexists «$r0_ptr», P0
    isplitr
    · ipureintro; exact ⟨rfl, Hwrnn⟩
    unfold wrRO
    iframe #
    isplitr
    · have hfl : opFilterTypes P0.o = opFilterTypes (opWatchModel key gs) :=
        watchNorm_opFilterTypes _
      rw [hfl]; iexact Hfsl
    isplitr
    · ipureintro
      refine ⟨HrwN, HnpN, Hrev, (OpFull.watchNorm_key _).symm, by rw [HbaseN], ?_, ?_, ?_⟩
      · rw [HbaseN]; exact Hfcn
      · rw [HbaseN]; exact Hfpn
      · show (opWatchModel key gs).key.length + (opWatchModel key gs).base.rangeEnd.length ≤ 2 ^ 30
        exact Hsz
    isplitr
    · unfold wsAu; iframe Hau; iexists σ0; iexact HQ0
    isplitr
    · ipureintro; exact ⟨Hkst.symm, hcpl⟩
    ipureintro; rfl
  wp_apply wp_key ctx cs om
  · iframe #
  ihave Hinv : iprop(∃ (b : Bool) (cc : Loc), "ok" ∷ ok_ptr ↦ b ∗
      "closeCh" ∷ closeCh_ptr ↦ cc ∗
      "Hcc" ∷ closeChRes d V.kv (opWatchModel key gs).watchNorm Q (wsRow V P0) rev
        (cplCond true (opWatchModel key gs).watchNorm rev) cc) $$ [ok closeCh]
  · iexists false, _
    iframe
    unfold closeChRes
    ileft; ipureintro; rfl
  wp_for
  icases Hinv with ⟨%b, %cc, ok, closeCh, Hcc⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HR⟩
  iunfold watcherMu at HR
  icases HR with ⟨%m, Hst, HM⟩
  wp_auto
  icases HM with (%Hnil | ⟨%M, HM, #HMs⟩)
  · subst Hnil
    simp only [show (null : Loc) = map.nil from rfl, _root_.decide_true]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hst]
    · inext; unfold watcherMu; iexists map.nil; iframe Hst; ileft; ipureintro; rfl
    wp_apply chan.wp_make1 (V := go_etcd_io.etcd.client.v3.WatchResponse) as %ch %γch ⟨#Hch, %-, Hcho⟩
    imod watch_spsc_alloc d V.kv (opWatchModel key gs).watchNorm Q (wsRow V P0) rev
      (cplCond true (opWatchModel key gs).watchNorm rev) ch γch $$ Hch [Hcho]
      with ⟨%γw, #Hs, Hp, -, Hc, #Hi0, #Hi02, %Hc2⟩
    · ileft; iexact Hcho
    wp_apply wp_spsc_close γw.spsc ch _ (fun _ => iprop(True)) [] $$ [$Hs $Hp]
    wp_for_post
    iapply HΦ
    rw [hrow]
    iframe Hc
    iframe #
  by_cases hm : m = map.nil
  · simp only [hm, _root_.decide_true]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hst HM]
    · inext; unfold watcherMu; iexists map.nil; iframe Hst; iright; iexists M; iframe HM; iframe #
    wp_apply chan.wp_make1 (V := go_etcd_io.etcd.client.v3.WatchResponse) as %ch %γch ⟨#Hch, %-, Hcho⟩
    imod watch_spsc_alloc d V.kv (opWatchModel key gs).watchNorm Q (wsRow V P0) rev
      (cplCond true (opWatchModel key gs).watchNorm rev) ch γch $$ Hch [Hcho]
      with ⟨%γw, #Hs, Hp, -, Hc, #Hi0, #Hi02, %Hc2⟩
    · ileft; iexact Hcho
    wp_apply wp_spsc_close γw.spsc ch _ (fun _ => iprop(True)) [] $$ [$Hs $Hp]
    wp_for_post
    iapply HΦ
    rw [hrow]
    iframe Hc
    iframe #
  simp only [hm, _root_.decide_false]
  wp_auto
  wp_apply wp_map_lookup1 go.string go_etcd_io.etcd.client.v3.watchGRPCStream.ty.PointerType m M
    (streamKeyOf om) (DFrac.own 1) $$ [$HM] as HM
  wp_join iprop(∃ (G : WgsPrm GF) (M' : GMap GoString Loc), wgs_ptr ↦ G.wgs ∗ m ↦$ M' ∗
      (□ [∗map] k ↦ x ∈ M', ∃ G' : WgsPrm GF, ⌜G'.wgs = x ∧ G'.w = w ∧
        streamKeyOf G'.omd = k⌝ ∗ wgsGuard V G' callSl) ∗
      ⌜G.w = w ∧ streamKeyOf G.omd = (streamKeyOf om)⌝ ∗
      isWGS V G callSl ∗ w_ptr ↦ w ∗ ctx_ptr ↦ GoInterface.ok ctx ∗
      ctxKey_ptr ↦ (streamKeyOf om) ∗ watcherF w go!"streams" ↦ m)
    with [wgs HM w Hctxp ctxKey Hst] as ⟨%G, %M', wgs, HM, #HMs', %HGw, #HG, w, Hctxp, ctxKey, Hst⟩
  · wp_apply wp_newStream V w ctx cs om $$ [] as %wgs' ⟨%G, %callSl', %HGeq, #Hco', #HG, %HGo⟩
    · iframe #
    icombine Hco Hco' gives %Hcs
    obtain ⟨-, rfl⟩ := Hcs
    wp_apply wp_mapInsert go.string m M (streamKeyOf om) wgs' $$ [$HM] as HM
    have HGk : streamKeyOf G.omd = (streamKeyOf om) := by
      rw [HGo.1]
    wp_join_done
    iexists G, _
    iframe
    rw [← HGeq.1]
    iframe
    iframe #
    isplitr
    · iintro !>
      iapply BigSepM.bigSepM_insert_elim $$ [] HMs
      iexists G
      ihave #HGg := wgsGuard_intro V G callSl $$ HG
      iframe #
      ipureintro; exact ⟨rfl, HGeq.2, HGk⟩
    ipureintro; exact ⟨HGeq.2, HGk⟩
  · cases h : M !! (streamKeyOf om) with
    | none => exact absurd (by simp [h]; rfl) Hif
    | some x =>
      simp only [h, Option.getD_some] at Hif ⊢
      ihave ⟨%G, %HGx, #HGg⟩ := BigSepM.bigSepM_lookup h $$ HMs
      ihave #HG := wgsGuard_elim V G callSl $$ [$Hf $HGg]
      iexists G, M
      rw [HGx.1]
      iframe
      iframe #
      ipureintro; exact HGx.2
  obtain ⟨HGw, HGk⟩ := HGw
  -- (G2) the request is at the stream's key
  ihave #HreqG : reqP V (streamKeyOf G.omd)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.watchRequest.ty)
      #«$r0_ptr») $$ []
  · rw [HGk]; iexact HreqP
  iunfold isWGS at HG
  icases HG with ⟨%Hgnn, #Hcv, #Hsf, #Hlg', #Howner, #Hremote, #Hcallo, #Hgctx, #Hckey, #Hcancel,
    #Hreqc, #Hrespc, #Hdonec, #Herrc, #Hclosingc, #Hglg, #HisCtx, #Hcspec, #Hbreq, #Hberr, #Hbcl,
    #Hbdone, -⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hst HM]
  · inext
    unfold watcherMu
    iexists m
    iframe Hst
    iright
    iexists M'
    iframe HM
    iframe #
  wp_join iprop(∃ (cc' : Loc) (γw : EtcdWatchNames), closeCh_ptr ↦ cc' ∗
      isSpsc γw.spsc cc' (outcElem d V.kv γw (opWatchModel key gs).watchNorm Q (wsRow V P0))
        (fun _ => iprop(True)) ∗
      spscProducer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListAuthOwn γw.cur 1 [rev - W64 1] ∗
      spscConsumer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListIdxOwn γw.cur 0 (rev - W64 1) ∗ monoListIdxOwn γw.cur2 0 (rev - W64 1) ∗
      ⌜γw.cur2 = γw.cur ∧ γw.cpl = cplCond true (opWatchModel key gs).watchNorm rev⌝)
    with [closeCh Hcc] as ⟨%cc', %γw, closeCh, #Hs, Hp, Ha, Hc, #Hi0, #Hi02, %Hc2⟩
  · wp_apply +noauto chan.wp_make2 (V := go_etcd_io.etcd.client.v3.WatchResponse) (W64 1)
      as %ch %γch ⟨#Hch, %-, Hcho⟩
    · ipureintro; word
    imod watch_spsc_alloc d V.kv (opWatchModel key gs).watchNorm Q (wsRow V P0) rev
      (cplCond true (opWatchModel key gs).watchNorm rev) ch γch $$ Hch [Hcho]
      with ⟨%γw, #Hs, Hp, Ha, Hc, #Hi0, #Hi02, %Hc2⟩
    · iright; iexact Hcho
    wp_auto
    wp_join_done
    iexists ch, γw
    iframe
    iframe #
    ipureintro; exact Hc2
  · unfold closeChRes
    icases Hcc with (%Hn | ⟨%γw, #Hs, Hp, Ha, Hc, #Hi0, %Hc2⟩)
    · exact absurd Hn Hif
    iexists cc, γw
    iframe
    iframe #
    isplitr
    · rw [Hc2.1]; iexact Hi0
    ipureintro; exact Hc2
  ihave #Hctx1 := Hctx
  iNamed Hctx1
  wp_apply +noauto HDone as %dch #Hdone
  iunfold EtcdGrove.context.doneOrNil at Hdone
  wp_auto_lc 3
  wp_apply_core chan.wp_select_blocking_nil
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, G.reqc, G.γreq,
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.watchRequest.ty) #«$r0_ptr»)
    isplit
    · -- the request converted to `watchStreamRequest` (the fork's Gooseable commit: Goose's
      -- `select` send case does not convert the sent value to the channel's element type)
      ipureintro; exact ⟨rfl, rfl⟩
    isplit
    · iapply is_bag_is_chan $$ Hbreq
    iapply bag_send_au $$ [$Hlc1 $Hlc2] Hbreq HreqG
    inext
    wp_auto
    wp_apply +noauto HDone as %dch' #Hdone'
    iunfold EtcdGrove.context.doneOrNil at Hdone'
    wp_auto_lc 2
    wp_apply_core chan.wp_select_blocking_nil
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      simp only [chan.blockingClausePre]
      iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, retc, γret
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Hbret
      iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbret
      inext
      iintro %ret Hret
      wp_auto
      wp_for_post
      iunfold retcP at Hret
      icases Hret with ⟨%γr, #Hrs, Hrc, #Hri, #Hri2, %Hcpl⟩
      iapply HΦ
      rw [hrow]
      iframe Hrc
      iframe #
    iapply BigAndL.bigAndL_cons.2
    isplit
    · icases Hdone' with (%Hnil | ⟨%dγ', #Hdone'⟩)
      · iright
        iapply chan.nilClausePre_recv Unit _ _ Hnil
      ileft
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch', dγ'
      isplit
      · ipureintro; rfl
      isplit
      · iapply context.isContextDone_is_chan $$ Hdone'
      iapply context.isContextDone_receive _ _ _ _ $$ Hdone'
      iintro -
      wp_auto
      wp_for_post
      wp_apply wp_spsc_close γw.spsc cc' _ (fun _ => iprop(True)) [] $$ [$Hs $Hp]
      iapply HΦ
      rw [hrow]
      iframe Hc
      iframe #
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, G.donec, G.γdone
      isplit
      · ipureintro; rfl
      isplit
      · iapply ownBroadcastChan_is_chan $$ Hbdone
      iapply broadcast_chan_receive $$ Hbdone
      iintro ⟨#Hpub, -⟩
      iunfold closeErrPub at Hpub
      icases Hpub with ⟨%e, #Hce, #Hse⟩
      wp_auto
      cases e with
      | nil =>
        wp_auto
        wp_for_post
        iframe
        iexists true, cc'
        iframe
        unfold closeChRes
        iright
        iexists γw
        iframe
        iframe #
        ipureintro; exact Hc2
      | ok i =>
        wp_auto
        ihave ⟨H0, %Hhn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$v0»
        iStructNamedPrefix H0 "H"
        ipersist HRevision
        imod monoListAuthOwn_update_app (GF := GF) [rev - W64 1] $$ Ha with ⟨Ha, #Hlb⟩
        ihave #Hi1 := monoListIdxOwn_get (GF := GF) 1 (rev - W64 1) rfl $$ Hlb
        ihave Hel := outcElem_canceled d V.kv γw (opWatchModel key gs).watchNorm Q (wsRow V P0) σ0 0
          (rev - W64 1) ⟨«$v0_ptr», slice.nil, 0, true, false, GoInterface.ok i, []⟩ ⟨rfl, rfl, rfl, rfl, Hhn⟩ $$ [HRevision]
        · rw [Hc2.1]
          iframe #
          rw [show (W64 0 : w64) = (zero_val etcdserverpb.ResponseHeader).Revision' from rfl]
          iexact HRevision
        wp_apply wp_spsc_send γw.spsc cc' _ (fun _ => iprop(True)) [] $$ [$Hs $Hp $Hel] as Hp
        wp_for_post
        wp_apply wp_spsc_close γw.spsc cc' _ (fun _ => iprop(True)) _ $$ [$Hs $Hp]
        iapply HΦ
        rw [hrow]
        iframe Hc
        iframe #
    iapply BigAndL.bigAndL_nil.2
    itrivial
  iapply BigAndL.bigAndL_cons.2
  isplit
  · icases Hdone with (%Hnil | ⟨%dγ, #Hdone⟩)
    · iright
      iapply chan.nilClausePre_recv Unit _ _ Hnil
    ileft
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, dγ
    isplit
    · ipureintro; rfl
    isplit
    · iapply context.isContextDone_is_chan $$ Hdone
    iapply context.isContextDone_receive _ _ _ _ $$ Hdone
    iintro -
    wp_auto
    wp_for_post
    wp_apply wp_spsc_close γw.spsc cc' _ (fun _ => iprop(True)) [] $$ [$Hs $Hp]
    iapply HΦ
    rw [hrow]
    iframe Hc
    iframe #
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, G.donec, G.γdone
    isplit
    · ipureintro; rfl
    isplit
    · iapply ownBroadcastChan_is_chan $$ Hbdone
    iapply broadcast_chan_receive $$ Hbdone
    iintro ⟨#Hpub, -⟩
    iunfold closeErrPub at Hpub
    icases Hpub with ⟨%e, #Hce, #Hse⟩
    wp_auto
    cases e with
    | nil =>
      wp_auto
      wp_for_post
      iframe
      iexists false, cc'
      iframe
      unfold closeChRes
      iright
      iexists γw
      iframe
      iframe #
      ipureintro; exact Hc2
    | ok i =>
      wp_auto
      ihave ⟨H0, %Hhn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$v0»
      iStructNamedPrefix H0 "H"
      ipersist HRevision
      imod monoListAuthOwn_update_app (GF := GF) [rev - W64 1] $$ Ha with ⟨Ha, #Hlb⟩
      ihave #Hi1 := monoListIdxOwn_get (GF := GF) 1 (rev - W64 1) rfl $$ Hlb
      ihave Hel := outcElem_canceled d V.kv γw (opWatchModel key gs).watchNorm Q (wsRow V P0) σ0 0
        (rev - W64 1) ⟨«$v0_ptr», slice.nil, 0, true, false, GoInterface.ok i, []⟩ ⟨rfl, rfl, rfl, rfl, Hhn⟩ $$ [HRevision]
      · rw [Hc2.1]
        iframe #
        rw [show (W64 0 : w64) = (zero_val etcdserverpb.ResponseHeader).Revision' from rfl]
        iexact HRevision
      wp_apply wp_spsc_send γw.spsc cc' _ (fun _ => iprop(True)) [] $$ [$Hs $Hp $Hel] as Hp
      wp_for_post
      wp_apply wp_spsc_close γw.spsc cc' _ (fun _ => iprop(True)) _ $$ [$Hs $Hp]
      iapply HΦ
      rw [hrow]
      iframe Hc
      iframe #
  iapply BigAndL.bigAndL_nil.2
  itrivial

/-- **`Watch`**: `wp_core` at the spec's element. In process (`tbl = false`): the first firing from the watcher's
`fireCap`, the element the in-process one (`watch_post`). A client of the service table (`tbl = true`, no `fireCap`):
the update padded (`padQ`) so that its first firing is a state no log is at (`padσ0`), the padding gone from the
result (`watchStateElemPD_padQ`, `watch_postD_pad`). -/
theorem watcher.Watch.wp_proof
    (wp_OpWatch : OpWatch.spec (GF := GF) (hG := hG))
    (wp_key : streamKeyFromCtx.spec (GF := GF) (hG := hG))
    (wp_newStream : watcher.newWatcherGRPCStream.spec (GF := GF) (hG := hG)) :
    watcher.Watch.spec (GF := GF) (hG := hG) := by
  intro tbl w V γ ctx cs om key sl gs rev Q n
  cases tbl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro %Φ ⟨#P1, #P2, #P3, #Hw, %Hkst, #Hctx, #Hom, #Hopts, %Hreq, #Hbound, #Hau⟩ HΦ
    iunfold isClientWatcher at Hw
    icases Hw with ⟨#HwR, #Hfc⟩
    iunfold fireCap at Hfc
    imod Hfc $$ %γ %Q %Hkst.symm Hau with ⟨%σ0, #HQ0⟩
    have wp_coreF := watcher.Watch.wp_proofCore wp_OpWatch wp_key wp_newStream false (fun _ _ => iprop(True))
      w V γ ctx cs om key sl gs rev Q n σ0
    simp only [Bool.false_eq_true, ↓reduceIte] at wp_coreF
    ihave #Hpre : iprop(wsPre false V om n (fun _ _ => iprop(True))) $$ []
    · unfold wsPre
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hbound
    iapply wp_coreF $$ []
    · iframe #
      ipureintro
      exact ⟨Hkst, Hreq⟩
    inext
    iintro %ch %γw Hpost
    iapply HΦ
    iapply watch_post $$ Hpost
  · simp only [↓reduceIte]
    intro Rw hRw
    iintro %Φ ⟨#P1, #P2, #P3, #Hw, %Hkst, #Hctx, #Hom, #Hopts, %Hreq, %Htbl, #Hup, #Hlaw, #Hau⟩ HΦ
    ihave #Hau' := kvAu_padQ γ _ Q $$ Hau
    ihave #HQ0 := padQ_σ0 (GF := GF) Q
    have wp_coreT := watcher.Watch.wp_proofCore wp_OpWatch wp_key wp_newStream true Rw w V γ ctx cs om key sl gs rev
      (padQ Q) n padσ0
    simp only [↓reduceIte] at wp_coreT
    ihave #Hpre : iprop(wsPre true V om n Rw) $$ []
    · unfold wsPre
      simp only [↓reduceIte]
      iframe Hup Hlaw
      ipureintro; exact Htbl
    iapply wp_coreT $$ []
    · iframe #
      ipureintro
      exact ⟨Hkst, Hreq⟩
    inext
    iintro %ch %γw Hpost
    iapply HΦ
    have hRwE : iprop(□ Rw (opWatchModel key gs).key (opWatchModel key gs).base.rangeEnd) =
        Rw (opWatchModel key gs).key (opWatchModel key gs).base.rangeEnd := by
      apply BIBase.BiEntails.to_eq
      constructor
      · iintro #H; iexact H
      · iintro #H; imodintro; iexact H
    rw [hRwE]
    iapply watch_postD_pad $$ Hpost

end proof

end EtcdGrove
end Perennial
