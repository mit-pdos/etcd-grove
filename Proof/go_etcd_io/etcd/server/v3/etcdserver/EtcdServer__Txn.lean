/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Txn.lean`. Lean-first (no Rocq
counterpart); the request path's unit 3b (2026-10-12).
-/
module

public import Proof.go_opentelemetry_io.otel.trace.SpanCtxLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Txn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__doSerialize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.firstCompareKey
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.firstOpKey
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.firstOpType
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.firstOpLease
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetCompare
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetSuccess
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetFailure
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Step
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__LogIfLong
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.«attribute».String
public import Spec.go_opentelemetry_io.otel.«attribute».Int64
public import Spec.go_opentelemetry_io.otel.«attribute».Int
public import Spec.go_opentelemetry_io.otel.«attribute».Bool
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveReadOnlyTxnRequest
public import Spec.google_golang_org.protobuf.proto.Size
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Txn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.IsTxnReadonly
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.IsTxnSerializable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.CheckTxnAuth
public import Spec.context.WithValue
public import Spec.strconv.FormatBool
public import Spec.time.Duration__Seconds
public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactMode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WrapLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws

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

instance readIndexOk_persistent_t (γr : ReadNames) (c : w64) :
    Persistent (readIndexOk (GF := GF) γr c) := by
  unfold readIndexOk; infer_instance

/-- A transaction check's error is one the gRPC layer can take (`applyErrVars`). -/
theorem checkErrIs_applyErrIs [_root_.Perennial.errors.Assumptions] (err : GoInterface) :
    go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars (GF := GF) ⊢
      txn.checkErrIs err -∗ applyErrIs err := by
  iintro #Hv H
  iunfold txn.checkErrIs at H
  icases Hv with ⟨-, -, #HK, #HL, #HF, #HCp, -⟩
  icases H with (H | H | H | H)
  · iapply apply.errVarIs_errIs _ _ $$ HL H
  · iapply apply.errVarIs_errIs _ _ $$ HK H
  · iapply errVar_applyErrIs _ _ $$ HF H
  · iapply errVar_applyErrIs _ _ $$ HCp H

/-- What `WarnOfExpensiveReadOnlyTxnRequest` needs of a read-only transaction's response (unit
P4, 2026-10-14): its responses, and `proto.Size` of it, lent its header's id fields. -/
theorem txnResp_warn (hSize : proto.Size.spec (GF := GF) (hG := hG)) (resp : Loc) :
    txn.roTxnRespRd (GF := GF) resp ⊢
      txn.txnRespShow resp ∗
      txn.sizeOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #resp)
        (txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" resp)) := by
  iintro #Hrd
  isplitr
  · iapply txn.txnRespShow_of_rd $$ Hrd
  iunfold txn.sizeOk
  iintro !> %Φ !> ⟨#Hp, Hh⟩ HΦ
  wp_apply (hSize.2.2 resp) $$ [$Hp $Hrd $Hh] as %n Hh
  iapply HΦ $$ Hh

set_option hygiene false in
/-- The read-only transaction's deferred closure: the logger. -/
local macro "txn_defer_lg" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)))

set_option hygiene false in
/-- A return of the read-only transaction (a case of the join in `txn_tail`) without a response
(`Hnull`): nothing lent to the deferred `WarnOfExpensiveReadOnlyTxnRequest`. -/
local macro "txn_ret_null" : tactic => `(tactic| (
  imodintro
  iexists _, _, _, _, iprop(True)
  isplitr
  · ipureintro; rfl
  iframe «$res0» «$res1» resp err Hlr Hown
  try (isplitr; itrivial)
  isplitr
  · imodintro; ileft; ipureintro; first | rfl | exact Hnull
  iintro - Hlr))

set_option hygiene false in
/-- A return of the read-only transaction (a case of the join in `txn_tail`) with the response
`respv` (`Hrd`, read-only): its header's id fields (`Hh`) lent to the deferred
`WarnOfExpensiveReadOnlyTxnRequest`, given back. -/
local macro "txn_ret_rd" : tactic => `(tactic| (
  ihave ⟨#Hshw, #Hszw⟩ := txnResp_warn hSize respv $$ Hrd
  imodintro
  iexists _, _, _, _, (txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" respv))
  isplitr
  · ipureintro; rfl
  iframe «$res0» «$res1» resp err Hlr Hown Hh
  isplitr
  · imodintro; iright; iframe Hshw Hszw
  iintro Hh Hlr))

set_option hygiene false in
/-- The read-only transaction's deferred closure after `WarnOfExpensiveReadOnlyTxnRequest`
(`LogIfLong`, the metrics), then the span's `End`. -/
local macro "txn_defer" : tactic => `(tactic| (
  (try wp_auto)
  icases Hown with ⟨%teL, HownL⟩
  wp_apply hLong trc teL _ $$ [HownL]
  · iexact HownL
  (try wp_auto)
  wp_apply time.wp_Since as %_ -
  (try wp_auto)
  wp_apply hSec as %_ -
  (try wp_auto)
  wp_apply hFB as %fb %Hfb
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  (try wp_auto)
  wp_apply hWL hist _ [go!"type", go!"success"] _ _ $$ [Hlsl] as %_ ⟨%oi, %Hoi, #Hobs, -⟩
  · iframe #; iframe Hlsl; ipureintro
    refine ⟨Hhl, prometheus.labelValuesOk_two _ _ _ _ (by decide) ?_⟩
    rw [Hfb]; split <;> decide
  subst Hoi
  iunfold prometheus.observerSpec at Hobs
  (try wp_auto)
  wp_apply Hobs
  (try wp_auto)
  wp_apply HEnd
  (try wp_auto)))

set_option hygiene false in
/-- A read-only transaction's error answer (`HeE : applyErrIs err`). -/
local macro "txn_close_err" : tactic => `(tactic| (
  iapply HΦ
  iframe Hlt
  isplitl [Hsr Hlr Hrr Hard]
  · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
  (try rw [hro]); (try simp only [↓reduceIte])
  iframe Hcred
  iright
  iframe HeE HeW HeR
  ipureintro; intro h; cases h))

set_option hygiene false in
/-- The read-only transaction from the deferred closure's registration on (`HriO`: the read
index unless serializable). -/
local macro "txn_tail" : tactic => `(tactic| (
  wp_apply time.wp_Now as %start -
  (try wp_auto)
  wp_apply (hDS s E ρ γr ctx2 _ _ _
    iprop(resp_ptr ↦ (null : Loc) ∗ err_ptr ↦ GoInterface.nil ∗
      mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s)
    iprop(∃ (respv : Loc) (errv : GoInterface) (log : mvcc.Log), resp_ptr ↦ respv ∗
      err_ptr ↦ errv ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗
      srvApi.kvLogLb E.γs log ∗ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
      ⌜logR <+: log ∧ log.length + 0 + 3 ≤ 2 ^ 63 ∧ log ≠ [] ∧ mvcc.LogWf' log⌝ ∗
      ((⌜respv = null ∧ errv ≠ GoInterface.nil⌝ ∗ txn.checkRoErrIs errv) ∨
       (⌜errv = GoInterface.nil⌝ ∗
         txn.txnResponseIs false (W64 (log.length : Int)) (mvcc.stateAfter log) respv (W64 ((log.length : Int) - 1)) t
           (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1
           (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 ∗
         txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" respv) ∗ txn.txnRespRt respv) ∨
       (txn.txnRangeErr errv ∗ mvcc.ctxErrorfAt go!"applyTxn: failed Range: " errv ∗ txn.roTxnRespRd respv ∗
         txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" respv))) ∗
      (∃ te, traceutil.ownTrace trc te)) (fun info => apply.txnClass E.authMode info t) trc false)
      $$ [resp err Hsr Hlr Hown0 Hard] as %serr Hds
  · iframe #
    isplitr
    · iintro %a %info %dq !> %Φ' ⟨Ha, Hard⟩ HΦ'
      wp_auto
      wp_apply (hCTA w.auth w.lessor E.γ E.Pk E.f E.BkTie E.RD E.authMode E.RW a info dq r t none none) $$ [Ha Hard]
        as %cerr ⟨Ha, Hard, -, #HcE0, -, #Hcl⟩
      · iframe # Ha Hard
        isplitr
        · simp only [apply.lessorView_none]; ipureintro; trivial
        ipureintro; intro _; exact hro
      ihave #HcE := authApplyErrIs_apply cerr $$ HcE0
      iapply HΦ'
      iframe Ha Hard HcE0
      iintro %Hn
      ihave ⟨#Hc, -⟩ := Hcl $$ %Hn
      iexact Hc
    isplitr
    · iintro !> %Φ' ⟨⟨Hresp, Herr, Hsr, Hlr⟩, Hown0⟩ HΦ'
      wp_auto
      wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
      · iframe #; iframe Hlr
      (try wp_auto)
      rw [Hfi]
      (try wp_auto)
      wp_apply HEn $$ [] as %en -
      · ipureintro; exact HKs _ (by simp [serverFeatures])
      (try wp_auto)
      wp_apply hKV s w.kv $$ []
      · iframe #
      (try wp_auto)
      -- (the `lean` merge, R6) `txn.Txn` over mvcc's API, at the store invariant's read update
      -- from the read's floor `logR`, with the call's reader token
      irename Hsr => Hmr
      ihave HAU := srvApi.au_read (Nx := E.Nx) (Cp := E.Cp) HpL HrL E.kv E.γ E.γs logR $$ HkS HcR
      wp_apply (hTxn.2 ctx2 _ w.lg r en w.kv w.lessor false E.γ t (some trc) false
          (srvApi.kvReadAtG E.Nx E.Cp E.γs logR)) $$ [Hmr Hown0 HAU]
        as %respv %trv %errv ⟨Hmr, %σ, Hq, -, Hres⟩
      · iframe # Hmr
        isplitl [Hown0]
        · simp only [traceutil.ownTraceOpt]; iexact Hown0
        isplitr
        · ipureintro; exact ⟨hro, Hg⟩
        iunfold srvApi.auRead at HAU
        iexact HAU
      iunfold srvApi.kvReadAtG at Hq
      icases Hq with ⟨%Hpre, #Hcert, #Hcok, #Hrc, -, %Hσ⟩
      have Hwf := (mvcc.api.reach_logWf σ Hσ.1).1
      have Hst2 : 2 ≤ σ.log.length := by
        have := (srvApi.reach_prefix σ Hσ.1).1.length_le
        simpa [mvcc.api.mvccStart] using this
      have hrev : (W64 (σ.rev : Int) : w64) = W64 ((σ.log.length : Int) - 1) := by
        rw [mvcc.api.MvccState.rev]
        show W64 ((σ.log.length - 1 : Nat) : Int) = W64 ((σ.log.length : Int) - 1)
        congr 1
        omega
      irevert Hres
      rw [hrev]
      iintro Hres
      ihave Hsr : iprop(mvcc.api.mvccReaders E.γ 1) $$ [Hmr]
      · iexact Hmr
      iapply HΦ'
      iexists respv, errv, σ.log
      iframe Hresp Herr Hsr Hlr Hcert Hcok Hrc
      isplitr
      · ipureintro
        refine ⟨Hpre, by have := Hσ.2; omega, ?_, Hwf⟩
        intro h; rw [h] at Hst2; simp at Hst2
      icases Hres with (⟨%H1, #Hce, %t', %te', Hown, %Hteq⟩ | ⟨%H2, Hown, %Hteq, #Hr, Hh, #Hrtc⟩ |
        ⟨-, Hown, %Hteq, #He, #HeA, #Hrd, Hh⟩)
      · have htv := Hteq trc (by simp) (by simp)
        subst htv
        isplitr [Hown]
        rotate_left
        · iexists te'; iexact Hown
        ileft; iframe Hce; ipureintro; exact ⟨H1.1, H1.2.2⟩
      · have htv := Hteq trc (by simp) (by simp)
        subst htv
        isplitr [Hown]
        rotate_left
        · iexact Hown
        iright; ileft
        isplitr
        · ipureintro; exact H2.1
        isplitl []
        · simp only [txn.srvRunTxn]; iexact Hr
        iframe Hrtc
        iexact Hh
      · have htv := Hteq trc (by simp) (by simp)
        subst htv
        isplitr [Hown]
        rotate_left
        · iexact Hown
        iright; iright; iframe He HeA Hrd Hh
    iframe
  -- the return, joined (`wp_join`): every case gives the returned pair, the response and error
  -- cells as the deferred closure reads them, what `WarnOfExpensiveReadOnlyTxnRequest` needs of
  -- the response, and the postcondition once the closure is done; the closure is verified once
  wp_join (Q := fun v => iprop(|={⊤}=> ∃ (rr : Loc) (re : GoInterface) (respv : Loc)
      (errv : GoInterface) (P : IProp GF), ⌜v = #()⌝ ∗ «$res0_ptr» ↦ rr ∗ «$res1_ptr» ↦ re ∗
      resp_ptr ↦ respv ∗ err_ptr ↦ errv ∗ srvLgReader s ∗ (∃ te, traceutil.ownTrace trc te) ∗ P ∗
      □ (⌜respv = null⌝ ∨ txn.txnRespShow respv ∗
        txn.sizeOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #respv) P) ∗
      (P -∗ srvLgReader s -∗ Φ (PairV #rr #re)))) at (exceptionDo _) with [-defer trace]
  · icases Hds with ⟨Hard, (⟨%Hs0, #Hcls, %respv, %errv, %log, resp, err, Hsr, Hlr, #Hcert, #Hcok, #Hrc, %Hlog, Hres, Hown⟩ |
      ⟨%Hs0, #HsE, Hg⟩)⟩
    · subst Hs0
      wp_auto_lc 6
      rcases errv with ei | _
      · icases Hres with (⟨%Hnull, #Hce⟩ | ⟨%Hn, -⟩ | ⟨#He, #HeA, #Hrd, Hh⟩)
        · ihave #Hce' := txn.checkErrIs_of_ro _ $$ Hce
          ihave #HeE : applyErrIs (GoInterface.ok ei) $$ []
          · iapply checkErrIs_applyErrIs $$ Hvars Hce'
          ihave #HeW : txnWhyOut (GF := GF) s E.authMode n tok t (GoInterface.ok ei) $$ []
          · unfold txnWhyOut; iright; iright; ileft; iexact Hce'
          ihave #HeR : txnRoErrIs (GF := GF) (GoInterface.ok ei) $$ []
          · unfold txnRoErrIs; iright; iright; ileft; iexact Hce
          replace Hnull := Hnull.1
          txn_ret_null
          txn_close_err
        · cases Hn
        · ihave #He' := txn.txnRangeErr_ctxErrorf _ $$ He
          ihave #HeE : applyErrIs (GoInterface.ok ei) $$ []
          · iapply applyErrIs_ctxErrorf _ Hleaf $$ He' HCtxE
          ihave #HeW : txnWhyOut (GF := GF) s E.authMode n tok t (GoInterface.ok ei) $$ []
          · unfold txnWhyOut; iright; iright; iright; iexact HeA
          ihave #HeR : txnRoErrIs (GF := GF) (GoInterface.ok ei) $$ []
          · unfold txnRoErrIs; iright; iright; iright; iexact He
          txn_ret_rd
          txn_close_err
      · icases Hres with (⟨%Hn, -⟩ | ⟨-, #Hr, Hh, #Hrtc⟩ | ⟨#He, -⟩)
        · exact absurd rfl Hn.2
        rotate_left
        · ihave #He' := txn.txnRangeErr_ctxErrorf _ $$ He
          ihave %Hne := mvcc.ctxErrorf_ne_nil _ $$ He'
          exact absurd rfl Hne
        ihave #Hrd := txn.roTxnRespRd_of _ _ _ _ _ t _ _ hro $$ Hr
        -- the read deposit's result at the log read (unit W-M3, as `Range`'s)
        ihave HQf : iprop(|={⊤}=> (if txn.txnSerializable t then iprop(True) else
            ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Qr L)) $$
            [Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6]
        · cases hso : txn.txnSerializable t
          · simp only [hso, Bool.false_eq_true, ↓reduceIte]
            icases HwO with ⟨%g', #Hw'⟩
            ihave #Hw'' := readWitAt_mono γr Qr g' logR log Hlog.1 $$ Hw'
            iapply readWit_fire s E γr Qr g' log $$ Hainv Hkvi Hw'' Hcok
            iapply lc_join6 $$ Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6
          · simp only [hso, ↓reduceIte]
            imodintro; itrivial
        imod HQf with #HQf
        txn_ret_rd
        ihave %Hrn' : ⌜respv ≠ null⌝ $$ []
        · ihave #Hr' := Hr
          iunfold txn.txnResponseIs at Hr'
          icases Hr' with ⟨%Hn, -⟩
          ipureintro; exact Hn
        iapply HΦ
        iframe Hlt
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        (try rw [hro]); (try simp only [↓reduceIte])
        iframe Hcred
        ileft
        isplitr
        · ipureintro; exact ⟨by first | rfl | trivial, Hrn'⟩
        isplitr
        · icases Hcls with ⟨%infoc, #Hcl1⟩
          iexists infoc, n
          isplitr
          · ipureintro; exact Nat.le_refl _
          rw [hMoff]
          isplitr
          · ihave ⟨%tw, %Htw, -⟩ := txn.txnRequestIs_W _ t $$ Hrt
            subst Htw
            iapply txnClassFrom_off n infoc tw (apply.readonlyW_of_txnReadonly tw hro)
          isplitr
          · iunfold infoBoundM; ipureintro; trivial
          isplitr
          · unfold auth.authPubLbM; ipureintro; trivial
          rw [authFloorAt_off]; split <;> (ipureintro; trivial)
        iunfold txnReadOk
        iexists log
        iframe Hcert Hcok Hrc Hh Hrtc
        isplitr
        · ipureintro
          have := Hlog.1.length_le
          exact ⟨Hlog.2.2.2, by omega, by omega, HFR.trans Hlog.1⟩
        isplitr
        · iapply (readLogOk_if_mono _ γr c logR log Hlog.1) $$ HriO
        isplitr
        · iexact HQf
        simp only [txn.srvRunTxn]
        iexact Hr
    · cases serr with
      | nil => exact absurd rfl Hs0
      | ok sei =>
        ihave #HeE : applyErrIs (GoInterface.ok sei) $$ []
        · iapply authApplyErrIs_apply _ $$ HsE
        ihave #HeR : txnRoErrIs (GF := GF) (GoInterface.ok sei) $$ []
        · ihave #HsE' := HsE
          iunfold authApplyErrIs at HsE'
          icases HsE' with ⟨-, #Ha⟩
          unfold txnRoErrIs; ileft; iexact Ha
        ihave #HeW := txnWhyOut_off s E.authMode n tok t (GoInterface.ok sei) hon
        icases Hg with (⟨⟨resp, err, Hsr, Hlr⟩, Hown0⟩ |
          ⟨%respv, %errv, %log, resp, err, Hsr, Hlr, -, -, -, -, Hres, Hown⟩)
        · wp_auto
          ihave Hown : iprop(∃ te, traceutil.ownTrace trc te) $$ [Hown0]
          · iexists false; iexact Hown0
          txn_ret_null
          txn_close_err
        · wp_auto
          rcases errv with ei | _
          · icases Hres with (⟨%Hnull, -⟩ | ⟨-, #Hr, Hh, #Hrtc⟩ | ⟨-, -, #Hrd, Hh⟩)
            · replace Hnull := Hnull.1
              txn_ret_null
              txn_close_err
            · ihave #Hrd := txn.roTxnRespRd_of _ _ _ _ _ t _ _ hro $$ Hr
              txn_ret_rd
              txn_close_err
            · txn_ret_rd
              txn_close_err
          · icases Hres with (⟨%Hnull, -⟩ | ⟨-, #Hr, Hh, #Hrtc⟩ | ⟨-, -, #Hrd, Hh⟩)
            · replace Hnull := Hnull.1
              txn_ret_null
              txn_close_err
            · ihave #Hrd := txn.roTxnRespRd_of _ _ _ _ _ t _ _ hro $$ Hr
              txn_ret_rd
              txn_close_err
            · txn_ret_rd
              txn_close_err
  iintro Hj
  imod Hj with ⟨%rr, %re, %respv, %errv, %P, %Hv, «$res0», «$res1», resp, err, Hlr, Hown, HP, #Hw, Hfin⟩
  subst Hv
  txn_defer_lg
  -- `WarnOfExpensiveReadOnlyTxnRequest`, lent `P`
  wp_bind (App (App (App (App (App (App (Val
    (@! go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveReadOnlyTxnRequest)) _) _) _) _) _) _)
  iapply (hWarn _ _ _ r t respv _ P) $$ [HP]
  · isplitr; · iexact Ptxn
    isplitr; · iexact Hlgn
    isplitr; · iexact Hrt
    iframe HP Hw
  iintro !> HP
  -- `success := err == nil`
  rcases errv with ei | _ <;> (txn_defer; iapply Hfin $$ HP Hlr)))

set_option hygiene false in
/-- `txn_tail` with auth on (E3v): the checks at the bound `nA` (`HauR`, E3m's
`CheckTxnAuth.specLb`), the read at the mode-`on` model. -/
local macro "txn_tailOnR" : tactic => `(tactic| (
  wp_apply time.wp_Now as %start -
  (try wp_auto)
  wp_apply (hDS ctx2 _ tok _ _
    iprop(resp_ptr ↦ (null : Loc) ∗ err_ptr ↦ GoInterface.nil ∗
      mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s)
    iprop(∃ (respv : Loc) (errv : GoInterface) (log : mvcc.Log), resp_ptr ↦ respv ∗
      err_ptr ↦ errv ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗
      srvApi.kvLogLb E.γs log ∗ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
      ⌜logR <+: log ∧ log.length + 0 + 3 ≤ 2 ^ 63 ∧ log ≠ [] ∧ mvcc.LogWf' log⌝ ∗
      ((⌜respv = null ∧ errv ≠ GoInterface.nil⌝ ∗ txn.checkRoErrIs errv) ∨
       (⌜errv = GoInterface.nil⌝ ∗
         txn.txnResponseIs false (W64 (log.length : Int)) (mvcc.stateAfter log) respv (W64 ((log.length : Int) - 1)) t
           (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1
           (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 ∗
         txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" respv) ∗ txn.txnRespRt respv) ∨
       (txn.txnRangeErr errv ∗ mvcc.ctxErrorfAt go!"applyTxn: failed Range: " errv ∗ txn.roTxnRespRd respv ∗
         txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" respv))) ∗
      (∃ te, traceutil.ownTrace trc te)) (fun info => txnClassFrom (.on γa) nA info t)
      (fun info err => iprop(∃ x : apply.Perm3, ⌜apply.txnMay tw x⌝ ∗
        auth.permRefusalM (.on γa) nA info x.1 x.2.1 .read err)) trc false n)
      $$ [resp err Hsr Hlr Hown0 Hard] as %serr Hds
  · iframe #
    isplitr
    · iintro %a %info %dq !> %Φ' ⟨Ha, Hard, HGc⟩ HΦ'
      wp_auto
      wp_apply (hCTA w.auth w.lessor E.RD (.on γa) nA
          (fun info k e err => auth.permRefusalM (.on γa) nA info k e .read err) a info dq r tw) $$ [Ha Hard]
        as %cerr ⟨Ha, Hard, #HcE0, -, -, #Hcl, Hrf⟩
      · iframe # Ha Hard
        ipureintro; exact apply.readonlyW_of_txnReadonly tw (by rw [Htw]; exact hro)
      ihave #HcE := authApplyErrIs_apply cerr $$ HcE0
      iapply HΦ'
      iframe Ha Hard HGc HcE0
      isplitr [Hrf]
      · iintro %Hn
        ihave ⟨%L, %HL, #Hv⟩ := Hcl $$ %Hn
        iunfold txnClassFrom
        iexists tw, L
        iframe Hv
        ipureintro; exact ⟨Htw, apply.txnCheckedW_of tw L HL⟩
      · iintro %hne
        ihave ⟨%x, %hx, -, Hw⟩ := Hrf $$ %hne
        iexists x; iframe Hw; ipureintro; exact hx
    isplitr
    · iintro !> %Φ' ⟨⟨Hresp, Herr, Hsr, Hlr⟩, Hown0, -⟩ HΦ'
      wp_auto
      wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
      · iframe #; iframe Hlr
      (try wp_auto)
      rw [Hfi]
      (try wp_auto)
      wp_apply HEn $$ [] as %en -
      · ipureintro; exact HKs _ (by simp [serverFeatures])
      (try wp_auto)
      wp_apply hKV s w.kv $$ []
      · iframe #
      (try wp_auto)
      -- (the `lean` merge, R6) `txn.Txn` over mvcc's API, at the store invariant's read update
      -- from the read's floor `logR`, with the call's reader token
      irename Hsr => Hmr
      ihave HAU := srvApi.au_read (Nx := E.Nx) (Cp := E.Cp) HpL HrL E.kv E.γ E.γs logR $$ HkS HcR
      wp_apply (hTxn.2 ctx2 _ w.lg r en w.kv w.lessor false E.γ t (some trc) false
          (srvApi.kvReadAtG E.Nx E.Cp E.γs logR)) $$ [Hmr Hown0 HAU]
        as %respv %trv %errv ⟨Hmr, %σ, Hq, -, Hres⟩
      · iframe # Hmr
        isplitl [Hown0]
        · simp only [traceutil.ownTraceOpt]; iexact Hown0
        isplitr
        · ipureintro; exact ⟨hro, Hg⟩
        iunfold srvApi.auRead at HAU
        iexact HAU
      iunfold srvApi.kvReadAtG at Hq
      icases Hq with ⟨%Hpre, #Hcert, #Hcok, #Hrc, -, %Hσ⟩
      have Hwf := (mvcc.api.reach_logWf σ Hσ.1).1
      have Hst2 : 2 ≤ σ.log.length := by
        have := (srvApi.reach_prefix σ Hσ.1).1.length_le
        simpa [mvcc.api.mvccStart] using this
      have hrev : (W64 (σ.rev : Int) : w64) = W64 ((σ.log.length : Int) - 1) := by
        rw [mvcc.api.MvccState.rev]
        show W64 ((σ.log.length - 1 : Nat) : Int) = W64 ((σ.log.length : Int) - 1)
        congr 1
        omega
      irevert Hres
      rw [hrev]
      iintro Hres
      ihave Hsr : iprop(mvcc.api.mvccReaders E.γ 1) $$ [Hmr]
      · iexact Hmr
      iapply HΦ'
      iexists respv, errv, σ.log
      iframe Hresp Herr Hsr Hlr Hcert Hcok Hrc
      isplitr
      · ipureintro
        refine ⟨Hpre, by have := Hσ.2; omega, ?_, Hwf⟩
        intro h; rw [h] at Hst2; simp at Hst2
      icases Hres with (⟨%H1, #Hce, %t', %te', Hown, %Hteq⟩ | ⟨%H2, Hown, %Hteq, #Hr, Hh, #Hrtc⟩ |
        ⟨-, Hown, %Hteq, #He, #HeA, #Hrd, Hh⟩)
      · have htv := Hteq trc (by simp) (by simp)
        subst htv
        isplitr [Hown]
        rotate_left
        · iexists te'; iexact Hown
        ileft; iframe Hce; ipureintro; exact ⟨H1.1, H1.2.2⟩
      · have htv := Hteq trc (by simp) (by simp)
        subst htv
        isplitr [Hown]
        rotate_left
        · iexact Hown
        iright; ileft
        isplitr
        · ipureintro; exact H2.1
        isplitl []
        · simp only [txn.srvRunTxn]; iexact Hr
        iframe Hrtc
        iexact Hh
      · have htv := Hteq trc (by simp) (by simp)
        subst htv
        isplitr [Hown]
        rotate_left
        · iexact Hown
        iright; iright; iframe He HeA Hrd Hh
    iframe
  -- the return, joined (`wp_join`): every case gives the returned pair, the response and error
  -- cells as the deferred closure reads them, what `WarnOfExpensiveReadOnlyTxnRequest` needs of
  -- the response, and the postcondition once the closure is done; the closure is verified once
  wp_join (Q := fun v => iprop(|={⊤}=> ∃ (rr : Loc) (re : GoInterface) (respv : Loc)
      (errv : GoInterface) (P : IProp GF), ⌜v = #()⌝ ∗ «$res0_ptr» ↦ rr ∗ «$res1_ptr» ↦ re ∗
      resp_ptr ↦ respv ∗ err_ptr ↦ errv ∗ srvLgReader s ∗ (∃ te, traceutil.ownTrace trc te) ∗ P ∗
      □ (⌜respv = null⌝ ∨ txn.txnRespShow respv ∗
        txn.sizeOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #respv) P) ∗
      (P -∗ srvLgReader s -∗ Φ (PairV #rr #re)))) at (exceptionDo _) with [-defer trace]
  · icases Hds with ⟨Hard, (⟨%Hs0, #Hcls, %respv, %errv, %log, resp, err, Hsr, Hlr, #Hcert, #Hcok, #Hrc, %Hlog, Hres, Hown⟩ |
      ⟨%Hs0, #HsE, HsW, Hg⟩)⟩
    · subst Hs0
      wp_auto_lc 6
      rcases errv with ei | _
      · icases Hres with (⟨%Hnull, #Hce⟩ | ⟨%Hn, -⟩ | ⟨#He, #HeA, #Hrd, Hh⟩)
        · ihave #Hce' := txn.checkErrIs_of_ro _ $$ Hce
          ihave #HeE : applyErrIs (GoInterface.ok ei) $$ []
          · iapply checkErrIs_applyErrIs $$ Hvars Hce'
          ihave #HeW : txnWhyOut (GF := GF) s E.authMode n tok t (GoInterface.ok ei) $$ []
          · unfold txnWhyOut; iright; iright; ileft; iexact Hce'
          ihave #HeR : txnRoErrIs (GF := GF) (GoInterface.ok ei) $$ []
          · unfold txnRoErrIs; iright; iright; ileft; iexact Hce
          replace Hnull := Hnull.1
          txn_ret_null
          txn_close_err
        · cases Hn
        · ihave #He' := txn.txnRangeErr_ctxErrorf _ $$ He
          ihave #HeE : applyErrIs (GoInterface.ok ei) $$ []
          · iapply applyErrIs_ctxErrorf _ Hleaf $$ He' HCtxE
          ihave #HeW : txnWhyOut (GF := GF) s E.authMode n tok t (GoInterface.ok ei) $$ []
          · unfold txnWhyOut; iright; iright; iright; iexact HeA
          ihave #HeR : txnRoErrIs (GF := GF) (GoInterface.ok ei) $$ []
          · unfold txnRoErrIs; iright; iright; iright; iexact He
          txn_ret_rd
          txn_close_err
      · icases Hres with (⟨%Hn, -⟩ | ⟨-, #Hr, Hh, #Hrtc⟩ | ⟨#He, -⟩)
        · exact absurd rfl Hn.2
        rotate_left
        · ihave #He' := txn.txnRangeErr_ctxErrorf _ $$ He
          ihave %Hne := mvcc.ctxErrorf_ne_nil _ $$ He'
          exact absurd rfl Hne
        ihave #Hrd := txn.roTxnRespRd_of _ _ _ _ _ t _ _ hro $$ Hr
        -- the read deposit's result at the log read (unit W-M3, as `Range`'s)
        ihave HQf : iprop(|={⊤}=> (if txn.txnSerializable t then iprop(True) else
            ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Qr L)) $$
            [Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6]
        · cases hso : txn.txnSerializable t
          · simp only [hso, Bool.false_eq_true, ↓reduceIte]
            icases HwO with ⟨%g', #Hw'⟩
            ihave #Hw'' := readWitAt_mono γr Qr g' logR log Hlog.1 $$ Hw'
            iapply readWit_fireOn s E γr Qr g' log $$ Hainv Hkvi Hw'' Hcok
            iapply lc_join6 $$ Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6
          · simp only [hso, ↓reduceIte]
            imodintro; itrivial
        imod HQf with #HQf
        txn_ret_rd
        ihave %Hrn' : ⌜respv ≠ null⌝ $$ []
        · ihave #Hr' := Hr
          iunfold txn.txnResponseIs at Hr'
          icases Hr' with ⟨%Hn, -⟩
          ipureintro; exact Hn
        iapply HΦ
        iframe Hlt
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        (try rw [hro]); (try simp only [↓reduceIte])
        iframe Hcred
        ileft
        isplitr
        · ipureintro; exact ⟨by first | rfl | trivial, Hrn'⟩
        isplitr
        · icases Hcls with ⟨%infoc, #Hcl1, #Hib⟩
          iexists infoc, nA
          isplitr
          · ipureintro; exact HnA
          rw [hM]
          iframe Hcl1 HnAlb
          isplitr
          · iexact Hib
          iexact Hfl
        iunfold txnReadOkM
        iexists log
        iframe Hcert Hcok Hrc Hh Hrtc
        isplitr
        · ipureintro
          have := Hlog.1.length_le
          exact ⟨Hlog.2.2.2, by omega, by omega, HFR.trans Hlog.1⟩
        isplitr
        · iapply (readLogOk_if_mono _ γr c logR log Hlog.1) $$ HriO
        isplitr
        · iexact HQf
        simp only [txn.srvRunTxn]
        iexact Hr
    · cases serr with
      | nil => exact absurd rfl Hs0
      | ok sei =>
        ihave #HeE : applyErrIs (GoInterface.ok sei) $$ []
        · iapply authApplyErrIs_apply _ $$ HsE
        ihave #HeR : txnRoErrIs (GF := GF) (GoInterface.ok sei) $$ []
        · ihave #HsE' := HsE
          iunfold authApplyErrIs at HsE'
          icases HsE' with ⟨-, #Ha⟩
          unfold txnRoErrIs; ileft; iexact Ha
        ihave #HsW1 := txnWhy_of_serialWhy s E.authMode γa hM n nA HnA _ t tw Htw (GoInterface.ok sei)
          (by intro h; cases h) $$ HsW
        ihave #HeW : txnWhyOut (GF := GF) s E.authMode n tok t (GoInterface.ok sei) $$ []
        · unfold txnWhyOut; ileft; iexact HsW1
        icases Hg with (⟨⟨resp, err, Hsr, Hlr⟩, Hown0⟩ |
          ⟨%respv, %errv, %log, resp, err, Hsr, Hlr, -, -, -, -, Hres, Hown⟩)
        · wp_auto
          ihave Hown : iprop(∃ te, traceutil.ownTrace trc te) $$ [Hown0]
          · iexists false; iexact Hown0
          txn_ret_null
          txn_close_err
        · wp_auto
          rcases errv with ei | _
          · icases Hres with (⟨%Hnull, -⟩ | ⟨-, #Hr, Hh, #Hrtc⟩ | ⟨-, -, #Hrd, Hh⟩)
            · replace Hnull := Hnull.1
              txn_ret_null
              txn_close_err
            · ihave #Hrd := txn.roTxnRespRd_of _ _ _ _ _ t _ _ hro $$ Hr
              txn_ret_rd
              txn_close_err
            · txn_ret_rd
              txn_close_err
          · icases Hres with (⟨%Hnull, -⟩ | ⟨-, #Hr, Hh, #Hrtc⟩ | ⟨-, -, #Hrd, Hh⟩)
            · replace Hnull := Hnull.1
              txn_ret_null
              txn_close_err
            · ihave #Hrd := txn.roTxnRespRd_of _ _ _ _ _ t _ _ hro $$ Hr
              txn_ret_rd
              txn_close_err
            · txn_ret_rd
              txn_close_err
  iintro Hj
  imod Hj with ⟨%rr, %re, %respv, %errv, %P, %Hv, «$res0», «$res1», resp, err, Hlr, Hown, HP, #Hw, Hfin⟩
  subst Hv
  txn_defer_lg
  -- `WarnOfExpensiveReadOnlyTxnRequest`, lent `P`
  wp_bind (App (App (App (App (App (App (Val
    (@! go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveReadOnlyTxnRequest)) _) _) _) _) _) _)
  iapply (hWarn _ _ _ r t respv _ P) $$ [HP]
  · isplitr; · iexact Ptxn
    isplitr; · iexact Hlgn
    isplitr; · iexact Hrt
    iframe HP Hw
  iintro !> HP
  -- `success := err == nil`
  rcases errv with ei | _ <;> (txn_defer; iapply Hfin $$ HP Hlr)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem EtcdServer.Txn.wp_proof
    (hRO : txn.IsTxnReadonly.spec (GF := GF) (hG := hG))
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hGC : TxnRequest.GetCompare.spec (GF := GF) (hG := hG))
    (hFCK : firstCompareKey.spec (GF := GF) (hG := hG))
    (hAS : «attribute».String.spec (GF := GF) (hG := hG))
    (hGS : TxnRequest.GetSuccess.spec (GF := GF) (hG := hG))
    (hFOK : firstOpKey.spec (GF := GF) (hG := hG))
    (hFOT : firstOpType.spec (GF := GF) (hG := hG))
    (hFOL : firstOpLease.spec (GF := GF) (hG := hG))
    (hAI64 : «attribute».Int64.spec (GF := GF) (hG := hG))
    (hAI : «attribute».Int.spec (GF := GF) (hG := hG))
    (hGF : TxnRequest.GetFailure.spec (GF := GF) (hG := hG))
    (hAB : «attribute».Bool.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hET : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hSer : txn.IsTxnSerializable.spec (GF := GF) (hG := hG))
    (hStep : traceutil.Trace.Step.spec (GF := GF) (hG := hG))
    (hCTA : apply.CheckTxnAuth.spec (GF := GF) (hG := hG))
    (hWarn : txn.WarnOfExpensiveReadOnlyTxnRequest.spec (GF := GF) (hG := hG))
    (hLong : traceutil.Trace.LogIfLong.spec (GF := GF) (hG := hG))
    (hFB : strconv.FormatBool.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hWL : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hTxn : txn.Txn.spec (GF := GF) (hG := hG))
    (HpL : mvcc.api.persistent.law (GF := GF)) (HrL : mvcc.api.mvccState_reachable.law (GF := GF))
    (hDS : EtcdServer.doSerialize.spec (GF := GF) (hG := hG))
    (hWV : context.WithValue.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hSize : proto.Size.spec (GF := GF) (hG := hG))
    (hLb : apply.CheckTxnAuth.specLbW (GF := GF) (hG := hG)) :
    EtcdServer.Txn.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr wl c ctx cd tok r t Q Qr ot te F n
  wp_start as ⟨#Hsrv, #Hrd, Hlt, Hcred, Hcall, #Hctx, #Hlib, #HtokC, #Hspc, #Hct, Hto, #HrtU, %Hro2, %Hdpt, #HF, Hnp⟩
  ihave #Hrt := txn.txnRequestIsU_base r t $$ HrtU
  ihave #HtU := HrtU
  iunfold txn.txnRequestIsU at HtU
  icases HtU with ⟨-, #HtU⟩
  ihave #PkgAuth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave #PkgErrors : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  have Hgets : txn.txnReadonly t = true → txn.txnGetsOk t := fun h => (Hro2 h).1
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨#Hread, #HisRead, #Hkvf, #HisKV, %Hkveq0, #Hlef, #Hle, #Hauf, #Hau, #Hlgf,
    #Hlgn, #Hwad, #Hterm, ⟨%log₀', #Hc0', %Hl0'⟩, #Hainv, #Hkvi, -⟩
  ihave #HlgnO := zapLoggerOk_orNil _ $$ Hlgn
  -- (the `lean` merge, R6) the store invariant, for `txn.Txn`'s read update
  ihave ⟨#HkS, %Hwit⟩ := srvKVInvsM_kvStoreInv E.authOn s E γr $$ Hkvi
  haveI := Hwit.1
  haveI := Hwit.2.1
  haveI := Hwit.2.2.1
  haveI := Hwit.2.2.2
  -- the floor (the vertical slice's unit V2), as `Range`'s
  ihave ⟨%log₀, #Hc0, %HL0⟩ := kvLogLb_join E.γs log₀' F $$ [$Hc0' $HF]
  have Hl0 : 2 ≤ log₀.length := Nat.le_trans Hl0'.1 HL0.1.length_le
  iunfold srvRdCall at Hcall
  icases Hcall with ⟨Hmr, Hlr, #Hcal, Hrr, Hard⟩
  ihave Hsr : iprop(mvcc.api.mvccReaders E.γ 1) $$ [Hmr]
  · iexact Hmr
  ihave #Hsrv' := Hsrv
  ihave ⟨⟨%v, #Hv⟩, #HsrvB⟩ := (isServerReqM_split _ _ _ _).1 $$ Hsrv'
  iunfold srvReqFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, #Hfgf, #Hfg, -⟩
  iunfold isFeatureGate at Hfg
  icases Hfg with ⟨%fi, %K, %Hfi, ⟨%HKs, -⟩, #HEn, -⟩
  ihave #Hle' := Hle
  ihave #HleA := apply.isApplyLessorAny_of _ _ _ _ _ $$ Hle
  iunfold apply.isApplyLessor at Hle'
  icases Hle' with ⟨#HtLe, -⟩
  ihave #HisRead' := HisRead
  iunfold isReadNotify at HisRead'
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨⟨%hist, #Hhist, %Hhl⟩, -, -, ⟨%tr, #Htr⟩, ⟨-, -, -, -, -, -, -, -, -, %Hleaf⟩⟩, -⟩
  ihave #HCtxE := applyErrIs_of_isCtxErr $$ Hpkg
  ihave #Papply : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #Ptxn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn $$ []
  · iPkgInit
  ihave #HaInit : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Papply
  icases HaInit with ⟨-, -, #Hvars⟩
  ihave #Hrt' := Hrt
  iunfold txn.txnRequestIs at Hrt'
  icases Hrt' with ⟨%Hrn, #Hf⟩
  iunfold txn.txnFieldsIs at Hf
  icases Hf with ⟨%csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hfl, #Hfs, #Hfm⟩
  (try wp_auto)
  wp_apply hRO r t $$ []
  · iframe Hrt
  (try wp_auto)
  wp_apply hGC r csl $$ []
  · iframe Hc; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hFCK csl cps t.cmps $$ [] as %k1 -
  · iframe Hcm Hcs
  (try wp_auto)
  wp_apply hAS as %a1 -
  (try wp_auto)
  wp_apply hGS r ssl $$ []
  · iframe Hs; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hFOK ssl sps t.thenOps $$ [] as %k2 -
  · iframe Hsm Hss
  (try wp_auto)
  wp_apply hAS as %a2 -
  (try wp_auto)
  wp_apply hGS r ssl $$ []
  · iframe Hs; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hFOT ssl sps t.thenOps $$ [] as %k3 -
  · iframe Hsm Hss
  (try wp_auto)
  wp_apply hAS as %a3 -
  (try wp_auto)
  wp_apply hGS r ssl $$ []
  · iframe Hs; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hFOL ssl sps t.thenOps $$ [] as %k4 -
  · iframe Hsm Hss
  (try wp_auto)
  wp_apply hAI64 as %a4 -
  (try wp_auto)
  wp_apply hGC r csl $$ []
  · iframe Hc; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAI as %a5 -
  (try wp_auto)
  wp_apply hGS r ssl $$ []
  · iframe Hs; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAI as %a6 -
  (try wp_auto)
  wp_apply hGF r fsl $$ []
  · iframe Hfl; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAI as %a7 -
  (try wp_auto)
  wp_apply hAB as %a8 -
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
  wp_apply (traceutil.Tracer.Start.spec_txn hTS) tr ctx cd _ _ $$ [] as %ctx1 %sp ⟨⟨%vs1, #Hctx1t, Hctx1w⟩, #Hctr1, #Hmd1, #Hsp, #Hspw, -, #Hlibw, -⟩
  · iframe Htr Hlib; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  iunfold trace.isSpan at Hsp
  icases Hsp with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  (try wp_auto)
  wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe Hlgf; iframe Hlr; iexact Hlgn
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl' ⟨Hfl, Hflc⟩
  (try wp_auto)
  wp_apply hET ctx1 _ ot te w.lg _ _ $$ [Hto Hfl Hflc]
    as %ctx2 %trc ⟨⟨%Htrc, -⟩, Hown0, #Hct2, #HmdE, %vs2, #Hctx2, Hctx2w, #Hspw2, #Hlibw2⟩
  · iframe Hctx1t
    isplitr
    · iapply Hctr1 $$ Hct
    iframe Hto HlgnO
    iunfold traceutil.ownFields
    iexists _
    iframe Hfl Hflc
    ipureintro
    exact traceutil.fieldsWf_cons_bool _ _ _ traceutil.fieldsWf_nil
  ihave #Hctx2i := Hctx2w $$ Hctx1
  ihave #Hspc2 := Hspw2 $$ Hspc1
  ihave #Hlib2 := Hlibw2 $$ Hlib1
  ihave #HtokC2 : □ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
  · ihave #Htok1 := auth.ctxToken_transfer_gate E.authOn ctx ctx1 tok $$ [$Hmd1 $HtokC]
    iapply auth.ctxToken_transfer_gate E.authOn ctx1 ctx2 tok $$ [$HmdE $Htok1]
  (try wp_auto)
  cases hro : txn.txnReadonly t
  · -- a write: through raft, as `Put`; the modes differ at the permit and the grant
    cases hon : E.authOn
    · -- auth off
      have hRR := EtcdServer.raftRequest.spec_off hRR
      simp only [isServerReqM_false, isServerReadM_false]
      (try wp_auto)
      wp_apply time.wp_Now as %now -
      (try wp_auto)
      wp_apply hWV ctx2 ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _ $$ [] as %c3 ⟨%Hc3, -, #Hc3w, %c3', %vs3', %Hc3e', #Hmd3, -, -, -, -, #Hdel3⟩
      · ipureintro; right; right; left; rfl
      ihave ⟨%ctx3, %vs3, %Hc3e, #Hctx3⟩ := Hc3w $$ %_ Hctx2i
      subst Hc3e
      ihave #Hlib3 : context.libCtxOk ctx3 $$ []
      · rw [show ctx3 = c3' from GoInterface.ok.inj Hc3e']
        iapply (context.libCtxOk_of_valueWand (GF := GF) ctx2 c3'
          ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _
          (by context_libKeys_ne [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty])) $$ Hdel3 Hmd3 Hlib2
      -- (the span fact) the context `raftRequest` sees has it, through `WithValue`'s delegation
      ihave #Hspc3 : trace.spanCtxOk ctx3 $$ []
      · rw [show ctx3 = c3' from GoInterface.ok.inj Hc3e']
        have hk : go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ≠ go_opentelemetry_io.otel.trace.traceContextKeyType.ty := by
          simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
            go_opentelemetry_io.otel.trace.traceContextKeyType.ty]
        have hlem := fun (k : val) (v : GoInterface) => trace.spanCtxOk_valueCtx (GF := GF) ctx2
          ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, k⟩ c3' v hk
        iapply hlem
        iframe Hdel3 Hspc2
      -- (sweep repairs 1, B2) the start time `WithValue` stored: a `time.Time`
      ihave #Hst3 : context.startTimeOk ctx3 $$ []
      · rw [show ctx3 = c3' from GoInterface.ok.inj Hc3e']
        iunfold context.startTimeOk
        imodintro
        iintro %Φ' HΦ'
        iapply Hdel3 $$ %startTimeKeyAny %startTimeRes
        · ipureintro; left; rfl
        · ipureintro; intro _; right; exact ⟨now, rfl⟩
        · iintro %hne; exact absurd rfl hne
        · itrivial
        · iexact HΦ'
      (try wp_auto)
      ihave ⟨Hirr, %Hirrn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$a1»
      iStructNamed Hirr
      ipersist ID
      ipersist Range
      ipersist Put
      ipersist DeleteRange
      ipersist Txn
      ipersist Compaction
      ipersist LeaseGrant
      ipersist LeaseRevoke
      ipersist Alarm
      ipersist LeaseCheckpoint
      ipersist AuthEnable
      ipersist AuthDisable
      ipersist AuthStatus
      ipersist Authenticate
      ipersist AuthUserAdd
      ipersist AuthUserDelete
      ipersist AuthUserGet
      ipersist AuthUserChangePassword
      ipersist AuthUserGrantRole
      ipersist AuthUserRevokeRole
      ipersist AuthUserList
      ipersist AuthRoleList
      ipersist AuthRoleAdd
      ipersist AuthRoleDelete
      ipersist AuthRoleGet
      ipersist AuthRoleGrantPermission
      ipersist AuthRoleRevokePermission
      ipersist ClusterVersionSet
      ipersist ClusterMemberAttrSet
      ipersist DowngradeInfoSet
      ipersist DowngradeVersionTest
      ihave #⟨%tw, %Htw, #HrtW⟩ := txn.txnRequestIs_W _ t $$ Hrt
      subst Htw
      ipersist unknownFields
      ihave #Hpu0 := apply.ufRoIs_of_eq_nil etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
      ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrTxn tw) $$ []
      · iunfold irrNoHdrIs
        isplitr
        · simp only [irrTxn, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
          isplitr
          · ipureintro; exact Hirrn
          isplitr
          · have h0 : (W64 0 : w64) = 0 := by decide
            rw [h0]; iexact ID
          repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
          iexists _; iframe DowngradeVersionTest; try (ipureintro; simp)
        -- every `unknownFields` (F1's fix): the request's own, then each field's
        iunfold apply.irrUfNoHdrIs
        simp only [irrTxn, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
        isplitr
        · iexact Hpu0
        repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
        iexists _; iframe DowngradeVersionTest; try (ipureintro; simp)
      (try wp_auto)
      -- (2026-10-20, linkv-txn stage A) the token of the transaction's result
      imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
      (try isimp only [hro, Bool.false_eq_true, ↓reduceIte] at Hnp)
      icases Hnp with ⟨#Hpin, %Hwl, Hnp⟩
      iunfold kvWlIsM at Hpin
      ihave Hnp := txnPermit_of_false _ _ _ _ _ $$ Hnp
      iunfold txnPermit at Hnp
      icases Hnp with ⟨%Htp, Hnp⟩
      wp_apply hRR s E ρ ctx3 _ «$a1_ptr» (irrTxn tw) (fun L => kvRes γc Q (kvStateOf (kvModel ρ.kv L)))
          F rfl (apply.irrDepthOk_irrTxn (Hdpt hro)) (by simp [apply.dispatchKind, irrTxn, apply.irrEmpty])
          $$ [Hlt Hard Hcred Header Hnp] as %resp %err ⟨Hlt, Hard, Hres⟩
      · iframe # Hlt Hard Hcred
        isplitl [Hnp]
        · iapply txnPermit_reqPropOk ρ.kv tw Q γc wl
          iframe Hpin
          isplitr
          · ipureintro; exact Hwl
          iunfold txnPermit
          iframe Hnp
          ipureintro; exact Htp
        iexists _; iexact Header
      (try wp_auto)
      icases Hres with (⟨%Herr, %hm, %rq', %lb, %Hwire, Hok, %Lq, #HLq, %HLlb, #HQq⟩ | ⟨%Hre, #HaE, Hfail⟩)
      · subst Herr
        iunfold appliedOk at Hok
        icases Hok with ⟨%x, %x', %oc, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, Hrcpt, %Hwf⟩
        obtain ⟨Hstep, Hfl, Hxlb, Hskip⟩ := Hstep0
        have Hk : apply.dispatchKind rq' = .txn := by
          rw [Hwire]
          simp [apply.dispatchKind, apply.withHeader, irrTxn, apply.irrEmpty]
        have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
        iunfold apply.dispatchAnswer at Hans
        rw [Hk] at *
        icases Hans with ⟨%t', %pr, %Htp, Hpo⟩
        obtain ⟨Ht', Hresp⟩ := Htp
        subst Hresp
        ihave %Hap := apply.txnAnswerIs_nil _ _ _ _ _ $$ Hpo
        obtain ⟨log', rfl⟩ := Hap
        simp only [apply.txnAnswerIs]
        icases Hpo with ⟨Hpo, Hhdr, #Hrtc⟩
        simp only [apply.txnOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte] at *
        icases Hpo with ⟨#Hpo, Hns⟩
        ihave %Hprn : ⌜pr ≠ null⌝ $$ []
        · ihave #Hr := Hpo
          iunfold txn.txnResponseIs at Hr
          icases Hr with ⟨%Hn, -⟩
          ipureintro; exact Hn
        wp_auto_lc 1
        -- the transaction's result, with its token
        imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQq Htok Hlc1 with HQ
        (try wp_auto)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        ileft
        isplitr
        · ipureintro; exact ⟨by first | rfl | trivial, Hprn⟩
        isplitl; rotate_left
        · iintro !> %h; cases h
        iunfold txnAppliedOk
        iexists tw, hm, rq', t', x, x', log', skip
        simp only [apply.txnOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
        iframe Hhdr Hrtc Hcert Hpo HMint Hwit Hcok Hrcpt
        isplitr
        rotate_left
        · isplitr
          · ipureintro; exact Hwf
          -- (auth-lease S3b D7) a plain transaction's path names lease `0` only
          have ht' : t' = tw.toModel := by
            have := Hwire
            subst this
            simp [apply.withHeader, irrTxn] at Ht'
            exact Ht'.symm
          rw [Hxlb, ← HLlb]; iexists []; iframe HQ; ipureintro
          refine ⟨fun _ => rfl, fun _ => ?_⟩
          rw [ht']
          exact txnPathsLeaseOk_of_plain _ _ _ _ Htp.1
        ipureintro
        refine ⟨trivial, Hwire, Ht', ?_, Hstep, Hfl' log' false rfl, Hskip⟩
        have := Hwire
        subst this
        simp [apply.withHeader, irrTxn] at Ht'
        exact Ht'.symm
      · obtain ⟨rfl, Hne⟩ := Hre
        (try wp_auto)
        rcases err with ei | _
        · wp_auto_lc 1
          icases Hfail with (⟨%hm, %rq', %Hwire, Herr⟩ | ⟨#HpE, HpF0, Hdep, -⟩)
          · subst Hwire
            imod txnRefusedRes_intro false E ρ tw hro hm F _ _ γc Q
                (fun L lb skip hmo => ⟨[], by simp only [modelOutM] at hmo; subst hmo; exact .rfl⟩)
                $$ PkgAuth PkgErrors Herr Htok Hlc1 with ⟨Herr, HrR⟩
            wp_apply HEnd
            (try wp_auto)
            iapply HΦ
            iframe Hlt
            isplitl [Hsr Hlr Hrr Hard]
            · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
            simp only [Bool.false_eq_true, ↓reduceIte]
            iright
            isplitr
            · ipureintro; exact ⟨by first | rfl | trivial, Hne⟩
            iframe HaE
            iunfold txnErrOkM
            iexists tw
            isplitr; · ipureintro; rfl
            ileft; iexists hm, _; iframe Herr HrR
            isplitr
            · ipureintro; rfl
            iunfold hdrBoundM; itrivial
          · wp_apply HEnd
            (try wp_auto)
            iapply HΦ
            iframe Hlt
            isplitl [Hsr Hlr Hrr Hard]
            · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
            simp only [Bool.false_eq_true, ↓reduceIte]
            iright
            isplitr
            · ipureintro; exact ⟨by first | rfl | trivial, Hne⟩
            iframe HaE
            iunfold txnErrOkM
            iexists tw
            isplitr; · ipureintro; rfl
            iright; iframe HpE HpF0 Hdep
        · exact absurd rfl Hne
    · -- auth on
      have hRR := hRR s E ρ
      rw [hon] at hRR
      (try isimp only [Bool.false_eq_true, ↓reduceIte] at Hnp)
      icases Hnp with ⟨-, -, Hnp⟩
      ihave Hnp := (txnPermitM_true _ _ _ _ _).1 $$ Hnp
      iunfold txnPermitOn at Hnp
      icases Hnp with ⟨%Ht, Hau⟩
      (try wp_auto)
      wp_apply time.wp_Now as %now -
      (try wp_auto)
      wp_apply hWV ctx2 ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _ $$ [] as %c3 ⟨%Hc3, -, #Hc3w, %c3', %vs3', %Hc3e', #Hmd3, -, -, -, -, #Hdel3⟩
      · ipureintro; right; right; left; rfl
      ihave ⟨%ctx3, %vs3, %Hc3e, #Hctx3⟩ := Hc3w $$ %_ Hctx2i
      subst Hc3e
      ihave #Hlib3 : context.libCtxOk ctx3 $$ []
      · rw [show ctx3 = c3' from GoInterface.ok.inj Hc3e']
        iapply (context.libCtxOk_of_valueWand (GF := GF) ctx2 c3'
          ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _
          (by context_libKeys_ne [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty])) $$ Hdel3 Hmd3 Hlib2
      -- (the span fact) the context `raftRequest` sees has it, through `WithValue`'s delegation
      ihave #Hspc3 : trace.spanCtxOk ctx3 $$ []
      · rw [show ctx3 = c3' from GoInterface.ok.inj Hc3e']
        have hk : go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ≠ go_opentelemetry_io.otel.trace.traceContextKeyType.ty := by
          simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
            go_opentelemetry_io.otel.trace.traceContextKeyType.ty]
        have hlem := fun (k : val) (v : GoInterface) => trace.spanCtxOk_valueCtx (GF := GF) ctx2
          ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, k⟩ c3' v hk
        iapply hlem
        iframe Hdel3 Hspc2
      -- (sweep repairs 1, B2) the start time `WithValue` stored: a `time.Time`
      ihave #Hst3 : context.startTimeOk ctx3 $$ []
      · rw [show ctx3 = c3' from GoInterface.ok.inj Hc3e']
        iunfold context.startTimeOk
        imodintro
        iintro %Φ' HΦ'
        iapply Hdel3 $$ %startTimeKeyAny %startTimeRes
        · ipureintro; left; rfl
        · ipureintro; intro _; right; exact ⟨now, rfl⟩
        · iintro %hne; exact absurd rfl hne
        · itrivial
        · iexact HΦ'
      -- (E3zb) the context `raftRequest` sees carries the request's metadata
      ihave #HtokR : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx3) tok) $$ []
      · rw [show ctx3 = c3' from GoInterface.ok.inj Hc3e']
        iintro !> -
        iapply auth.ctxToken_transfer ctx2 c3' tok
        iframe Hmd3
        iapply HtokC2; ipureintro; first | rfl | exact hon
      (try wp_auto)
      ihave ⟨Hirr, %Hirrn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$a1»
      iStructNamed Hirr
      ipersist ID
      ipersist Range
      ipersist Put
      ipersist DeleteRange
      ipersist Txn
      ipersist Compaction
      ipersist LeaseGrant
      ipersist LeaseRevoke
      ipersist Alarm
      ipersist LeaseCheckpoint
      ipersist AuthEnable
      ipersist AuthDisable
      ipersist AuthStatus
      ipersist Authenticate
      ipersist AuthUserAdd
      ipersist AuthUserDelete
      ipersist AuthUserGet
      ipersist AuthUserChangePassword
      ipersist AuthUserGrantRole
      ipersist AuthUserRevokeRole
      ipersist AuthUserList
      ipersist AuthRoleList
      ipersist AuthRoleAdd
      ipersist AuthRoleDelete
      ipersist AuthRoleGet
      ipersist AuthRoleGrantPermission
      ipersist AuthRoleRevokePermission
      ipersist ClusterVersionSet
      ipersist ClusterMemberAttrSet
      ipersist DowngradeInfoSet
      ipersist DowngradeVersionTest
      ihave #⟨%tw, %Htw, #HrtW⟩ := txn.txnRequestIs_W _ t $$ Hrt
      subst Htw
      ipersist unknownFields
      ihave #Hpu0 := apply.ufRoIs_of_eq_nil etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
      ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrTxn tw) $$ []
      · iunfold irrNoHdrIs
        isplitr
        · simp only [irrTxn, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
          isplitr
          · ipureintro; exact Hirrn
          isplitr
          · have h0 : (W64 0 : w64) = 0 := by decide
            rw [h0]; iexact ID
          repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
          iexists _; iframe DowngradeVersionTest; try (ipureintro; simp)
        -- every `unknownFields` (F1's fix): the request's own, then each field's
        iunfold apply.irrUfNoHdrIs
        simp only [irrTxn, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
        isplitr
        · iexact Hpu0
        repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
        iexists _; iframe DowngradeVersionTest; try (ipureintro; simp)
      (try wp_auto)
      -- (2026-10-20, linkv-txn stage A) the token of the transaction's result
      imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
      wp_apply hRR ctx3 _ tok «$a1_ptr» (irrTxn tw) (txnQhOn ρ.kv tw γc Q)
          F rfl (apply.irrDepthOk_irrTxn (Hdpt hro))
          $$ [Hlt Hard Hcred Header Hau] as %resp %err ⟨Hlt, Hard, Hres⟩
      · iframe # Hlt Hard Hcred
        isplitr
        · iintro !> -; iapply HtokR; first | itrivial | (ipureintro; trivial)
        isplitl [Hau]
        · iapply txnPermitOn_reqPropOk ρ.raft ρ.kv _ _ tw Q γc
            (fun _ => BIBase.Entails.rfl)
          iunfold txnPermitOn
          isplitr
          · ipureintro; exact Ht
          iexact Hau
        iexists _; iexact Header
      (try wp_auto)
      icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, #HLq, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, Hfail⟩)
      · subst Herr
        have Hrq : rq' = apply.withHeader (irrTxn tw) hm := Hwire
        subst Hrq
        iunfold appliedOkM at Hok
        icases Hok with ⟨%x, %x', %oc, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, -, Hrcpt, %Hwf, -⟩
        obtain ⟨Hstep, Hfl, Hskip, Hmo, -⟩ := Hstep0
        have Hk : apply.dispatchKind (apply.withHeader (irrTxn tw) hm) = .txn := by
          simp [apply.dispatchKind, apply.withHeader, irrTxn, apply.irrEmpty]
        have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
        iunfold apply.dispatchAnswer at Hans
        rw [Hk] at *
        icases Hans with ⟨%t', %pr, %Htp, Hpo⟩
        obtain ⟨Ht', Hresp⟩ := Htp
        subst Hresp
        ihave %Hap := apply.txnAnswerIs_nil _ _ _ _ _ $$ Hpo
        obtain ⟨log', rfl⟩ := Hap
        simp only [apply.txnAnswerIs]
        icases Hpo with ⟨Hpo, Hhdr, #Hrtc⟩
        simp only [apply.txnOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte] at *
        icases Hpo with ⟨#Hpo, Hns⟩
        ihave %Hprn : ⌜pr ≠ null⌝ $$ []
        · ihave #Hr := Hpo
          iunfold txn.txnResponseIs at Hr
          icases Hr with ⟨%Hn, -⟩
          ipureintro; exact Hn
        wp_auto_lc 1
        -- the transaction's result, with its token: granted at the state its entry met
        icases txnQhOn_res ρ.kv tw γc Q hm Lq x.log log' skip Hmo $$ HQq with ⟨%Hlt, #HQr⟩
        -- (auth-lease S3b D7) a committed transaction's leases live at the model's table (`authTie`)
        have Hlive := fun hne => txnLeaseLive_of_tie _ x.log _ tw hm _ skip
          (modelOutM_true_table ρ.kv _ Lq x.log _ Hmo) hne
        imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
        (try wp_auto)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        simp only [Bool.false_eq_true, ↓reduceIte]
        ileft
        isplitr
        · ipureintro; exact ⟨by first | rfl | trivial, Hprn⟩
        isplitl; rotate_left
        · iintro !> %-
          iexists tw, hm, Lq
          isplitr
          · ipureintro
            exact ⟨by first | rfl | trivial, grantedAt_of_applied ρ.kv _ Lq x.log log' skip
              (by rw [dispatchKind_withHeader, irrTxn_kind]; rfl) Hmo⟩
          isplitr
          · iexact Hhb
          iexact HpAf
        iunfold txnAppliedOk
        iexists tw, hm, apply.withHeader (irrTxn tw) hm, t', x, x', log', skip
        simp only [apply.txnOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
        iframe Hhdr Hrtc Hcert Hpo HMint Hwit Hcok Hrcpt
        isplitr
        rotate_left
        · isplitr
          · ipureintro; exact Hwf
          have ht' : t' = tw.toModel := by
            simp [apply.withHeader, irrTxn] at Ht'
            exact Ht'.symm
          iexists kvLeases ρ.kv Lq; iframe HQ; ipureintro
          refine ⟨?_, fun hne => ?_⟩
          · rintro (h | h)
            · simp_all
            · exact Hlt h
          · rw [ht']; exact Hlive hne
        ipureintro
        refine ⟨trivial, Hwire, Ht', ?_, Hstep, Hfl' log' false rfl, Hskip⟩
        simp [apply.withHeader, irrTxn] at Ht'
        exact Ht'.symm
      · obtain ⟨rfl, Hne⟩ := Hre
        (try wp_auto)
        rcases err with ei | _
        · wp_auto_lc 1
          icases Hfail with (⟨%hm, %rq', %Hwire, Herr, #Hhb⟩ | ⟨#HpE, HpF0, Hdep, -⟩)
          · subst Hwire
            imod txnRefusedRes_intro true E ρ tw hro hm F _ _ γc Q
                (fun L lb skip hmo => ⟨_, txnQhOn_disp ρ.kv tw γc Q hm L lb (.rejected .backend) skip
                  (fun h => by cases h) hmo⟩)
                $$ PkgAuth PkgErrors Herr Htok Hlc1 with ⟨Herr, HrR⟩
            wp_apply HEnd
            (try wp_auto)
            iapply HΦ
            iframe Hlt
            isplitl [Hsr Hlr Hrr Hard]
            · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
            simp only [Bool.false_eq_true, ↓reduceIte]
            iright
            isplitr
            · ipureintro; exact ⟨by first | rfl | trivial, Hne⟩
            iframe HaE
            iunfold txnErrOkM
            iexists tw
            isplitr; · ipureintro; rfl
            ileft; iexists hm, _; iframe Herr HrR Hhb
            ipureintro; rfl
          · wp_apply HEnd
            (try wp_auto)
            iapply HΦ
            iframe Hlt
            isplitl [Hsr Hlr Hrr Hard]
            · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
            simp only [Bool.false_eq_true, ↓reduceIte]
            iright
            isplitr
            · ipureintro; exact ⟨by first | rfl | trivial, Hne⟩
            iframe HaE
            iunfold txnErrOkM
            iexists tw
            isplitr; · ipureintro; rfl
            iright; iframe HpE HpF0 Hdep
        · exact absurd rfl Hne
  · -- read-only: as `Range`, through `doSerialize`; the modes differ from the auth check on
    have Hg := Hgets hro
    cases hon : E.authOn
    · -- auth off
      have hMoff : E.authMode = .off := by
        unfold apply.AEnv.authOn at hon
        first | exact E.authOff (by assumption) | exact E.authOff (by simp_all [apply.AEnv.authOn])
      have hDS := EtcdServer.doSerialize.spec_off hDS
      simp only [txnReadOkM_false, srvAppliedInvM_false, srvKVInvsM_false, kvStM_false,
        isServerReqM_false, isServerReadM_false]
      (try isimp only [↓reduceIte] at Hnp)
      icases Hnp with ⟨-, -, Hnp⟩
      ipersist s
      ipersist r
      ipersist ctx
      (try wp_auto)
      wp_apply hSer r t $$ []
      · iframe Hrt
      -- `if !IsTxnSerializable(r)`, joined (`wp_join`): the read index (or its error's return), or
      -- nothing; the rest, from the deferred closure on (`txn_tail`), is verified once
      wp_join (Q := fun v => iprop(trace_ptr ↦ trc ∗ srvReadReader s γr ∗
          traceutil.ownTrace trc false ∗
          ((⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ Loc.null ∗ «$res1_ptr» ↦ GoInterface.nil ∗
              ∃ logR : mvcc.Log, ⌜2 ≤ logR.length ∧ F <+: logR⌝ ∗
              □ srvApi.kvLogLb E.γs logR ∗
              □ (if txn.txnSerializable t then iprop(True) else readLogOk γr c logR : IProp GF) ∗
              □ (if txn.txnSerializable t then iprop(True) else
                ∃ g' : GName, readWitAt γr Qr g' logR : IProp GF)) ∨
           (∃ rei : GoInterfaceOk, ⌜v = returnVal #()⌝ ∗
              applyErrIs (GoInterface.ok rei) ∗ readErrIs (GoInterface.ok rei) ∗ «$res0_ptr» ↦ Loc.null ∗
              «$res1_ptr» ↦ (GoInterface.ok rei : GoInterface)))))
        at (if: _ then _ else _) with [trace Hrr Hown0 Hnp «$res0» «$res1»]
      · cases hsl : txn.txnServedLocally t
        · (try wp_auto)
          iunfold srvReadReader at Hrr
          icases Hrr with ⟨%rd, #Hrd0, Hrr⟩
          icombine Hread Hrd0 gives %Hrdeq
          subst Hrdeq
          imod saved_pred_alloc Qr DFrac.discard trivial with ⟨%g, #Hg⟩
          ihave #Hdep : kvDep (GF := GF) γr.kv Qr $$ [Hnp]
          · iexact Hnp
          wp_apply HisRead' $$ %ctx2 %_ %c %g %Qr [Hrr]
            as %rerr ⟨Hrr, #HrE, #HrdE, Hri⟩
          · iframe Hdep Hg Hctx2 Hcal; iframe Hrr
          ihave Hrr : srvReadReader s γr $$ [Hrr]
          · iunfold srvReadReader; iexists _; iframe Hread Hrr
          (try wp_auto)
          wp_apply hStep trc false _ slice.nil $$ [$Hown0] as Hown0
          · iapply traceutil.ownFields_nil
          (try wp_auto)
          cases rerr with
          | ok rei =>
            wp_auto
            iframe trace Hrr Hown0
            iright
            iexists rei
            iframe HrE HrdE «$res0» «$res1»
            ipureintro; rfl
          | nil =>
            ihave #Hri' := Hri $$ %rfl
            icases Hri' with ⟨-, #Hsv⟩
            imod readServed_logR s E γr c g Qr log₀ $$ Hainv Hsv Hg Hc0
              with ⟨%logR, #HcR, %HpR, #HrlR, #HwR⟩
            wp_auto
            iframe trace Hrr Hown0
            ileft
            iframe «$res0» «$res1»
            isplitr
            · ipureintro; rfl
            iexists logR
            isplitr
            · ipureintro; exact ⟨Nat.le_trans Hl0 HpR.length_le, HL0.2.trans HpR⟩
            isplitr
            · iexact HcR
            -- (the fork's `35bf587b6`) a transaction without operations takes the read index too,
            -- though `txnSerializable` holds of it: then the posts need nothing
            cases txn.txnSerializable t <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · isplitr
              · imodintro; iexact HrlR
              imodintro; iexists g; iexact HwR
            · isplitr <;> imodintro <;> itrivial
        · (try wp_auto)
          iframe trace Hrr Hown0
          ileft
          iframe «$res0» «$res1»
          isplitr
          · ipureintro; rfl
          iexists log₀
          simp only [txn.txnSerializable_of_servedLocally t hsl, ↓reduceIte]
          isplitr
          · ipureintro; exact ⟨Hl0, HL0.2⟩
          isplitr
          · iexact Hc0
          isplitr <;> imodintro <;> itrivial
      iintro ⟨trace, Hrr, Hown0, (⟨%Hv, «$res0», «$res1», %logR, ⟨%HlR, %HFR⟩, #HcR, #HriO, #HwO⟩ | ⟨%rei, %Hv, #HrE, #HrdE, «$res0», «$res1»⟩)⟩
      · subst Hv
        wp_auto
        txn_tail
      · -- the read index's error: returned
        subst Hv
        wp_auto
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        (try rw [hro]); (try simp only [↓reduceIte])
        iframe Hcred
        iright
        ihave #HrW := txnWhyOut_read s E.authMode n tok t _ $$ HrdE
        ihave #HrR : txnRoErrIs (GF := GF) _ $$ []
        · unfold txnRoErrIs; iright; ileft; iexact HrdE
        iframe HrE HrW HrR
        ipureintro; intro h; cases h

    · -- auth on
      obtain ⟨γa, hM⟩ : ∃ γa, E.authMode = .on γa := by
        unfold apply.AEnv.authOn at hon
        cases hM : E.authMode with
        | offN γo => obtain rfl := E.offN_default hM; simp_all [auth.AuthMode.isOn]
        | any => exact absurd hM (Hro2 hro).2
        | on γa => exact ⟨γa, rfl⟩
      have hDS := hDS s E ρ γr
      rw [hon] at hDS
      ihave #HtokR : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
      · iintro !> -; iapply HtokC2; ipureintro; first | rfl | exact hon
      have hCTA := hLb
      (try isimp only [↓reduceIte] at Hnp)
      icases Hnp with ⟨#HaLb, #Hpub, Hnp⟩
      ihave #⟨%tw, %Htw, #HrtW⟩ := txn.txnRequestIs_W _ t $$ Hrt
      -- (E3v) the store's range check at a reader's lower bound (E3s), and `n` in the mode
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
      ipersist s
      ipersist r
      ipersist ctx
      (try wp_auto)
      wp_apply hSer r t $$ []
      · iframe Hrt
      -- `if !IsTxnSerializable(r)`, joined (`wp_join`): the read index (or its error's return), or
      -- nothing; the rest, from the deferred closure on (`txn_tail`), is verified once
      wp_join (Q := fun v => iprop(trace_ptr ↦ trc ∗ srvReadReader s γr ∗
          traceutil.ownTrace trc false ∗
          ((⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ Loc.null ∗ «$res1_ptr» ↦ GoInterface.nil ∗
              ∃ logR : mvcc.Log, ⌜2 ≤ logR.length ∧ F <+: logR⌝ ∗
              □ srvApi.kvLogLb E.γs logR ∗
              □ (if txn.txnSerializable t then iprop(True) else readLogOk γr c logR : IProp GF) ∗
              □ (if txn.txnSerializable t then iprop(True) else
                ∃ g' : GName, readWitAt γr Qr g' logR : IProp GF) ∗
              □ (∃ nA : Nat, ⌜n ≤ nA⌝ ∗ auth.authPubLbM (.on γa) nA ∗
                (if txn.txnSerializable t then iprop(True) else authFloorAt (.on γa) γr c nA))) ∨
           (∃ rei : GoInterfaceOk, ⌜v = returnVal #()⌝ ∗
              applyErrIs (GoInterface.ok rei) ∗ readErrIs (GoInterface.ok rei) ∗ «$res0_ptr» ↦ Loc.null ∗
              «$res1_ptr» ↦ (GoInterface.ok rei : GoInterface)))))
        at (if: _ then _ else _) with [trace Hrr Hown0 Hnp «$res0» «$res1»]
      · cases hsl : txn.txnServedLocally t
        · (try wp_auto)
          iunfold srvReadReader at Hrr
          icases Hrr with ⟨%rd, #Hrd0, Hrr⟩
          icombine Hread Hrd0 gives %Hrdeq
          subst Hrdeq
          imod saved_pred_alloc Qr DFrac.discard trivial with ⟨%g, #Hg⟩
          ihave #Hdep : kvDep (GF := GF) γr.kv Qr (kvStM true γr.kv) $$ [Hnp]
          · iexact Hnp
          wp_apply HisRead' $$ %ctx2 %_ %c %g %Qr [Hrr]
            as %rerr ⟨Hrr, #HrE, #HrdE, Hri⟩
          · iframe Hdep Hg Hctx2 Hcal; iframe Hrr
          ihave Hrr : srvReadReader s γr $$ [Hrr]
          · iunfold srvReadReader; iexists _; iframe Hread Hrr
          (try wp_auto)
          wp_apply hStep trc false _ slice.nil $$ [$Hown0] as Hown0
          · iapply traceutil.ownFields_nil
          (try wp_auto)
          cases rerr with
          | ok rei =>
            wp_auto
            iframe trace Hrr Hown0
            iright
            iexists rei
            iframe HrE HrdE «$res0» «$res1»
            ipureintro; rfl
          | nil =>
            ihave #Hri' := Hri $$ %rfl
            icases Hri' with ⟨-, #Hsv⟩
            imod readServed_logRM true s E γr c g Qr log₀ $$ Hainv Hsv Hg Hc0
              with ⟨%logR, #HcR, %HpR, #HrlR, #HwR, #HpF⟩
            -- (E3u) the checks' floor: the auth state at the applied log through the read index
            ihave ⟨%nA, %HnA, #HnAlb, #Hfl⟩ := authFloor_of_pubFrom E γr γa c n hM $$ Hpub' HpF
            wp_auto
            iframe trace Hrr Hown0
            ileft
            iframe «$res0» «$res1»
            isplitr
            · ipureintro; rfl
            iexists logR
            isplitr
            · ipureintro; exact ⟨Nat.le_trans Hl0 HpR.length_le, HL0.2.trans HpR⟩
            isplitr
            · iexact HcR
            -- (the fork's `35bf587b6`) a transaction without operations takes the read index too,
            -- though `txnSerializable` holds of it: then the posts need nothing but the floor's bound
            cases txn.txnSerializable t <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · isplitr
              · imodintro; iexact HrlR
              isplitr
              · imodintro; iexists g; iexact HwR
              imodintro
              iexists nA
              iframe HnAlb Hfl
              ipureintro; exact HnA
            · isplitr
              · imodintro; itrivial
              isplitr
              · imodintro; itrivial
              imodintro
              iexists nA
              iframe HnAlb
              ipureintro; exact HnA
        · (try wp_auto)
          iframe trace Hrr Hown0
          ileft
          iframe «$res0» «$res1»
          isplitr
          · ipureintro; rfl
          iexists log₀
          simp only [txn.txnSerializable_of_servedLocally t hsl, ↓reduceIte]
          isplitr
          · ipureintro; exact ⟨Hl0, HL0.2⟩
          isplitr
          · iexact Hc0
          isplitr
          · imodintro; itrivial
          isplitr
          · imodintro; itrivial
          imodintro
          iexists n
          iframe Hpub'
          ipureintro; exact Nat.le_refl _
      iintro ⟨trace, Hrr, Hown0, (⟨%Hv, «$res0», «$res1», %logR, ⟨%HlR, %HFR⟩, #HcR, #HriO, #HwO,
        ⟨%nA, %HnA, #HnAlb, #Hfl⟩⟩ | ⟨%rei, %Hv, #HrE, #HrdE, «$res0», «$res1»⟩)⟩
      · subst Hv
        -- (E3s, E3u) the store's range check at the bound `nA ≥ n`
        ihave #HauR := HLb' $$ %nA HnAlb
        ihave #HauW := apply.isAuthStoreRangeLbW_of_LbR _ _ _ _ $$ HauR
        wp_auto
        txn_tailOnR
      · -- the read index's error: returned
        subst Hv
        wp_auto
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        (try rw [hro]); (try simp only [↓reduceIte])
        iframe Hcred
        iright
        ihave #HrW := txnWhyOut_read s E.authMode n tok t _ $$ HrdE
        ihave #HrR : txnRoErrIs (GF := GF) _ $$ []
        · unfold txnRoErrIs; iright; ileft; iexact HrdE
        iframe HrE HrW HrR
        ipureintro; intro h; cases h


end proof

end EtcdGrove
end Perennial
