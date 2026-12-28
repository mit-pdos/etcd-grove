/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Range.lean`. Lean-first (no Rocq
counterpart); the request path's unit 3b (2026-10-12).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiLemmas
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Range
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__doSerialize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthDerive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetKey
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetRangeEnd
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetRevision
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetLimit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetCountOnly
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetKeysOnly
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Step
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__AddField
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__LogIfLong
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.«attribute».String
public import Spec.go_opentelemetry_io.otel.«attribute».Int64
public import Spec.go_opentelemetry_io.otel.«attribute».Bool
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveReadOnlyRangeRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__String
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnSizeOk
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Range
public import Spec.strconv.FormatBool
public import Perennial.Spec.time.Duration__Seconds
public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamChunk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactMode
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws

@[expose] public section

-- Build speed: the unused-variables linter cost 1.0s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- What `Range`'s deferred trace reads of a response: `nil`, or its `Kvs`, `Header` and the
header's `Revision` (read-only). -/
def rangeRespShow (resp : Loc) : IProp GF :=
  iprop(⌜resp = null⌝ ∨ ∃ (h : Loc) (sl : GoSlice) (rv : w64),
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦□ sl ∗
    structFieldRef etcdserverpb.RangeResponse go!"Header" resp ↦□ h ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv)

theorem rangeResult_show (resp : Loc) (err : GoInterface) (log : mvcc.Log) (rev : w64) (crev : Int)
    (o : OpFull) (wt : Bool) :
    txn.rangeResult (GF := GF) resp err log rev crev o wt ⊢ rangeRespShow resp := by
  iunfold txn.rangeResult
  iunfold rangeRespShow
  iintro (⟨%H, -⟩ | ⟨%H, -⟩ | ⟨-, %kvs, %more, #Hr, -⟩ | ⟨%H, -⟩)
  · ileft; ipureintro; exact H.2
  · ileft; ipureintro; exact H.2.2.2.1
  · iunfold txn.rangeResponseIs at Hr
    icases Hr with ⟨-, %h, %sl, %ps, #Hh, -, #Hrv, #Hk, -⟩
    iright
    iexists h, sl, rev
    iframe #
  · ileft; ipureintro; exact H.2.2

/-- What `WarnOfExpensiveReadOnlyRangeRequest` needs of a range's answer (unit P4, 2026-10-14):
no response, or one whose `Kvs` it reads and whose `proto.Size` returns lent the header's id
fields (`rangeHdr`: a response comes with no error). -/
theorem rangeResult_warn (hSize : RangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (resp : Loc) (err : GoInterface) (log : mvcc.Log) (rev : w64) (crev : Int) (o : OpFull)
    (wt : Bool) :
    txn.rangeResult (GF := GF) resp err log rev crev o wt ∗ txn.rangeRtIf resp err ⊢
      ⌜resp = null⌝ ∨
        (∃ sl : GoSlice, structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦□ sl) ∗
        txn.sizeOk (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #resp)
          (txn.rangeHdr resp err) := by
  iunfold txn.rangeResult
  iintro ⟨(⟨%H, -⟩ | ⟨%H, -⟩ | ⟨%H, %kvs, %more, #Hr, -⟩ | ⟨%H, -⟩), #Hrti⟩
  · ileft; ipureintro; exact H.2
  · ileft; ipureintro; exact H.2.2.2.1
  · iright
    ihave #Hr' := Hr
    iunfold txn.rangeResponseIs at Hr'
    icases Hr' with ⟨-, %h, %sl, %ps, -, -, -, #Hk, -⟩
    isplitl []
    · iexists sl; iexact Hk
    iunfold txn.rangeRtIf at Hrti
    icases Hrti with (%He | #Hrt)
    · exact absurd H.2.1 He
    ihave #Hsz := txn.sizeOk_rangeRespRt hSize resp _ kvs more _ $$ [$Hr $Hrt]
    iunfold txn.sizeOk at Hsz
    iunfold txn.sizeOk
    iintro !> %Φ !> ⟨#Hp, HP⟩ HΦ
    iunfold txn.rangeHdr at HP
    ihave Hh := HP $$ %H.2.1
    wp_apply Hsz $$ [$Hp $Hh] as %n Hh
    iapply HΦ
    iunfold txn.rangeHdr
    iintro -
    iexact Hh
  · ileft; ipureintro; exact H.2.2

instance readIndexOk_persistent_r (γr : ReadNames) (c : w64) :
    Persistent (readIndexOk (GF := GF) γr c) := by
  unfold readIndexOk; infer_instance

/-- A range's answer without error has a response. -/
theorem rangeResult_nil_ne (resp : Loc) (log : mvcc.Log) (rev : w64) (crev : Int) (o : OpFull)
    (wt : Bool) :
    txn.rangeResult (GF := GF) resp GoInterface.nil log rev crev o wt ⊢ ⌜resp ≠ null⌝ := by
  iunfold txn.rangeResult
  iintro (⟨-, %ef, -, %He⟩ | ⟨-, #He⟩ | ⟨-, %kvs, %more, #Hr, -⟩ | ⟨-, %ec, -, %He⟩)
  · cases He
  · ihave %Hn := mvcc.rangeKeysErr_ne_nil _ $$ He
    exact absurd rfl Hn
  · iunfold txn.rangeResponseIs at Hr
    icases Hr with ⟨%Hn, -⟩
    ipureintro; exact Hn
  · cases He

/-- **A range's error, identified** (`rangeErrOut`; k8s etcd3 7c-2 part 2, S3): from the store's
`rangeResult` at the error, with the read's facts at the log read (`rangeErrAt`). -/
theorem rangeErrOut_of_result (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (resp : Loc) (ei : GoInterfaceOk)
    (log : mvcc.Log) (crev : Int)
    (hl : mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log ∧ -1 ≤ crev ∧
      crev ≤ (log.length : Int) - 1) :
    srvApi.kvLogLb (GF := GF) E.γs log ⊢ □ E.Nx log -∗ ⧖ (mvcc.logCh log) -∗ □ E.Cp crev -∗
      (if o.base.serializable then iprop(True) else readLogOk γr c log) -∗
      (if o.base.serializable then iprop(True) else
        ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L) -∗
      txn.rangeResult resp (GoInterface.ok ei) log (W64 ((log.length : Int) - 1)) crev o true -∗
      rangeErrOut E γr c F o Q (GoInterface.ok ei) := by
  iintro #Hc #Hok #Hrc #Hlb #Hrl #HQ
  iunfold txn.rangeResult
  iintro (⟨%H, %ef, #Hef, %He⟩ | ⟨%H, #He⟩ | ⟨%H, -⟩ | ⟨%H, %ec, #Hec, %He⟩)
  · iunfold rangeErrOut
    ileft
    iexists ef
    iframe Hef
    isplitr
    · ipureintro; exact He
    iunfold rangeErrAt
    iexists log, crev
    iframe Hc Hok Hrc Hlb Hrl HQ
    ipureintro
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2, H.1⟩
  · iunfold rangeErrOut
    iright; iright; iright; iright
    iexact He
  · cases H.2.1
  · iunfold rangeErrOut
    iright; ileft
    iexists ec
    iframe Hec
    isplitr
    · ipureintro; exact He
    iunfold rangeErrAt
    iexists log, crev
    iframe Hc Hok Hrc Hlb Hrl HQ
    ipureintro
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2, H.1, H.2.1⟩

/-- An auth check's error identified (`rangeErrOut`'s auth case; or `ErrStopped`, of a closed auth store). -/
theorem rangeErrOut_auth (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface) :
    apply.authChkErrIs (GF := GF) E.authMode err ⊢ rangeErrOut E γr c F o Q err := by
  iunfold apply.authChkErrIs
  iunfold apply.authCheckOut
  iintro ⟨-, (⟨#H, -⟩ | #H)⟩
  · iunfold rangeErrOut
    iright; iright; ileft
    iexact H
  · ihave #H' := readErrIs_of_authStopped _ _ $$ H
    iunfold rangeErrOut
    iright; iright; iright; ileft
    iexact H'

/-- The read index's error identified (`rangeErrOut`'s read case). -/
theorem rangeErrOut_read (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface) :
    readErrIs (GF := GF) err ⊢ rangeErrOut E γr c F o Q err := by
  iintro #H
  iunfold rangeErrOut
  iright; iright; iright; ileft
  iexact H

set_option hygiene false in
/-- The deferred closure from `LogIfLong` on, then the span's `End`. -/
local macro "range_defer_c" : tactic => `(tactic| (
  icases Hown with ⟨%teL, HownL⟩
  wp_apply hLong trc teL _ $$ [HownL]
  · iexact HownL
  (try wp_auto)
  wp_apply (time.wp_Since _) $$ [Hmclk] as %_ -
  all_goals try iexact Hmclk
  (try wp_auto)
  wp_apply hSec as %_ -
  (try wp_auto)
  wp_apply hFB as %fb %Hfb
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  (try wp_auto)
  wp_apply Hhl _ _ _ $$ [Hlsl] as %_ ⟨%oi, %Hoi, #Hobs, -⟩
  · iframe #; iframe Hlsl; ipureintro
    refine (prometheus.labelValuesOk_two _ _ _ _ (by decide) ?_)
    rw [Hfb]; split <;> decide
  subst Hoi
  iunfold prometheus.observerSpec at Hobs
  (try wp_auto)
  wp_apply Hobs
  (try wp_auto)
  wp_apply HEnd
  (try wp_auto)))

set_option hygiene false in
/-- The deferred closure from the trace's fields on. -/
local macro "range_defer_b" : tactic => `(tactic| (
  wp_join with [resp trace Hown]
  · iunfold rangeRespShow at Hshow
    icases Hshow with (%Hn | ⟨%h, %sl, %rv', #HKvs, #Hhd, #Hrv⟩)
    · exact absurd Hn Hif
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fs ⟨Hfs, -⟩
    (try wp_auto)
    icases Hown with ⟨%teA, HownA⟩
    wp_apply hAdd trc teA _ _ _ $$ [HownA Hfs] as ⟨HownA, -⟩
    · iframe HownA Hfs
      ipureintro
      exact traceutil.fieldsWf_cons_int _ _ _ (.int _) _
        (traceutil.fieldsWf_cons_int _ _ _ (.int64 _) _ traceutil.fieldsWf_nil)
    ihave Hown : iprop(∃ te, traceutil.ownTrace trc te) $$ [HownA]
    · iexists teA; iexact HownA
    wp_join_done
  range_defer_c))

set_option hygiene false in
/-- The deferred trace and metrics closure, then the span's `End` (at any return). -/
local macro "range_defer" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply (hWarn _ _ _ _ respv _ (txn.rangeHdr respv _)) $$ [Hhdr] as Hhdr
  · isplitr; · iexact Hlgn
    isplitr; · iexact Hstr
    iframe Hhdr
    iapply rangeResult_warn hSize _ _ _ _ _ _ _
    iframe Hres Hrti
  (try wp_auto)
  range_defer_b))

set_option hygiene false in
/-- From `doSerialize` on (E3s): the check at the reader's lower bound (`HIRP` a `permCheck3Lb`), the
read at the model (no-mode N3 m5a: at either auth setting; until then also `range_tail`, auth off). -/
local macro "range_tailOn" : tactic => `(tactic| (
  wp_apply (hDS ctx2 tok _ _
    iprop(resp_ptr ↦ (null : Loc) ∗ err_ptr ↦ GoInterface.nil ∗
      mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s)
    iprop(∃ (respv : Loc) (errv : GoInterface) (log : mvcc.Log) (crev : Int), resp_ptr ↦ respv ∗
      err_ptr ↦ errv ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗
      srvApi.kvLogLb E.γs log ∗ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗ E.Cp crev ∗
      ⌜logR <+: log ∧ log.length + 0 + 3 ≤ 2 ^ 63 ∧ log ≠ [] ∧ mvcc.LogWf' log ∧ -1 ≤ crev ∧
        crev ≤ (log.length : Int) - 1⌝ ∗
      txn.rangeResult respv errv log (W64 ((log.length : Int) - 1)) crev o true ∗
      txn.rangeHdr respv errv ∗ txn.rangeRtIf respv errv ∗ (∃ te, traceutil.ownTrace trc te))
    (fun info => apply.rangeClassFrom E.authMode nA info o)
    (fun info err => iprop(auth.permRefusalM E.authMode nA info o.key e .read err ∨ auth.authStopped E.authMode err)) trc false nA)
      $$ [resp err Hsr Hlr Hown0 Hard] as %serr Hds
  · iframe #
    isplitr
    · iintro %a %info %dq !> %Φ' ⟨Ha, Hard, HGc⟩ HΦ'
      wp_auto
      rw [Haui]
      (try wp_auto)
      wp_bind (App (App (App (Val _) (Val #a)) (Val #ksl)) (Val #esl))
      iapply HIRP $$ [Ha Hard]
      · iframe Ha Hks Hes Hard; ipureintro; exact Hkb
      inext
      iintro %perr ⟨Ha, -, -, Hard, #HpC⟩
      ihave ⟨#HpE0, #Hpv0, #Hpr0⟩ := apply.authCheckOut_split _ _ _ $$ HpC
      wp_auto
      iapply HΦ'
      iframe Ha Hard HGc
      isplitr
      · rw [hM]; iexact HpE0
      isplitr
      · iintro %Hpn
        ihave ⟨#Hpv, -⟩ := Hpv0 $$ %Hpn
        subst Hpn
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
        icases Hpr0 with (⟨-, #Hpr⟩ | #Hs)
        · ileft; iexact Hpr
        · iright; iexact Hs
    isplitr
    · iintro !> %Φ' ⟨⟨Hresp, Herr, Hsr, Hlr⟩, Hown0, -⟩ HΦ'
      wp_auto
      wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
      · iframe #; iframe Hlr
      (try wp_auto)
      wp_apply hKV s w.kv $$ []
      · iframe #
      (try wp_auto)
      -- (the `lean` merge, R6) `txn.Range` over mvcc's API, at the store invariant's read
      -- update from the read's floor `logR`, with the call's reader token
      irename Hsr => Hmr
      ihave HAU := srvApi.au_read (Nx := E.Nx) (Cp := E.Cp) HpL HrL E.kv E.γ E.γs logR $$ HkS HcR
      ihave #HrAt := (txn.rangeRequestIs_at r o).mp $$ Hr
      wp_apply (hRange ctx2 _ false w.lg w.kv E.γ r DFrac.discard o true (some trc) false
          (srvApi.kvReadAtG E.Nx E.Cp E.γs logR)) $$ [Hmr Hown0 HAU]
        as %respv %trv %errv ⟨Hmr, -, %Htrv, HownF, %Hteq, %σ, Hq, -, #Hres, Hhdr, #Hrti, -⟩
      · iframe # Hmr
        isplitl [Hown0]
        · simp only [traceutil.ownTraceOpt]; iexact Hown0
        simp only [Bool.false_eq_true, ↓reduceIte]
        isplitr
        · itrivial
        isplitr
        · ipureintro; exact Hvst
        iunfold srvApi.auRead at HAU
        iexact HAU
      ihave Hown : iprop(∃ te, traceutil.ownTrace trv te) $$ [HownF]
      · iexists false; iexact HownF
      iunfold srvApi.kvReadAtG at Hq
      icases Hq with ⟨%Hpre, #Hcert, #Hrok, #Hrc, #Hcp, %Hσ⟩
      have Hwf := (mvcc.api.reach_logWf σ Hσ.1).1
      have Hst2 : 2 ≤ σ.log.length := by
        have := (srvApi.reach_prefix σ Hσ.1).1.length_le
        simpa [mvcc.api.mvccStart] using this
      have hrev : (W64 (σ.rev : Int) : w64) = W64 ((σ.log.length : Int) - 1) := by
        rw [mvcc.api.MvccState.rev]
        show W64 ((σ.log.length - 1 : Nat) : Int) = W64 ((σ.log.length : Int) - 1)
        congr 1
        omega
      ihave #Hres' : txn.rangeResult respv errv σ.log (W64 ((σ.log.length : Int) - 1)) σ.crev o true
        $$ []
      · rw [← hrev]; iexact Hres
      have htv := Hteq trc rfl rfl
      subst htv
      ihave Hsr : iprop(mvcc.api.mvccReaders E.γ 1) $$ [Hmr]
      · iexact Hmr
      iapply HΦ'
      iexists respv, errv, σ.log, σ.crev
      iframe Hres' Hcert Hrok Hrc Hcp Hrti
      iframe
      ipureintro
      refine ⟨Hpre, by have := Hσ.2; omega, ?_, Hwf, (txn.reach_crev σ Hσ.1).1, ?_⟩
      rotate_left
      · have hc := (txn.reach_crev σ Hσ.1).2
        rw [mvcc.api.MvccState.rev] at hc
        omega
      intro h; rw [h] at Hst2; simp at Hst2
    iframe
  icases Hds with ⟨Hard, (⟨%Hs0, ⟨%infoc, #Hcls, #Hib⟩, %respv, %errv, %log, %crev, resp, err, Hsr, Hlr, #Hcert, #Hrok, #Hrc, #Hcp, %Hlog, #Hres, Hhdr, #Hrti, Hown⟩ |
    ⟨%Hs0, #HsE, HsW, Hg⟩)⟩
  · subst Hs0
    ihave #Hshow := rangeResult_show _ _ _ _ _ _ _ $$ Hres
    rcases errv with ei | _
    · wp_auto_lc 6
      ihave HQf : iprop(|={⊤}=> (if o.base.serializable then iprop(True) else
          ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L)) $$
          [Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6]
      · cases hso : o.base.serializable
        · simp only [hso, Bool.false_eq_true, ↓reduceIte]
          icases HwO with ⟨%g', #Hw'⟩
          ihave #Hw'' := readWitAt_mono γr Q g' logR log Hlog.1 $$ Hw'
          iapply readWit_fireOn s E γr Q g' log $$ Hainv Hkvi Hw'' Hrok
          iapply lc_join6 $$ Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6
        · simp only [hso, ↓reduceIte]
          imodintro; itrivial
      imod HQf with #HQf
      range_defer
      ihave ⟨%Hrn0, #HeE⟩ := rangeResult_errIs _ _ _ _ _ _ _ (by intro h; cases h) Hleaf $$ HFut HCmp HCtxE Hres
      ihave #HrlL := (readLogOk_if_mono _ γr c logR log Hlog.1) $$ HriO
      have hlL : mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log ∧
          -1 ≤ crev ∧ crev ≤ (log.length : Int) - 1 := by
        have := Hlog.1.length_le
        exact ⟨Hlog.2.2.2.1, by omega, by omega, HFR.trans Hlog.1, Hlog.2.2.2.2⟩
      ihave #HeO := rangeErrOut_of_result E γr c F o Q respv ei log crev hlL $$
        Hcert Hrok Hrc Hcp HrlL [] Hres
      · iexact HQf
      iapply HΦ
      isplitl [Hsr Hlr Hrr Hard]
      · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
      iright
      ihave #HeW := rangeWhyOut_of_result s E.authMode n tok o respv ei log _ crev $$ Hres
      ihave #HeX := rangeIndexWhy_of_result s E.authMode n tok o respv ei log crev
        ⟨by have := hlL.2.1; omega, hlL.2.2.1, hlL.2.2.2.2.2⟩ $$ Hres
      ihave #HeR := rangeRefuseWhy_of_result s E.authMode γr c n tok o respv ei log _ crev $$ [] Hres
      · iframe #
      iframe HeE HeO HeW HeX HeR
      ipureintro; exact ⟨Hrn0, by intro h; cases h⟩
    · wp_auto_lc 6
      ihave HQf : iprop(|={⊤}=> (if o.base.serializable then iprop(True) else
          ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L)) $$
          [Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6]
      · cases hso : o.base.serializable
        · simp only [hso, Bool.false_eq_true, ↓reduceIte]
          icases HwO with ⟨%g', #Hw'⟩
          ihave #Hw'' := readWitAt_mono γr Q g' logR log Hlog.1 $$ Hw'
          iapply readWit_fireOn s E γr Q g' log $$ Hainv Hkvi Hw'' Hrok
          iapply lc_join6 $$ Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6
        · simp only [hso, ↓reduceIte]
          imodintro; itrivial
      imod HQf with #HQf
      range_defer
      ihave %Hrn1 := rangeResult_nil_ne _ _ _ _ _ _ $$ Hres
      iapply HΦ
      isplitl [Hsr Hlr Hrr Hard]
      · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, Hrn1⟩
      isplitl [Hcls]
      · iexists infoc, nA
        iframe Hcls
        isplitr
        · ipureintro; exact HnA
        isplitr
        · iexact Hib
        isplitr
        · rw [hM]; iexact HnAlb
        rw [hM]; iexact Hfl
      iunfold rangeReadOkM
      ihave #Hres2 : iprop(∃ crev' : Int,
          txn.rangeResult respv GoInterface.nil log (W64 ((log.length : Int) - 1)) crev' o true) $$ []
      · iexists crev; iexact Hres
      iexists log
      iframe Hcert Hrok Hrc Hres2
      isplitr
      · ipureintro
        have := Hlog.1.length_le
        exact ⟨Hlog.2.2.2.1, by omega, by omega, HFR.trans Hlog.1⟩
      isplitr
      · iapply (readLogOk_if_mono _ γr c logR log Hlog.1) $$ HriO
      isplitr
      · iexact HQf
      isplitl [Hhdr]
      · iunfold txn.rangeHdr at Hhdr
        iapply Hhdr
        ipureintro; rfl
      iunfold txn.rangeRtIf at Hrti
      icases Hrti with (%He | #Hrt)
      · exact absurd rfl He
      iexact Hrt
  · cases serr with
    | nil => exact absurd rfl Hs0
    | ok sei =>
      ihave %Hel := ownSlice_len _ _ _ $$ Hes
      have he : e = o.base.rangeEnd := by
        rw [Ho]; simp only [txn.rangeOpOf.proj_base]; exact apply.authEnd_eq esl e Hel.1 Hend
      ihave #HsWA := rangeWhy_of_serialWhy s E.authMode nA nA (Nat.le_refl _) _ o e he (GoInterface.ok sei)
        (by intro h; cases h) $$ HsW
      -- (error reasons, 2026-12-22) the refusal's reason at the check's own bound `nA`, past the read's floor
      -- (#102 item 6) `ErrStopped` is no permission error
      ihave #HsR : rangeRefuseWhy (GF := GF) s E.authMode γr c n tok o (GoInterface.ok sei) $$ []
      · icases HsWA with (#HsWA | #HsWA)
        · iapply rangeRefuseWhy_intro s E.authMode γr c n nA HnA
          iframe HpubA HsWA
          rw [hM]; imodintro; iexact Hfl
        · iapply rangeRefuseWhy_read s E.authMode γr c n tok o _ (by intro h; cases h) $$ []
          · iframe #
          iapply readErrIs_of_authStopped $$ HsWA
      ihave #HsW : rangeWhyOut (GF := GF) s E.authMode n tok o (GoInterface.ok sei) $$ []
      · iapply rangeWhyOut_of_whyStopped
        icases HsWA with (#HsWA | #HsWA)
        · ileft; iapply rangeWhy_mono s E.authMode n nA HnA _ o _ $$ HsWA
        · iright; iexact HsWA
      ihave #HsX : rangeIndexWhy (GF := GF) s E.authMode n tok o (GoInterface.ok sei) $$ []
      · icases HsWA with (#HsWA | #HsWA)
        · iapply rangeIndexWhy_of_why
          iapply rangeWhy_mono s E.authMode n nA HnA _ o _ $$ HsWA
        · iapply rangeIndexWhy_of_authStopped $$ HsWA
      icases Hg with (⟨⟨resp, err, Hsr, Hlr⟩, Hown0⟩ |
        ⟨%respv, %errv, %log, %crev, resp, err, Hsr, Hlr, #Hcert, #Hrok, #Hrc, #Hcp, %Hlog, #Hres, Hhdr, #Hrti, Hown⟩)
      · wp_auto
        ihave Hown : iprop(∃ te, traceutil.ownTrace trc te) $$ [Hown0]
        · iexists false; iexact Hown0
        wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
        · iframe #; iframe Hlr
        (try wp_auto)
        wp_apply (hWarn _ _ _ _ null _ iprop(True)) $$ []
        · isplitr; · iexact Hlgn
          isplitr; · iexact Hstr
          isplitr; · itrivial
          ileft; ipureintro; rfl
        (try wp_auto)
        range_defer_c
        iapply HΦ
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        iright
        ihave #HsE1 := apply.authChkErrIs_apply _ _ $$ HsE
        ihave #HsO := rangeErrOut_auth E γr c F o Q _ $$ HsE
        iframe HsE1 HsO HsW HsX HsR
        ipureintro; exact ⟨rfl, by intro h; cases h⟩
      · ihave #Hshow := rangeResult_show _ _ _ _ _ _ _ $$ Hres
        wp_auto
        range_defer
        iapply HΦ
        isplitl [Hsr Hlr Hrr Hard]
        · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
        iright
        ihave #HsE1 := apply.authChkErrIs_apply _ _ $$ HsE
        ihave #HsO := rangeErrOut_auth E γr c F o Q _ $$ HsE
        iframe HsE1 HsO HsW HsX HsR
        ipureintro; exact ⟨rfl, by intro h; cases h⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem EtcdServer.Range.wp_proof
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
    (hGKO : RangeRequest.GetKeysOnly.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hET : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hWarn : txn.WarnOfExpensiveReadOnlyRangeRequest.spec (GF := GF) (hG := hG))
    (hAdd : traceutil.Trace.AddField.spec (GF := GF) (hG := hG))
    (hLong : traceutil.Trace.LogIfLong.spec (GF := GF) (hG := hG))
    (hFB : strconv.FormatBool.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hWL : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hStep : traceutil.Trace.Step.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hRange : txn.Range.spec (GF := GF) (hG := hG))
    (HpL : mvcc.api.persistent.law (GF := GF)) (HrL : mvcc.api.mvccState_reachable.law (GF := GF))
    (hDS : EtcdServer.doSerialize.spec (GF := GF) (hG := hG))
    (hRStr : RangeRequest.String.spec (GF := GF) (hG := hG))
    (hSize : RangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG)) :
    EtcdServer.Range.spec (GF := GF) (hG := hG) := by
  have hRange := txn.Range.spec_ctx hRange
  intro s E ρ γr c ctx cd tok r o ot te Q F n hany
  wp_start as ⟨#Hsrv, #Hrd, #HaLb, #Hpub, Hcall, #Hctx, #Hlib, #Hspc, #HtokC, #Hct, Hto, #Hr, #HrC, %Hvst, #Hdep, #HF⟩
  imod machineClockLb_min with #Hmclk
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨#Hread, #HisRead, #Hkvf, #HisKV, %Hkveq0, #Hlef, #Hle, #Hauf, #Hau, #Hlgf,
    #Hlgn, #Hwad, #Hterm, ⟨%log₀', #Hc0', %Hl0'⟩, #Hainv, #Hkvi, -⟩
  ihave #HlgnO := zapLoggerOk_orNil _ $$ Hlgn
  -- (the `lean` merge, R6) the store invariant, for `txn.Range`'s read update
  ihave ⟨#HkS, %Hwit⟩ := srvKVInvsM_kvStoreInv s E γr $$ Hkvi
  haveI := Hwit.1
  haveI := Hwit.2.1
  haveI := Hwit.2.2.1
  haveI := Hwit.2.2.2
  -- the floor (the vertical slice's unit V2): the read opens at a log extending both the
  -- server's initial log and the caller's floor `F`
  ihave ⟨%log₀, #Hc0, %HL0⟩ := kvLogLb_join E.γs log₀' F $$ [$Hc0' $HF]
  have Hl0 : 2 ≤ log₀.length := Nat.le_trans Hl0'.1 HL0.1.length_le
  iunfold srvRdCall at Hcall
  icases Hcall with ⟨Hmr, Hlr, #Hcal, Hrr, Hard⟩
  ihave Hsr : iprop(mvcc.api.mvccReaders E.γ 1) $$ [Hmr]
  · iexact Hmr
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨⟨%hist, #Hhist, %Hhl⟩, -, -, ⟨%tr, #Htr⟩, ⟨-, -, -, -, -, -, -, -, -, %Hleaf⟩⟩, -⟩
  ihave #HCtxE := applyErrIs_of_isCtxErr $$ Hpkg
  ihave #Papply : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #HaInit : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Papply
  icases HaInit with ⟨-, -, ⟨-, -, -, -, #HFut, #HCmp, -⟩⟩
  ihave #Hstr : txn.stringerOk (GF := GF)
      (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #r) $$ []
  · ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    iunfold txn.stringerOk
    iexists _
    isplitr; · ipureintro; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (hRStr r o) $$ [] as %str -
    · iframe #
    iapply HΦ'
    itrivial
  ihave #Hr' := Hr
  iunfold txn.rangeRequestIs at Hr'
  icases Hr' with ⟨%Hrn, %ksl, %esl, %k, %e, %rev0, %limit, %order, %target, %ser, %ko, %co, %minM,
    %maxM, %minC, %maxC, #HK, #Hks, #HE, #Hes, #Hlim, #Hrev, -, -, #Hser, #Hko, #Hco, -, -, -, -, %Ho, %Hkb, %Hend⟩
  (try wp_auto)
  wp_apply hGK r ksl DFrac.discard $$ [] as -
  · iframe #; ipureintro; exact Hrn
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
  wp_apply hGR r rev0 DFrac.discard $$ [] as -
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAI64 as %a3 -
  (try wp_auto)
  wp_apply hGL r limit DFrac.discard $$ [] as -
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAI64 as %a4 -
  (try wp_auto)
  wp_apply hGC r co $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAB as %a5 -
  (try wp_auto)
  wp_apply hGKO r ko $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply hAB as %a6 -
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
  wp_apply (traceutil.Tracer.Start.spec_txn hTS) tr ctx cd _ _ $$ [] as %ctx1 %sp ⟨⟨%vs1, #Hctx1t, Hctx1w⟩, #Hctr1, #Hmd1, #Hsp, -, -, #Hlibw, -⟩
  · iframe #; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
  iunfold trace.isSpanRaw at HspR
  icases HspR with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  (try wp_auto)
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
  wp_apply hET ctx1 _ ot te w.lg _ _ $$ [Hto Hfl Hflc]
    as %ctx2 %trc ⟨⟨%Htrc, -⟩, Hown0, #Hct2, #Hmd2, %vs2, #Hctx2W, -, -, -, #Hlibw2⟩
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
  ihave #Hctx2 := Hctx2W $$ Hctx1t
  ihave #HdaDS := auth.ctxDoneAny_of_txnCtx _ _ $$ Hctx2
  ihave #Hlib2 := Hlibw2 $$ Hlib1
  ihave #HtokC2 : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
  · ihave #Htok1 := auth.ctxToken_transfer_gate ρ.kv.au ctx ctx1 tok $$ [$Hmd1 $HtokC]
    iapply auth.ctxToken_transfer_gate ρ.kv.au ctx1 ctx2 tok $$ [$Hmd2 $Htok1]
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
  (try wp_auto)
  ipersist s
  ipersist r
  ipersist ctx
  -- (no-mode N3 m5a, 2026-12-06) one path at either auth setting `ρ.kv.au`: the store runs at
  -- `.on γa` (every built server: the proposer's view, and `Range`'s premise excludes `.any`); with
  -- `ρ.kv.au = false` no token is needed (`doSerialize.spec`'s gate, `infoBoundM false`)
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  obtain ⟨γa, hM⟩ : ∃ γa, E.authMode = .on γa := by
    cases hM : E.authMode with
    | offN γo => rw [apply.AEnv.authOn_eq, hM] at hEon; cases hEon
    | any => exact absurd hM hany
    | on γa => exact ⟨γa, rfl⟩
  have hDS := hDS s E ρ γr
  -- (E3s) the store's range check at the reader's lower bound `n`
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
  ihave #HpkR : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HpkA : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave #HpkE : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #HpkM : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #HisRead' := isReadNotify_ctx _ _ _ $$ HpkR HisRead
  iunfold isReadNotifyCtx at HisRead'
  have Hser : o.base.serializable = ser := by subst Ho; rfl
  -- `if !r.Serializable { err = s.read.LinearizableReadNotify(ctx); trace.Step(..); if err != nil
  -- { return nil, err } }`, joined (`wp_join`): falling through, at a log `logR` the read opens at
  -- (the read index's if linearizable, the floor's `log₀` if serializable), or returning the read
  -- index's error; the rest of `Range` (`range_tailOn`) is verified once
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ ∃ logR : mvcc.Log, ⌜2 ≤ logR.length ∧ F <+: logR⌝ ∗
        srvApi.kvLogLb E.γs logR ∗
        (if o.base.serializable then iprop(True) else readLogOk γr c logR) ∗
        (if o.base.serializable then iprop(True) else ∃ g' : GName, readWitAt γr Q g' logR) ∗
        err_ptr ↦ GoInterface.nil ∗ trace_ptr ↦ trc ∗ srvReadReader s γr ∗
        traceutil.ownTrace trc false ∗
        (∃ nA : Nat, ⌜n ≤ nA⌝ ∗ auth.authPubLbM (.on γa) nA ∗
          (if o.base.serializable then iprop(True) else authFloorAt (.on γa) γr c nA)) ∗
        «$res0_ptr» ↦ Loc.null ∗ «$res1_ptr» ↦ GoInterface.nil) ∨
      (∃ rei : GoInterfaceOk, ⌜v = returnVal #() ∧ o.base.serializable = false⌝ ∗
        err_ptr ↦ GoInterface.ok rei ∗ trace_ptr ↦ trc ∗ srvReadReader s γr ∗
        traceutil.ownTrace trc false ∗ applyErrIs (GoInterface.ok rei) ∗
        readErrIs (GoInterface.ok rei) ∗
        «$res0_ptr» ↦ Loc.null ∗ «$res1_ptr» ↦ (GoInterface.ok rei : GoInterface))))
    at next with [err Hrr Hown0 trace «$res0» «$res1»]
  · cases ser
    · -- linearizable: the read index first
      (try wp_auto)
      iunfold srvReadReader at Hrr
      icases Hrr with ⟨%rd, #Hrd0, Hrr⟩
      icombine Hread Hrd0 gives %Hrdeq
      subst Hrdeq
      imod saved_pred_alloc Q DFrac.discard trivial with ⟨%g, #Hg⟩
      wp_apply HisRead' $$ %ctx2 %_ %c %g %Q [Hrr] as %rerr ⟨Hrr, #HrE, #HrdE, Hri⟩
      · iframe #; iframe Hrr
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
        · ipureintro; exact ⟨rfl, Hser⟩
        iframe err trace Hrr Hown0 HrE HrdE «$res0» «$res1»
      | nil =>
        ihave #Hri' := Hri $$ %rfl
        icases Hri' with ⟨-, #Hsv⟩
        imod readServed_logRM s E γr c g Q log₀ $$ Hainv Hsv Hg Hc0
          with ⟨%logR, #HcR, %HpR, #HrlR, #HwR, #HpF⟩
        -- (E3u) the check's floor: the auth state at the applied log through the read index
        ihave ⟨%nA, %HnA, #HnAlb, #Hfl⟩ := authFloor_of_pubFrom E γr γa c n hM $$ Hpub' HpF
        wp_auto
        ileft
        isplitr
        · ipureintro; rfl
        iexists logR
        isplitr
        · ipureintro; exact ⟨Nat.le_trans Hl0 HpR.length_le, HL0.2.trans HpR⟩
        iframe HcR err trace Hrr Hown0 «$res0» «$res1»
        isplitr
        · rw [Hser]; simp only [Bool.false_eq_true, ↓reduceIte]; iexact HrlR
        isplitr
        · rw [Hser]; simp only [Bool.false_eq_true, ↓reduceIte]; iexists g; iexact HwR
        iexists nA
        iframe HnAlb
        isplitr
        · ipureintro; exact HnA
        rw [Hser]; simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hfl
    · (try wp_auto)
      ileft
      isplitr
      · ipureintro; rfl
      iexists log₀
      isplitr
      · ipureintro; exact ⟨Hl0, HL0.2⟩
      iframe Hc0 err trace Hrr Hown0 «$res0» «$res1»
      isplitr
      · rw [Hser]; simp only [↓reduceIte]; itrivial
      isplitr
      · rw [Hser]; simp only [↓reduceIte]; itrivial
      iexists n
      iframe Hpub'
      isplitr
      · ipureintro; exact Nat.le_refl _
      rw [Hser]; simp only [↓reduceIte]; itrivial
  iintro (⟨%Hv, %logR, %HlF, #HcR, #HriO, #HwO, err, trace, Hrr, Hown0, ⟨%nA, %HnA, #HnAlb, #Hfl⟩,
    «$res0», «$res1»⟩ | ⟨%rei, %Hv, err, trace, Hrr, Hown0, #HrE, #HrdE, «$res0», «$res1»⟩)
  · subst Hv
    obtain ⟨HlR, HFR⟩ := HlF
    -- (E3s, E3u) the store's range check at the bound `nA ≥ n`
    ihave #Hau' := HLb' $$ %nA HnAlb
    iunfold apply.isAuthStoreRangeLbR at Hau'
    icases Hau' with ⟨%aui, %Haui, #HIRP⟩
    iunfold apply.permCheck3LbR at HIRP
    ihave #HpubA : □ auth.authPubLbM (GF := GF) E.authMode nA $$ []
    · rw [hM]; imodintro; iexact HnAlb
    wp_auto
    range_tailOn
  · -- the read index's error: return
    obtain ⟨Hv, Hlin⟩ := Hv
    subst Hv
    wp_auto
    ihave Hown : iprop(∃ te, traceutil.ownTrace trc te) $$ [Hown0]
    · iexists false; iexact Hown0
    wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
    · iframe #; iframe Hlr
    (try wp_auto)
    wp_apply (hWarn _ _ _ _ null _ iprop(True)) $$ []
    · isplitr; · iexact Hlgn
      isplitr; · iexact Hstr
      isplitr; · itrivial
      ileft; ipureintro; rfl
    (try wp_auto)
    range_defer_c
    iapply HΦ
    isplitl [Hsr Hlr Hrr Hard]
    · iunfold srvRdCall; iframe Hsr Hlr Hcal Hrr Hard
    iright
    ihave #HrO := rangeErrOut_read E γr c F o Q _ $$ HrdE
    ihave #HrW := rangeWhyOut_read s E.authMode n tok o _ $$ HrdE
    ihave #HrX := rangeIndexWhy_of_read s E.authMode n tok o (GoInterface.ok rei) Hlin $$ HrdE
    ihave #HrR := rangeRefuseWhy_read s E.authMode γr c n tok o _ (by intro h; cases h) $$ [$HpkA $HpkE] HrdE
    iframe HrE HrO HrW HrX HrR
    ipureintro; exact ⟨rfl, by intro h; cases h⟩

end proof

end EtcdGrove
end Perennial
