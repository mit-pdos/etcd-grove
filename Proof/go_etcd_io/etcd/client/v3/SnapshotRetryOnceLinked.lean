module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRetryAccessLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotCloseLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 io.PipeExact
open go_etcd_io.etcd.cache.v3 (statusErrOk statusErrOk_descIs)
open _root_.Perennial.go_etcd_io.etcd.client.v3 (serverStreamingRetryingStream)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt]

/-- A read needs the boolean only. In particular there is no need to exclude
the learner sentinel, which unary calls do to refine a refusal's description. -/
theorem isSafeRetry.wp_proofStream (c : Loc) (err : GoInterface) (o : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
     retryClientOk c ∗ retryOptsAt o ∗ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.isSafeRetry)) (Val #c)) (Val #err)) (Val #o))
  {{ (_b : Bool), RET #_b; levelTok 0 }} := by
  wp_start as ⟨Htok, #Hc, #Ho, %Herr, #Hse⟩
  icases statusErrOk_descIs err $$ Hse with ⟨%m, #Hm⟩
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  icases Hri with ⟨-, -, -, -, -, -, -, -, ⟨%eL, #HeL, %HeLp, #HdL, -⟩, -⟩
  iunfold retryOptsAt at Ho
  icases Ho with ⟨%ov, #Hov, #Hovk⟩
  icases options_fields_ro o ov $$ Hov with ⟨#Hrp, #Hmax, #Hbf, #Hra⟩
  ihave #Hc' := Hc
  iunfold retryClientOk at Hc'
  icases Hc' with ⟨%Hcn, #Hlg, -⟩
  haveI : go.NotInterface go.uint8 := ⟨by unfold go.uint8; trivial⟩
  wp_auto
  wp_apply client.v3.wp_isContextError err $$ [$Hse] as %b1 -
  cases b1
  rotate_left
  · wp_auto
    iapply HΦ; iexact Htok
  wp_auto
  wp_apply (client.errors.wp_IsStatusErr err (GoInterface.ok eL) (some (m, _)) (Or.inr (Or.inl ⟨eL, rfl, HeLp⟩))) $$ [$Herrs $Hse] as %b2 ⟨%Hb2, -⟩
  · -- (#45) and the target's description
    isplitr
    · iapply go_etcd_io.etcd.cache.v3.isDescs_some $$ Hm HdL
    · iexists _; iexact HdL
  cases b2
  rotate_left
  · wp_auto
    wp_apply client.v3.Client.wp_Endpoints c $$ [$Hc $Htok] as %sl ⟨Htok, -⟩
    wp_if_destruct
    · iapply HΦ; iexact Htok
    (try wp_auto)
    wp_if_destruct
    · wp_apply client.v3.wp_isSafeRetryImmutableRPC err $$ [] as %b -
      · iframe #; ipureintro; exact Herr
      iapply HΦ; iexact Htok
    wp_if_destruct
    · wp_apply client.v3.wp_isSafeRetryMutableRPC err m $$ [$Hse $Hm] as %b %Hb
      iapply HΦ; iexact Htok
    try wp_auto
    wp_apply client.v3.retryPolicy.wp_String ov.retryPolicy' as %str -
    wp_apply client.zap.wp_String as %f -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨Hfsl, -⟩
    wp_auto
    wp_apply client.v3.Client.wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
    wp_apply client.zap.Logger.wp_Warn lg _ _ $$ []
    · iframe #
    iapply HΦ; iexact Htok
  · wp_auto
    wp_if_destruct
    · wp_apply client.v3.wp_isSafeRetryImmutableRPC err $$ [] as %b -
      · iframe #; ipureintro; exact Herr
      iapply HΦ; iexact Htok
    wp_if_destruct
    · wp_apply client.v3.wp_isSafeRetryMutableRPC err m $$ [$Hse $Hm] as %b %Hb
      iapply HΦ; iexact Htok
    try wp_auto
    wp_apply client.v3.retryPolicy.wp_String ov.retryPolicy' as %str -
    wp_apply client.zap.wp_String as %f -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨Hfsl, -⟩
    wp_auto
    wp_apply client.v3.Client.wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
    wp_apply client.zap.Logger.wp_Warn lg _ _ $$ []
    · iframe #
    iapply HΦ; iexact Htok


omit [HasExt reflectExt] client_sem in
private theorem retryCtxErr (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    {{ ctxOk (GF := GF) ci cd }}
      (App (Val #(methods ci.ty go!"Err" ci.v)) (Val #()))
    {{ (e : GoInterface), RET #e; True }} := by
  iintro %Φ #Hctx HΦ
  iunfold ctxOk at Hctx
  icases Hctx with ⟨(#HC | #HQ | #HE), -⟩
  · iunfold _root_.Perennial.context.isContext at HC
    iunfold _root_.Perennial.context.isContextDef at HC
    iNamed HC
    iapply HErr $$ %Broadcast.Pending []
    · itrivial
    iintro !> %ce - -
    iapply HΦ; itrivial
  · iunfold ctxQuiet at HQ
    icases HQ with ⟨-, #HQ, -⟩
    iapply HQ
    inext
    iapply HΦ; itrivial
  iunfold ctxErrs at HE
  icases HE with ⟨-, #HE, -, -⟩
  iunfold ctxErrsErr at HE
  iapply HE $$ %Broadcast.Pending []
  · itrivial
  iintro !> %ce - - - -
  iapply HΦ; itrivial


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem serverStreamingRetryingStream.receiveMsgAndIndicateRetry.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (s : Loc) (si : GoInterfaceOk) (good : Bool) (m : GoInterface)
    (P : IProp GF) (Q : GoInterface → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
       retryOnceAt s ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ GoInterface.ok si ∗
       s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ good ∗ levelTok 0 ∗ P ∗
       retryCall si go!"RecvMsg" #m iprop(levelTok 0 ∗ P)
         (fun e => iprop(levelTok 0 ∗ Q e ∗ (⌜e = GoInterface.nil⌝ ∨ eofIs e ∨ cliOpenErr e))) }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"receiveMsgAndIndicateRetry")) (Val #m))
    {{ (attempt : Bool) (e : GoInterface), RET (PairV #attempt #e);
       retryMu s ∗ s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ GoInterface.ok si ∗
       levelTok 0 ∗ Q e ∗
       ((⌜attempt = false⌝ ∗ s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ true ∗
         (⌜e = GoInterface.nil⌝ ∨ eofIs e)) ∨
        (s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ good ∗
          ⌜attempt = true → good = false⌝ ∗ cliOpenErr e ∗ □ (eofIs e -∗ False))) }} := by
  wp_start as ⟨#Hfields, Hmu, Hst, Hgood, Htok, HP, Hrecv⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #HErr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  try wp_auto
  wp_apply (sync.RWMutex.wp_RLock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
  try wp_auto
  wp_apply (sync.RWMutex.wp_RUnlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
  try wp_auto
  wp_apply serverStreamingRetryingStream.getStream.wp_proof s (GoInterface.ok si)
    $$ [$Hpkg $Hmu $Hst] as ⟨Hmu, Hst⟩
  try wp_auto
  iunfold retryCall at Hrecv
  wp_apply Hrecv $$ [$Htok $HP] as %e ⟨Htok, HQ, #Hshape⟩
  cases e with
  | nil =>
    try wp_auto
    wp_apply (sync.RWMutex.wp_Lock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
    try wp_auto
    wp_apply (sync.RWMutex.wp_Unlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
    try wp_auto
    iapply HΦ
    iframe Hmu Hst Htok HQ
    ileft; iframe Hgood
    isplitr
    · ipureintro; rfl
    ileft; ipureintro; rfl
  | ok ei =>
    ihave #Hse : statusErrOk (GF := GF) (GoInterface.ok ei) $$ []
    · icases Hshape with (%he | #Heof | #Herr)
      · cases he
      · iapply eof_statusErrOk _ $$ [$Hio $Heof]
      iunfold cliOpenErr at Herr
      icases Herr with ⟨-, #Hse, -⟩
      iexact Hse
    ihave #Hv := _root_.Perennial.io.eof_of_init $$ Hio
    iunfold _root_.Perennial.errors.newVar at Hv
    icases Hv with ⟨%x, #Hg, -, -⟩
    try wp_auto
    wp_apply maintenance.wp_Is_sentinel ei _ (errorString_leaf x).1 (errorString_leaf x).2.2
      $$ [$HErr $Hse] as %b %Hb
    cases b
    rotate_left
    · have he := Hb.mp rfl
      subst ei
      try wp_auto
      wp_apply (sync.RWMutex.wp_Lock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
      try wp_auto
      wp_apply (sync.RWMutex.wp_Unlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
      try wp_auto
      iapply HΦ
      iframe Hmu Hst Htok HQ
      ileft; iframe Hgood
      isplitr
      · ipureintro; rfl
      iright; iunfold eofIs; iexact Hg
    ihave #Hneof : iprop(□ (eofIs (GF := GF) (GoInterface.ok ei) -∗ False)) $$ []
    · iintro !> #Heof
      iunfold eofIs at Heof
      icombine Heof Hg gives %he
      exact False.elim (Bool.false_ne_true (Hb.mpr (GoInterface.ok.inj he)))
    ihave #Herr : cliOpenErr (GF := GF) (GoInterface.ok ei) $$ []
    · icases Hshape with (%he | #Heof | #Herr)
      · cases he
      · iexfalso; iapply Hneof $$ Heof
      iexact Herr
    cases good
    rotate_left
    · try wp_auto
      iapply HΦ
      iframe Hmu Hst Htok HQ
      iright; iframe Hgood Herr Hneof
      ipureintro; simp
    ihave #Haux := Herr
    iunfold cliOpenErr at Haux
    icases Haux with ⟨%Hec, -⟩
    iunfold retryOnceAt at Hfields
    icases Hfields with ⟨%c, %o, %conn, %eps, %ci, %cd, #Hcl, #Hctxf, #Hopt, #Hc, #Hready,
      #Hconn, #Hctx, #Hco⟩
    try wp_auto
    wp_apply client.v3.wp_isContextError (GoInterface.ok ei) $$ [$Hse] as %b1 -
    cases b1
    rotate_left
    · try wp_auto
      wp_apply retryCtxErr ci cd $$ [$Hctx] as %ce -
      cases ce <;> (try wp_auto) <;> iapply HΦ <;> iframe Hmu Hst Htok HQ <;> iright <;>
        iframe Hgood Herr Hneof <;> ipureintro <;> simp
    try wp_auto
    icases statusErrOk_descIs _ $$ Hse with ⟨%d, #Hd⟩
    wp_apply client.v3.Client.wp_shouldRefreshToken c (GoInterface.ok ei) o d
      $$ [$Hc $Hco $Hse $Hd] as %b2 -
    · ipureintro; exact Hec
    cases b2
    · try wp_auto
      wp_apply isSafeRetry.wp_proofStream c (GoInterface.ok ei) o
        $$ [$Hc $Hco $Hse $Htok] as %b3 Htok
      · ipureintro; exact Hec
      try wp_auto
      iapply HΦ
      iframe Hmu Hst Htok HQ
      iright; iframe Hgood Herr Hneof
      ipureintro; simp
    try wp_auto
    wp_apply client.v3.Client.wp_refreshToken c conn eps ci cd $$ [$Hc $Hready $Hconn $Hctx $Htok]
      as %gt ⟨Htok, -, -⟩
    cases gt with
    | ok gti =>
      ihave #Hc' := Hc
      iunfold retryClientOk at Hc'
      icases Hc' with ⟨-, #Hlg, -⟩
      try wp_auto
      wp_apply client.zap.wp_Error as %f -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply client.v3.Client.wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
      wp_apply client.zap.Logger.wp_Warn lg _ _ $$ []
      · iexact Hlgn
      try wp_auto
      iapply HΦ
      iframe Hmu Hst Htok HQ
      iright; iframe Hgood Herr Hneof
      ipureintro; simp
    | nil =>
      try wp_auto
      iapply HΦ
      iframe Hmu Hst Htok HQ
      iright; iframe Hgood Herr Hneof
      ipureintro; simp

end Perennial.EtcdGrove
