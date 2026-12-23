/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__streamClientInterceptor.lean` (phase7-s3-interceptor,
S3.4, 2026-11-26), over `retry_interceptor.go`'s body: until then a trust-boundary axiom. Lean-first
(no Rocq counterpart).

The interceptor builds its options (`reuseOrNewWithCallOptions(defaultOptions, optFuncs)`) and returns
its closure, whose contract (`etcdStreamIcOk`) is proved once the client is ready (`etcdStreamIcOkG`):
`withVersion(ctx)`, `getToken` (a unary call on the client's connection, lent the caller's level-0
token), the call options split (`filterCallOptions`) and applied to a copy of its options; at `max = 0`
grpc's streamer on `withVersion`'s context, whose stream it returns as it is; otherwise, a
client-streaming descriptor receives `Unimplemented` (`status.Errorf`), and a server-streaming
descriptor gets a retry wrapper. The closure in that wrapper captures the filtered options,
descriptor, connection and method for a future attempt.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__streamClientInterceptor
public import Spec.go_etcd_io.etcd.client.v3.reuseOrNewWithCallOptions
public import Spec.go_etcd_io.etcd.client.v3.withVersion
public import Spec.go_etcd_io.etcd.client.v3.filterCallOptions
public import Spec.go_etcd_io.etcd.client.v3.Client__getToken
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.google_golang_org.grpc.status.Errorf
public import Proof.go_etcd_io.etcd.client.v3.CtxErrLeaf
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

open _root_.Perennial.go_etcd_io.etcd.client.v3 (serverStreamingRetryingStream)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem retryBuffer_nil (s : Loc) :
    s.[serverStreamingRetryingStream, go!"bufferedSends"] ↦ slice.nil ⊢ retryBuffer (GF := GF) s [] := by
  iintro Hb
  iunfold retryBuffer
  iexists slice.nil
  iframe Hb
  isplitr
  · iapply ownSlice_nil
  · iapply (ownSliceCap_nil (V := GoInterface))

theorem retryMu_init (s : Loc) :
    s.[serverStreamingRetryingStream, go!"mu"] ↦ (zero_val sync.RWMutex) ⊢
      |={⊤}=> retryMu (GF := GF) s := by
  iintro Hmu
  imod sync.init_RWMutex (fun _ => iprop(True)) (E := ⊤) _ $$ [] Hmu with Hslots
  · inext; itrivial
  have hk : Int.toNat sync.rwmutex.actualMaxReaders = (2 ^ 30 - 2) + 1 := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; rfl
  rw [hk, List.replicate_succ']
  icases BigSepL.bigSepL_snoc.1 $$ Hslots with ⟨-, Hslot⟩
  imodintro
  iexact Hslot

omit package_sem in
private theorem retryPhysical_call (conn : Loc) (addrs : List GoString) (method : GoString)
    (Req Rep : StreamMsgT GF)
    (hreq : streamReqModelOf GF Req.ty = some Req) (hrep : streamRepModelOf GF Rep.ty = some Rep)
    (Spec : GoString → GrpcMd → StreamSpec Rep.toStreamMsg)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (desc : Loc)
    (opts : GoSlice) (vs : List GoInterface) (str : GoFunc) (Raw : GoInterface → IProp GF) :
    grpcStreamerOk streamCallOptsOk conn addrs clientRes str ∗
      isGrpcStreamsMd addrs method (fun _ _ (_ : Req.M) => iprop(True)) Spec ∗
      ctxOk ctx cd ∗ metadata.outMD ctx om ∗
      (∃ sd : google_golang_org.grpc.StreamDesc, desc ↦□ sd ∗
        ⌜sd.ClientStreams' = true ∨ sd.ServerStreams' = true⌝) ∗
      opts ↦*□ vs ∗ streamCallOptsOk vs ∗
      (□ ∀ om' cs, retryPhysical conn addrs om' Req Rep Spec cs -∗ Raw cs) ⊢
    □ {{ levelTok 0 }} (streamerCall str #(GoInterface.ok ctx) #desc #conn #method #opts)
      {{ (cs err : GoInterface), RET (PairV #cs #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ Raw cs) ∨ (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)) }} := by
  iintro ⟨#Hstr, #Hreg, #Hctx, #Hom, #Hsd, #Hopts, #Hok, #Hraw⟩
  iintro !> %Φ !> Htok HΦ
  iunfold grpcStreamerOk at Hstr
  iapply Hstr $$ %method %Req %Rep %hreq %hrep %(fun _ (_ : Req.M) => (iprop(True) : IProp GF))
    %Spec %ctx %cd %om %desc %opts %vs %(levelTok 0) [Htok]
  · iframe Htok Hreg Hctx Hom Hsd Hopts Hok
    ipureintro; rfl
  iintro !> %cs %err ⟨Htok, Hres⟩
  iapply HΦ
  iframe Htok
  icases Hres with (⟨%he, Hphys⟩ | ⟨%he, #Herr⟩)
  · ileft
    iframe %he
    iapply Hraw $$ %om %cs
    iunfold retryPhysical
    iexact Hphys
  iright
  iframe %he
  iapply cliOpenErr_of_cliStreamErr $$ Herr

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Client.streamClientInterceptor.wp_proof
    (wp_reuse : reuseOrNewWithCallOptions.spec (GF := GF) (hG := hG))
    (wp_withVersion : withVersion.spec (GF := GF) (hG := hG))
    (wp_getToken : Client.getToken.spec (GF := GF) (hG := hG))
    (wp_filter : filterCallOptions.spec (GF := GF) (hG := hG))
    (wp_GetLogger : Client.GetLogger.spec (GF := GF) (hG := hG))
    (wp_zapError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (wp_Errorf : status.Errorf.spec (GF := GF) (hG := hG)) :
    Client.streamClientInterceptor.spec (GF := GF) (hG := hG) := by
  intro c sl ros mxs
  wp_start as ⟨#Hc, #Hsl, #Hros', %Hms⟩
  ihave Hci : (go_etcd_io.etcd.cache.v3.clientv3Init : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hci with ⟨-, ⟨%dp, %dov, #Hdp, #Hdov, #Hdbf, %Hdpol⟩, -⟩
  wp_auto
  ipersist c
  wp_apply_raw wp_reuse dp sl ros false mxs $$ []
  · iframe Hros' Hsl Hpkg
    unfold retryOptsAt
    iexists dov
    iframe Hdov
    unfold optionsOk
    iapply backoffOkT_of $$ Hdbf
  inext
  iintro %io ⟨#Hio, -, -, #Hiomx⟩
  -- (#101 item 7) the interceptor's own maximum is `0`
  ihave #Hio0 : retryOptsMax io (mxAfter mxs dov.max') $$ []
  · iapply Hiomx $$ %Hms.1 %dov.max'
    unfold retryOptsMax
    iexists dov
    iframe Hdov
    ipureintro; rfl
  iclear Hiomx
  wp_pures
  wp_alloc intOpts_ptr as intOpts
  wp_pures
  wp_store
  ipersist intOpts
  wp_auto
  iapply HΦ
  iclear «$res0»
  unfold etcdStreamIcOkG
  isplitr
  · iintro !> %cconn %ceps %cic #Hready #Hcg #Hicg
    unfold etcdStreamIcOk streamIcOk
    iintro !> %conn %addrs %method %Req %Rep %hreq %hrep %Up %Spec %ctx %cd %om %desc %opts %vs %R
      %str %Ψ !> ⟨#Hstr, %HR, HRr, #Hreg, #Hctx, #Hom, ⟨%sd, #Hsd, %Hsdc⟩, #Hopts, #Hok⟩ HΨ
    have HRe : R = levelTok 0 := HR
    subst HRe
    ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    ihave #Hst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
    · iPkgInit
    ihave #Hc' := Hc
    iunfold retryClientOk at Hc'
    icases Hc' with ⟨%Hcn, #Hlg, -⟩
    (try wp_auto)
    wp_apply wp_withVersion ctx cd om $$ [$Hctx $Hom] as %c' ⟨%ci, %vsv, %Hc'', -, #Hctx', %vver, #Hver⟩
    subst Hc''
    (try wp_auto)
    ihave #Hec : iprop(▷ isEtcdConn cconn ceps) $$ []
    · inext
      iapply isEtcdConn_of_ready
      iframe Hready Hcg Hicg
    wp_apply wp_getToken c cconn ceps ci { cd with Values := vsv } $$ [$Hc $Hready $Hec $Hctx' $HRr]
      as %err ⟨HRr, #Herr, -⟩
    (try wp_auto)
    cases err with
    | ok e =>
      (try wp_auto)
      wp_apply wp_zapError as %f1 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
      wp_apply wp_Error lg _ _ $$ []
      · iexact Hlgn
      (try wp_auto)
      iapply HΨ
      iframe HRr
      iright
      isplitr
      · ipureintro; rfl
      iunfold clientErrOk at Herr
      unfold cliOpenErr
      icases Herr with ⟨%Hce, #Hse, #Hcl⟩
      iframe Hse Hcl
      ipureintro
      exact ⟨(by intro h; cases h), Hce (by intro h; cases h)⟩
    | nil =>
      (try wp_auto)
      wp_apply wp_filter opts vs (fun f => optApplyKeep f false) (fun _ => inferInstance) $$ [$Hopts]
        as %g %r ⟨%gs, %ros', Hg, Hgc, %Hgs, Hr, #Hros2, %Hnone⟩
      · iapply streamCallOptsOk_A $$ Hok
      (try wp_auto)
      ipersist Hr
      ihave #Hros3 := optApplyKeeps_nil ros' false $$ Hros2
      wp_apply wp_reuse io r ros' false [] $$ [] as %co ⟨#Hco, %Hco0, -, -⟩
      · iframe Hros3 Hr Hio
      (try wp_auto)
      ihave #Hco' := Hco
      iunfold retryOptsAt at Hco'
      icases Hco' with ⟨%cov, #Hcov, -⟩
      ihave ⟨#Hpol, #Hmax, #Hbf, #Hra⟩ := options_fields_ro co cov $$ Hcov
      (try wp_auto)
      wp_if_destruct
      · -- `max = 0`: grpc's streamer, its stream returned as it is
        ipersist Hg
        ihave #Hgok : streamCallOptsOk (GF := GF) gs $$ []
        · iapply streamCallOptsOk_scalar gs Hgs
        iunfold grpcStreamerOk at Hstr
        wp_apply Hstr $$ %method %Req %Rep %hreq %hrep %Up %Spec %ci %{ cd with Values := vsv }
            %(metadata.mdSet om go!"client-api-version" [vver]) %desc %g %gs %(levelTok 0) [HRr]
          as %cs %err' ⟨HRr, Hres⟩
        · iframe HRr Hreg Hctx' Hver Hg Hgok
          isplitr
          · ipureintro; rfl
          iexists sd
          iframe Hsd
          ipureintro; exact Hsdc.imp id (fun h => h.1)
        (try wp_auto)
        iapply HΨ
        iframe HRr
        icases Hres with (⟨%Herr', %l, %γ, %Dn, %cd', %Hcsl, #Hcs, Hst', Hrt, #Hsp⟩ | ⟨%Hcs, #Herr'⟩)
        · subst Hcsl
          ihave #HcsF := cliStreamIs_forgetCx _ _ _ _ _ _ _ _ _ _ _ $$ Hcs
          ileft
          isplitr
          · ipureintro; exact Herr'
          iexists γ, Dn, cd'
          iframe Hst' Hrt Hsp
          iapply (cliStreamIs_mono _ γ Req.toStreamMsg Rep.toStreamMsg Up _ _ Dn cd' clientRes
            grpcErrShape (fun _ => iprop(True))) $$ [] [] HcsF
          · iintro !> %a %md ⟨%Ha, #Hmd⟩
            isplitr
            · ipureintro; exact Ha
            unfold streamAttemptMd
            iexists _
            iframe Hmd
            ipureintro; exact ⟨vver, rfl⟩
          · iintro !> %e -; itrivial
        · iright
          isplitr
          · ipureintro; exact Hcs
          iapply cliOpenErr_of_cliStreamErr $$ Herr'
      · -- `max > 0`: not on a server stream (its options are all scalar: the interceptor's own, `max = 0`)
        rcases Hsdc with Hsdc | ⟨-, Hsc⟩
        rotate_left
        · have Hr0 : ros' = [] := Hnone Hsc
          have Hco_io : co = io := Hco0 Hr0
          subst Hco_io
          unfold retryOptsMax
          icases Hio0 with ⟨%ov0, #Hov0, %Hov0m⟩
          rw [Hms.2] at Hov0m
          icombine Hcov Hov0 gives %Heq
          subst Heq
          exfalso
          exact Hif Hov0m
        -- `max > 0` on a client stream: `Unimplemented`
        ihave #Hsd' := Hsd
        iStructNamed Hsd'
        (try wp_auto)
        simp only [Hsdc]
        (try wp_auto)
        wp_apply wp_Errorf as %ue ⟨%Hue, #Hues, -, %Huty, -, -, -⟩
        · ipureintro
          simp only [google_golang_org.grpc.codes.OK]
          exact ⟨fun h => absurd (go.intoVal_inj h) (by decide), by decide⟩
        (try wp_auto)
        iapply HΨ
        iframe HRr
        iright
        isplitr
        · ipureintro; rfl
        unfold cliOpenErr
        iframe Hues
        cases ue with
        | nil => exact absurd rfl Hue
        | ok ui =>
          have hty := Huty ui rfl
          ihave #Hus := Hues
          unfold go_etcd_io.etcd.cache.v3.statusErrOk
          ihave ⟨-, %Hleaf, -⟩ := Hus $$ %ui %rfl
          isplitr
          · ipureintro
            exact ⟨Hue, clientErr_statusError ui Hleaf hty EtcdGrove.rpctypesEtcdError_asTarget⟩
          iapply go_etcd_io.etcd.cache.v3.errCellOk_of_ty
          rw [hty]
          simp [google_golang_org.grpc.internal.status.Error.ty, _root_.Perennial.errors.errorString.ty]
  unfold retryInterceptorG
  iintro !> %cconn %ceps %cic #Hready #Hcg #Hicg
  unfold retryInterceptor
  iintro !> %conn %addrs %method %Req %Rep %hreq %hrep %Spec %ctx %cd %om %desc %opts %vs
    %str %Raw %Start %Ψ !> ⟨#Hstr, HRr, #Hreg, #Hctx, #Hom, ⟨%sd, #Hsd, %Hsdc⟩, #Hopts, #Hok,
      #Hraw, #Hdirect, #Hwrap⟩ HΨ
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
  · iPkgInit
  ihave #Hc' := Hc
  iunfold retryClientOk at Hc'
  icases Hc' with ⟨%Hcn, #Hlg, -⟩
  (try wp_auto)
  wp_apply wp_withVersion ctx cd om $$ [$Hctx $Hom] as %c' ⟨%ci, %vsv, %Hc'', -, #Hctx', %vver, #Hver⟩
  subst Hc''
  (try wp_auto)
  ihave #Hec : iprop(▷ isEtcdConn cconn ceps) $$ []
  · inext
    iapply isEtcdConn_of_ready
    iframe Hready Hcg Hicg
  wp_apply wp_getToken c cconn ceps ci { cd with Values := vsv } $$ [$Hc $Hready $Hec $Hctx' $HRr]
    as %err ⟨HRr, #Herr, -⟩
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    wp_apply wp_zapError as %f1 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
    wp_apply wp_Error lg _ _ $$ []
    · iexact Hlgn
    (try wp_auto)
    iapply HΨ
    iframe HRr
    iright
    isplitr
    · ipureintro; rfl
    iunfold clientErrOk at Herr
    unfold cliOpenErr
    icases Herr with ⟨%Hce, #Hse, #Hcl⟩
    iframe Hse Hcl
    ipureintro
    exact ⟨(by intro h; cases h), Hce (by intro h; cases h)⟩
  | nil =>
    (try wp_auto)
    wp_apply wp_filter opts vs (fun f => optApplyKeep f false) (fun _ => inferInstance) $$ [$Hopts]
      as %g %r ⟨%gs, %ros', Hg, Hgc, %Hgs, Hr, #Hros2, %Hnone⟩
    · iapply streamCallOptsOk_A $$ Hok
    (try wp_auto)
    ipersist Hr
    ihave #Hros3 := optApplyKeeps_nil ros' false $$ Hros2
    wp_apply wp_reuse io r ros' false [] $$ [] as %co ⟨#Hco, %Hco0, -, -⟩
    · iframe Hros3 Hr Hio
    (try wp_auto)
    ihave #Hco' := Hco
    iunfold retryOptsAt at Hco'
    icases Hco' with ⟨%cov, #Hcov, -⟩
    ihave ⟨#Hpol, #Hmax, #Hbf, #Hra⟩ := options_fields_ro co cov $$ Hcov
    (try wp_auto)
    ipersist Hg
    ihave #Hgok : streamCallOptsOk (GF := GF) gs $$ []
    · iapply streamCallOptsOk_scalar gs Hgs
    ihave #Hcall := retryPhysical_call conn addrs method Req Rep hreq hrep Spec ci
      { cd with Values := vsv } (metadata.mdSet om go!"client-api-version" [vver]) desc g gs str Raw
      $$ [Hstr Hreg Hctx' Hver Hg Hgok Hraw]
    · iframe Hstr Hreg Hctx' Hver Hg Hgok Hraw
      iexists sd
      iframe Hsd %Hsdc
    wp_if_destruct
    · wp_apply Hcall $$ HRr as %cs %err' ⟨HRr, Hres⟩
      try wp_auto
      iapply HΨ
      iframe HRr
      icases Hres with (⟨%he, Hcs⟩ | Herr)
      · ileft; iframe %he; iapply Hdirect $$ %cs Hcs
      · iright; iexact Herr
    ihave #Hsd' := Hsd
    iStructNamed Hsd'
    try wp_auto
    cases hsc : sd.ClientStreams'
    rotate_left
    · try wp_auto
      wp_apply wp_Errorf as %ue ⟨%Hue, #Hues, -, %Huty, -, -, -⟩
      · ipureintro
        simp only [google_golang_org.grpc.codes.OK]
        exact ⟨fun h => absurd (go.intoVal_inj h) (by decide), by decide⟩
      (try wp_auto)
      iapply HΨ
      iframe HRr
      iright
      isplitr
      · ipureintro; rfl
      unfold cliOpenErr
      iframe Hues
      cases ue with
      | nil => exact absurd rfl Hue
      | ok ui =>
        have hty := Huty ui rfl
        ihave #Hus := Hues
        unfold go_etcd_io.etcd.cache.v3.statusErrOk
        ihave ⟨-, %Hleaf, -⟩ := Hus $$ %ui %rfl
        isplitr
        · ipureintro
          exact ⟨Hue, clientErr_statusError ui Hleaf hty EtcdGrove.rpctypesEtcdError_asTarget⟩
        iapply go_etcd_io.etcd.cache.v3.errCellOk_of_ty
        rw [hty]
        simp [google_golang_org.grpc.internal.status.Error.ty, _root_.Perennial.errors.errorString.ty]

    try wp_auto
    wp_apply Hcall $$ HRr as %cs %err' ⟨HRr, Hres⟩
    icases Hres with (⟨%he, Hcs⟩ | ⟨%hcs, #Herr'⟩)
    rotate_left
    · ihave #He' := Herr'
      iunfold cliOpenErr at He'
      icases He' with ⟨%hne, -⟩
      cases err'
      case nil => exact False.elim (hne.1 rfl)
      try wp_auto
      wp_apply wp_zapError as %f1 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
      wp_apply wp_Error lg _ _ $$ []
      · iexact Hlgn
      try wp_auto
      iapply HΨ
      iframe HRr
      iright; iframe Herr'
      ipureintro; rfl
    subst err'
    try wp_auto
    rw [recv_eq_func_mk BAnon (BNamed "ctx")]
    generalize hf : (func.mk BAnon (BNamed "ctx") _ : GoFunc) = f
    iapply wp_fupd
    try wp_auto
    iStructNamed «$r0»
    ipersist client
    ipersist ctx
    ipersist callOpts
    ipersist streamerCall
    ipersist streamer
    ipersist method
    ipersist cc
    ipersist desc
    ipersist grpcOpts
    imod retryMu_init «$r0_ptr» $$ mu with Hmu
    ihave Hbuf := retryBuffer_nil «$r0_ptr» $$ bufferedSends
    imodintro
    iapply HΨ
    iframe HRr
    ileft
    isplitr
    · ipureintro; rfl
    iapply Hwrap $$ %«$r0_ptr»
    iunfold retryAllocated
    iexists cs, f, ci, {cd with Values := vsv}, c, co
    iframe Hmu Hbuf ClientStream wasClosedSend receivedGood ctx Hctx' client Hlg callOpts Hco streamerCall Hcs
    isplitr
    · iunfold retryOnceAt
      iexists c, co, cconn, ceps, ci, {cd with Values := vsv}
      iframe client ctx callOpts Hc Hready Hctx' Hco
      inext; iexact Hec
    iintro !> %Ξ !> Htok HΞ
    rw [← hf, ← recv_eq_func_mk]
    try wp_auto
    wp_apply Hcall $$ Htok as %st %e ⟨Htok, Hret⟩
    try wp_auto
    iapply HΞ
    iframe Htok
    icases Hret with (Hok' | ⟨-, #Herr'⟩)
    · ileft; iexact Hok'
    · iright; iexact Herr'

end proof

end EtcdGrove
end Perennial
