/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__unaryClientInterceptor.lean` (unit P3a). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__unaryClientInterceptor
public import Spec.go_etcd_io.etcd.client.v3.reuseOrNewWithCallOptions
public import Spec.go_etcd_io.etcd.client.v3.withVersion
public import Spec.go_etcd_io.etcd.client.v3.filterCallOptions
public import Spec.google_golang_org.grpc.Peer
public import Spec.go_etcd_io.etcd.client.v3.waitRetryBackoff
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger
public import Spec.google_golang_org.grpc.ClientConn__Target
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Uint
public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.google_golang_org.grpc.peer.Peer__String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_etcd_io.etcd.client.v3.isContextError
public import Spec.go_etcd_io.etcd.client.v3.Client__shouldRefreshToken
public import Spec.go_etcd_io.etcd.client.v3.Client__refreshToken
public import Spec.go_etcd_io.etcd.client.v3.isSafeRetry

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk statusErrOk_nil backoffOk errorStringSpec errCellOk)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `▷ P` under a name. Before each step, `wp_auto` and `wp_apply` check whether a hypothesis
has a `▷` they may strip (`strippableLater`, not below a wand) and, if one has, search every
hypothesis for one (`IntoLaterN`), the invoker's specification `Hinv` taking seconds; the request's
precondition, kept until its attempt (`Hpre`, `Hp`), has its `▷` here, out of that check. -/
private def laterHid (P : IProp GF) : IProp GF := iprop(▷ P)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem Client.unaryClientInterceptor.wp_proof
    (wp_reuse : reuseOrNewWithCallOptions.spec (GF := GF) (hG := hG))
    (wp_withVersion : withVersion.spec (GF := GF) (hG := hG))
    (wp_filter : filterCallOptions.spec (GF := GF) (hG := hG))
    (wp_Peer : grpc.Peer.spec (GF := GF) (hG := hG))
    (wp_wait : waitRetryBackoff.spec (GF := GF) (hG := hG))
    (wp_GetLogger : Client.GetLogger.spec (GF := GF) (hG := hG))
    (wp_Target : grpc.ClientConn.Target.spec (GF := GF) (hG := hG))
    (wp_zapString : zap.String.spec (GF := GF) (hG := hG))
    (wp_zapUint : zap.Uint.spec (GF := GF) (hG := hG))
    (wp_Debug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (wp_PeerString : peer.Peer.String.spec (GF := GF) (hG := hG))
    (wp_zapError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_isContextError : isContextError.spec (GF := GF) (hG := hG))
    (wp_shouldRefresh : Client.shouldRefreshToken.spec (GF := GF) (hG := hG))
    (wp_refresh : Client.refreshToken.spec (GF := GF) (hG := hG))
    (wp_isSafeRetry : isSafeRetry.spec (GF := GF) (hG := hG)) :
    Client.unaryClientInterceptor.spec (GF := GF) (hG := hG) := by
  intro c sl ros mxs
  wp_start as ⟨#Hc, #Hsl, #Hros⟩
  ihave Hci : (go_etcd_io.etcd.cache.v3.clientv3Init : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hci with ⟨-, ⟨%dp, %dov, #Hdp, #Hdov, #Hdbf, %Hdpol⟩, -⟩
  wp_auto
  ipersist c
  wp_apply_raw wp_reuse dp sl ros true mxs $$ []
  · iframe Hros Hsl Hpkg
    unfold retryOptsAt
    iexists dov
    iframe Hdov
    unfold optionsOk
    iapply backoffOkT_of $$ Hdbf
  inext
  iintro %io ⟨#Hio, %-, #Hiopol, #Hiomax⟩
  -- (#101 item 6) the interceptor's retry bound, with one entry per option
  ihave #Hmx : iprop(□ (⌜mxs.length = ros.length⌝ -∗ retryOptsMax io (mxAfter mxs dov.max'))) $$ []
  · iintro !> %hl
    iapply Hiomax $$ %hl
    unfold retryOptsMax; iexists dov; iframe Hdov; ipureintro; rfl
  -- (D29) the interceptor's options keep the default policy, `nonRepeatable`
  ihave #Hiop : retryOptsPol io (W8 1) $$ []
  · iapply Hiopol $$ %rfl
    unfold retryOptsPol
    iexists dov
    iframe Hdov
    ipureintro; exact Hdpol
  wp_pures
  wp_alloc intOpts_ptr as intOpts
  wp_pures
  wp_store
  ipersist intOpts
  wp_auto
  iapply HΦ
  -- The refresh path's `getToken` calls `Authenticate` on the client's original connection.
  iclear «$res0»
  -- (D29) the modes: any precondition persistent, or an ordinary one for a write on a
  -- refusal-free connection, or (#101 item 6) for any call with scalar options on an interceptor whose
  -- bound is at most one
  iapply etcdInterceptorOk_combine
  iintro !> %cconn %ceps %md #Hready #Hcg %Hmd1
  unfold etcdInterceptorOkM
  iintro !> %conn %addr %ics %dopts %inv %method %Req %Rep %hreq %hrep %Spec %m %Φ' %Ψe %ctx %cd %om %inp %out %opts
    %vs %Ψ !> ⟨Htok, #Hgc, #Hinv, #Hrpc, Hpre, #Hctx, #Hom, Hsend, Hblank, #Hopts, #Hok, #Hsz⟩ HΨ
  -- (D29) a write's ordinary precondition, never retried (`.write`), or a persistent one (`.any`)
  obtain ⟨once, hon⟩ : ∃ b : Bool, b = (md != AttemptMode.any) := ⟨_, rfl⟩
  ihave ⟨Hpre, %Hw, %Hso, #HwN⟩ : iprop((if once then laterHid (attemptPre conn om Spec m Φ' Ψe) else iprop(□ laterHid (attemptPre conn om Spec m Φ' Ψe))) ∗
      ⌜md = AttemptMode.write → kvMethod method ∧ scalarOpts vs⌝ ∗
      ⌜md = AttemptMode.once → scalarOpts vs⌝ ∗
      □ (⌜md = AttemptMode.write⌝ -∗ noRefusalFor method addr)) $$ [Hpre]
  · subst hon
    cases md
    · unfold modePre laterHid
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      iframe Hpre
      isplitl []
      · ipureintro; intro h; cases h
      isplitl []
      · ipureintro; intro h; cases h
      · imodintro; iintro %h; cases h
    · unfold modePre laterHid
      simp only [show (AttemptMode.write != AttemptMode.any) = true from rfl, ↓reduceIte]
      icases Hpre with ⟨Hpre, %Hw, #Hn⟩
      iframe Hpre
      isplitl []
      · ipureintro; intro _; exact Hw
      isplitl []
      · ipureintro; intro h; cases h
      · imodintro; iintro -; iexact Hn
    · unfold modePre laterHid
      simp only [show (AttemptMode.once != AttemptMode.any) = true from rfl, ↓reduceIte]
      icases Hpre with ⟨Hpre, %Hso⟩
      iframe Hpre
      isplitl []
      · ipureintro; intro h; cases h
      isplitl []
      · ipureintro; intro _; exact Hso
      · imodintro; iintro %h; cases h
  ihave Hout := Rep.blank_own out $$ Hblank
  (try wp_auto)
  wp_apply wp_withVersion ctx cd om $$ [$Hctx $Hom] as %c' ⟨%ci, %vsv, %Hc', -, #Hctx', %vver, #Hver⟩
  subst Hc'
  (try wp_auto)
  wp_apply wp_filter opts vs retryApplyOk (fun _ => inferInstance) $$ [$Hopts]
    as %g %r ⟨%gs, %ros', Hg, Hgc, %Hgs, Hr, #Hros', %Hnone⟩
  · iapply callOptsOk_A $$ Hok
  (try wp_auto)
  wp_apply wp_Peer p_ptr as %pv %Hpv
  wp_apply wp_slice_literal (V := GoInterface) [pv]
  isplitr
  · ipureintro; rfl
  iintro %lp ⟨Hl, -⟩
  wp_apply wp_slice_append $$ [$Hg $Hgc $Hl] as %g' ⟨Hg', -, -⟩
  (try wp_auto)
  ipersist Hg'
  ipersist Hr
  ihave #Hros'' := optApplyKeep_of_retryApplyOks ros' $$ Hros'
  ihave #Hros3 := optApplyKeeps_nil ros' false $$ Hros''
  wp_apply wp_reuse io r ros' false [] $$ [] as %co ⟨#Hco, %Hco0, -, -⟩
  · iframe Hros3 Hr Hio
  have Hopt : ∀ w ∈ gs ++ [pv], grpcOptOk [p_ptr] w := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Or.inl (Hgs w hw)
    · simp only [List.mem_singleton] at hw
      subst hw
      exact Or.inr ⟨p_ptr, by simp, Hpv⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave Hpb := grpcPeerBuf_zero p_ptr $$ [p]
  · iframe p Hfmt
  ihave #Hco' := Hco
  iunfold retryOptsAt at Hco'
  icases Hco' with ⟨%cov, #Hcov, #Hcovk⟩
  -- (D29) a write's call options are scalars: its options are the interceptor's, `nonRepeatable`
  ihave %Hcovpol : ⌜md = AttemptMode.write → cov.retryPolicy' = W8 1⌝ $$ []
  · cases md
    · ipureintro; intro h; cases h
    · have Hcoio : co = io := Hco0 (Hnone (Hw rfl).2)
      subst Hcoio
      iunfold retryOptsPol at Hiop
      icases Hiop with ⟨%ov2, #Hov2, %Hp2⟩
      icombine Hcov Hov2 gives %Heq
      subst Heq
      ipureintro; intro _; exact Hp2
    · ipureintro; intro h; cases h
  -- (#101 item 6) a one-attempt call's options are the interceptor's, of bound at most one
  ihave %Hcovmax : ⌜md = AttemptMode.once → uint.nat cov.max' ≤ 1⌝ $$ []
  · cases md
    · ipureintro; intro h; cases h
    · ipureintro; intro h; cases h
    · have Hcoio : co = io := Hco0 (Hnone (Hso rfl))
      subst Hcoio
      obtain ⟨hl, hle⟩ := Hmd1 rfl
      ihave Hm := Hmx $$ %hl
      iunfold retryOptsMax at Hm
      icases Hm with ⟨%ov2, #Hov2, %Hm2⟩
      icombine Hcov Hov2 gives %Heq
      subst Heq
      ipureintro; intro _; rw [Hm2]; exact hle _
  ihave #Hcop : retryOptsPol co cov.retryPolicy' $$ []
  · unfold retryOptsPol; iexists cov; iframe Hcov; ipureintro; first | rfl | trivial
  icases options_fields_ro co cov $$ Hcov with ⟨#Hrp, #Hmax, #Hbf, #Hra⟩
  iunfold grpcInvokerOk at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  (try wp_auto)
  wp_if_destruct
  · -- `callOpts.max == 0`: one attempt
    ihave Hsp : ▷ attemptPre conn om Spec m Φ' Ψe $$ [Hpre]
    · cases once
      · simp only [Bool.false_eq_true, ↓reduceIte, laterHid]; icases Hpre with #Hpre; iexact Hpre
      · simp only [↓reduceIte, laterHid]; iexact Hpre
    ihave Hsp : ▷ (∀ md, grpcAttemptMd conn (metadata.mdSet om go!"client-api-version" [vver]) md -∗ Spec md m Φ' Ψe)
      $$ [Hsp]
    · inext; iapply (attemptPre_attempt conn om vver) $$ Hsp
    wp_apply Hinv $$ %method %Req %Rep %hreq %hrep %Spec %m %Φ' %Ψe %ci
        %{ cd with Values := vsv } %(metadata.mdSet om go!"client-api-version" [vver]) %inp %out %g' %(gs ++ [pv]) %([p_ptr] : List Loc) %(levelTok 0) [Htok Hsend Hout Hpb Hsp]
      as %err ⟨Htok, Hsend, -, Hres⟩
    · isplitr
      · ipureintro; rfl
      iframe Hg' Hctx' Hrpc Hver
      iframe
      isplitl []
      · iexact Hsz
      ipureintro; exact Hopt
    iapply HΨ
    iframe
    icases Hres with (⟨%He, Hm⟩ | Hres)
    · ileft; iframe; ipureintro; exact He
    · ihave Hres := grpcAttemptErr_arm method addr Rep out Ψe err $$ Hres
      iunfold grpcAttemptErrArm at Hres
      icases Hres with ⟨%He, #Hse, #Hcl, -, -, -, %d, #Hd, -, Heo⟩
      iright; iframe Hcl Hse
      isplitl []
      · ipureintro; exact He
      · iapply ifcErrOutA_of_attempt $$ Hd Heo
  have Hmax0 := Hif
  ihave IHL : iprop(∃ (a : w64) (le : GoInterface),
      -- (D29) a write is never retried: its first attempt is its only one
      "%Hwa" ∷ ⌜md = AttemptMode.write → a = W64 0⌝ ∗
      "attempt" ∷ attempt_ptr ↦ a ∗ "lastErr" ∷ lastErr_ptr ↦ le ∗ "Hsend" ∷ Req.send inp m ∗
      "Htok" ∷ levelTok 0 ∗
      "Hout" ∷ Rep.own out ∗ "Hpb" ∷ grpcPeerBuf p_ptr ∗
      "#Hle" ∷ (⌜a = W64 0⌝ ∨ (⌜le ≠ GoInterface.nil ∧ clientErr le⌝ ∗ statusErrOk le ∗ errCellOk le)) ∗
      -- (k8s 7e-1) the last attempt's error outcome
      "Heo" ∷ (⌜a = W64 0⌝ ∨ ifcErrOutA method addr Ψe le) ∗
      -- (D21 M6) the request's precondition: the first attempt's if ordinary
      "Hp" ∷ (if once then iprop(⌜a = W64 0⌝ -∗ ▷ attemptPre conn om Spec m Φ' Ψe) else iprop(□ laterHid (attemptPre conn om Spec m Φ' Ψe))))
    $$ [attempt lastErr Hsend Hout Hpb Hpre Htok]
  · iexists W64 0, GoInterface.nil
    simp only [named]
    isplitr
    · ipureintro; intro _; first | rfl | trivial
    iframe
    isplitr
    · ileft; itrivial
    isplitr
    · ileft; itrivial
    cases once
    · simp only [Bool.false_eq_true, ↓reduceIte] at *; iexact Hpre
    · simp only [↓reduceIte] at *; iintro -; unfold laterHid; iexact Hpre
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Hc' := Hc
  iunfold retryClientOk at Hc'
  icases Hc' with ⟨%Hcn, #Hlg, -⟩
  wp_for IHL
  wp_if_destruct
  · wp_apply wp_wait ci { cd with Values := vsv } a co $$ [$Hctx' $Hco $Htok] as %werr ⟨Htok, #Hwerr⟩
    cases werr with
    | ok we =>
      (try wp_auto)
      wp_for_post
      iapply HΨ
      iframe
      iright
      icases Hwerr with ⟨#Hwerr, Hwd⟩
      iunfold clientErrOk at Hwerr
      icases Hwerr with ⟨%Hce, #Hse, #Hcl⟩
      iframe Hcl Hse
      isplitl []
      · ipureintro; exact ⟨by simp, Hce (by simp)⟩
      · icases Hwd with (%Hn | #Hwd)
        · exact absurd Hn (by simp)
        · iapply ifcErrOutA_notin $$ Hwd
    | nil =>
      (try wp_auto)
      -- the debug log
      wp_apply wp_Target conn addr ics dopts clientRes $$ [$Hgc] as %ts -
      wp_apply wp_zapString as %f1 -
      wp_apply wp_zapString as %f2 -
      wp_apply wp_zapUint as %f3 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
      wp_apply wp_Debug lg _ _ $$ []
      · iexact Hlgn
      -- the attempt: (D29) with an ordinary precondition (a write), the first and only one
      have Hlt1 : once = true → a = W64 0 := fun h => by
        subst hon
        cases md with
        | any => exact absurd h (by decide)
        | write => exact Hwa rfl
        | once =>
          have h1 := Hcovmax rfl
          have h2 := Hif
          word
      ihave ⟨Hsp, Hp⟩ : iprop(▷ attemptPre conn om Spec m Φ' Ψe ∗
          (if once then iprop(⌜a + W64 1 = W64 0⌝ -∗ ▷ attemptPre conn om Spec m Φ' Ψe) else iprop(□ laterHid (attemptPre conn om Spec m Φ' Ψe))))
          $$ [Hp]
      · cases once
        · simp only [Bool.false_eq_true, ↓reduceIte]
          icases Hp with #Hp
          unfold laterHid
          iframe Hp
        · simp only [↓reduceIte]
          have Ha0 := Hlt1 rfl
          isplitl [Hp]
          · iapply Hp; ipureintro; exact Ha0
          · iintro %h; exfalso; rw [Ha0] at h; revert h; decide
      ihave Hsp : ▷ (∀ md, grpcAttemptMd conn (metadata.mdSet om go!"client-api-version" [vver]) md -∗ Spec md m Φ' Ψe)
        $$ [Hsp]
      · inext; iapply (attemptPre_attempt conn om vver) $$ Hsp
      wp_apply Hinv $$ %method %Req %Rep %hreq %hrep %Spec %m %Φ' %Ψe %ci
          %{ cd with Values := vsv } %(metadata.mdSet om go!"client-api-version" [vver]) %inp %out %g' %(gs ++ [pv]) %([p_ptr] : List Loc) %(levelTok 0) [Htok Hsend Hout Hpb Hsp]
        as %err ⟨Htok, Hsend, Hpbs, Hres⟩
      · isplitr
        · ipureintro; rfl
        iframe Hg' Hctx' Hrpc Hver
        iframe
        isplitl []
        · iexact Hsz
        ipureintro; exact Hopt
      icases Hpbs with ⟨Hpb, -⟩
      icases Hres with (⟨%He, Hm⟩ | Hres)
      · subst He
        (try wp_auto)
        wp_for_post
        iapply HΨ
        iframe
        ileft; iframe; ipureintro; rfl
      ihave Hres := grpcAttemptErr_arm method addr Rep out Ψe err $$ Hres
      iunfold grpcAttemptErrArm at Hres
      icases Hres with ⟨%He, #Hse, #Hcl, Hout, #Hnl, -, %d, #Hd, HnrW, Heo'⟩
      obtain ⟨Hne, Hce⟩ := He
      -- (stage B′) a write's connection refuses it at no endpoint: flagged entries (`isGrpcRpcsNR`)
      -- (K8-51) and, for the interceptor's error outcome, no refusal of a KV method that no
      -- endpoint refuses (`noRefusalFor`)
      ihave ⟨%Hnd, HnrF⟩ : ⌜md = AttemptMode.write → d ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝ ∗
          (⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗
            ⌜d ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝) $$ [HnrW]
      · by_cases hmd : md = AttemptMode.write
        · ihave Hn := HwN $$ %hmd
          iunfold noRefusalFor at Hn
          ihave %hx : ⌜d ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝ $$ [HnrW]
          · iapply HnrW $$ Hn
          isplitl []
          · ipureintro; intro _; exact hx
          · iintro - -; ipureintro; exact hx
        · isplitl []
          · ipureintro; intro h; exact absurd h hmd
          · iintro %hk #Hn
            iunfold noRefusalFor at Hn
            iapply HnrW $$ Hn
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
      (try wp_auto)
      -- the warning
      wp_apply wp_Target conn addr ics dopts clientRes $$ [$Hgc] as %ts2 -
      wp_apply wp_zapString as %g1 -
      wp_apply wp_PeerString p_ptr $$ [$Hpb] as %pstr Hpb
      wp_apply wp_zapString as %g2 -
      wp_apply wp_zapString as %g3 -
      wp_apply wp_zapUint as %g4 -
      wp_apply wp_zapError as %g5 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g1, g2, g3, g4, g5]
      isplitr
      · ipureintro; rfl
      iintro %fsl2 ⟨-, -⟩
      (try wp_auto)
      wp_apply wp_GetLogger c $$ [$Hlg] as %lg2 #Hlgn2
      wp_apply wp_Warn lg2 _ _ $$ []
      · iexact Hlgn2
      wp_apply wp_isContextError (GoInterface.ok ei) $$ [$Hse] as %b1 -
      cases b1
      rotate_left
      · -- a context error: the caller's context's, or retried
        ihave #HC := Hctx'
        iunfold ctxOk at HC
        icases HC with ⟨(#HC | #HQ | #HE), -⟩
        rotate_left
        · -- a quiet context (`context.TODO()`, the vertical slice's unit V2): `Err()` is `nil`
          (try wp_auto)
          iunfold ctxQuiet at HQ
          icases HQ with ⟨-, #HQ, -⟩
          wp_bind (App (Val #(methods ci.ty go!"Err" ci.v)) (Val #()))
          iapply HQ
          inext
          (try wp_auto)
          wp_if_destruct
          · -- a non-repeatable call: its attempt's error (8a24be2a3)
            wp_for_post
            iapply HΨ
            iframe
            iright
            iframe Hcl Hse
            isplitl []
            · ipureintro; exact ⟨Hne, Hce⟩
            · iapply ifcErrOutA_of_attempt $$ Hd Heo'
          (try wp_auto)
          wp_for_post
          iframe
          iexists a + W64 1, GoInterface.ok ei
          simp only [named]
          isplitr
          · -- (D29) a write's policy is `nonRepeatable`, which returned above
            ipureintro; intro hw; exfalso
            have := Hcovpol hw
            simp_all
          iframe
          isplitl []
          · iright; iframe Hcl Hse; ipureintro; exact ⟨Hne, Hce⟩
          · iright; iapply ifcErrOutA_of_attempt $$ Hd Heo'
        · -- (2026-11-04) a context whose `Err()` follows Go's contract (`ctxErrs`: k8s's
          -- `wait.ContextForChannel`), as an `isContext`'s
          (try wp_auto)
          iunfold ctxErrs at HE
          icases HE with ⟨-, #HE, -, -⟩
          iunfold ctxErrsErr at HE
          wp_apply HE $$ %Broadcast.Pending as %ce Hce' - - -
          cases ce with
          | ok cei =>
            (try wp_auto)
            wp_for_post
            iapply HΨ
            iframe
            iright
            iframe Hcl Hse
            isplitl []
            · ipureintro; exact ⟨Hne, Hce⟩
            · iapply ifcErrOutA_of_attempt $$ Hd Heo'
          | nil =>
            (try wp_auto)
            wp_if_destruct
            · -- a non-repeatable call: its attempt's error (8a24be2a3)
              wp_for_post
              iapply HΨ
              iframe
              iright
              iframe Hcl Hse
              isplitl []
              · ipureintro; exact ⟨Hne, Hce⟩
              · iapply ifcErrOutA_of_attempt $$ Hd Heo'
            (try wp_auto)
            wp_for_post
            iframe
            iexists a + W64 1, GoInterface.ok ei
            simp only [named]
            isplitr
            · -- (D29) a write's policy is `nonRepeatable`, which returned above
              ipureintro; intro hw; exfalso
              have := Hcovpol hw
              simp_all
            iframe
            isplitl []
            · iright; iframe Hcl Hse; ipureintro; exact ⟨Hne, Hce⟩
            · iright; iapply ifcErrOutA_of_attempt $$ Hd Heo'
        iunfold _root_.Perennial.context.isContext at HC
        iunfold _root_.Perennial.context.isContextDef at HC
        iNamed HC
        (try wp_auto)
        wp_apply HErr $$ %Broadcast.Pending as %ce Hce' -
        cases ce with
        | ok cei =>
          (try wp_auto)
          wp_for_post
          iapply HΨ
          iframe
          iright
          iframe Hcl Hse
          isplitl []
          · ipureintro; exact ⟨Hne, Hce⟩
          · iapply ifcErrOutA_of_attempt $$ Hd Heo'
        | nil =>
          (try wp_auto)
          wp_if_destruct
          · -- a non-repeatable call: its attempt's error (8a24be2a3)
            wp_for_post
            iapply HΨ
            iframe
            iright
            iframe Hcl Hse
            isplitl []
            · ipureintro; exact ⟨Hne, Hce⟩
            · iapply ifcErrOutA_of_attempt $$ Hd Heo'
          (try wp_auto)
          wp_for_post
          iframe
          iexists a + W64 1, GoInterface.ok ei
          simp only [named]
          isplitr
          · -- (D29) a write's policy is `nonRepeatable`, which returned above
            ipureintro; intro hw; exfalso
            have := Hcovpol hw
            simp_all
          iframe
          isplitl []
          · iright; iframe Hcl Hse; ipureintro; exact ⟨Hne, Hce⟩
          · iright; iapply ifcErrOutA_of_attempt $$ Hd Heo'
      (try wp_auto)
      wp_apply wp_shouldRefresh c (GoInterface.ok ei) co d $$ [$Hc $Hco $Hse $Hd] as %b2 %Hb2
      · ipureintro; exact ⟨Hne, Hce⟩
      cases b2
      rotate_left
      · -- refresh the token
        (try wp_auto)
        ihave #Hcc : iprop(▷ isEtcdConn cconn ceps) $$ []
        · inext; iexact Hcg
        wp_apply wp_refresh c cconn ceps ci { cd with Values := vsv } $$ [$Hc $Hready $Hcc $Hctx' $Htok]
          as %gt ⟨Htok, #Hgt, #Hgna⟩
        cases gt with
        | ok gti =>
          (try wp_auto)
          wp_apply wp_Target conn addr ics dopts clientRes $$ [$Hgc] as %ts3 -
          wp_apply wp_zapString as %h1 -
          wp_apply wp_zapError as %h2 -
          wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [h1, h2]
          isplitr
          · ipureintro; rfl
          iintro %fsl3 ⟨-, -⟩
          (try wp_auto)
          wp_apply wp_GetLogger c $$ [$Hlg] as %lg3 #Hlgn3
          wp_apply wp_Warn lg3 _ _ $$ []
          · iexact Hlgn3
          wp_for_post
          iapply HΨ
          iframe
          iright
          iunfold clientErrOk at Hgt
          icases Hgt with ⟨%Hgce, #Hgse, #Hgcl⟩
          iframe Hgcl Hgse
          isplitl []
          · ipureintro; exact ⟨by simp, Hgce (by simp)⟩
          · -- (k8s 7e-1) a refresh follows an auth refusal, which no endpoint sends (`noRefusalFor`)
            iapply (ifcErrOutA_refresh _ _ _ _ (by simp)) $$ Hgse Hgna
            iintro %hk #Hn
            ihave %hx := HnrF $$ %hk Hn
            ipureintro; exact hx (Hb2 rfl)
        | nil =>
          (try wp_auto)
          wp_for_post
          iframe
          iexists a + W64 1, GoInterface.ok ei
          simp only [named]
          isplitr
          · -- (D29) a refresh follows an auth refusal, which a refusal-free connection never sends
            ipureintro; intro hw; exfalso
            exact Hnd hw (Hb2 rfl)
          iframe
          isplitl []
          · iright; iframe Hcl Hse; ipureintro; exact ⟨Hne, Hce⟩
          · iright; iapply ifcErrOutA_of_attempt $$ Hd Heo'
      (try wp_auto)
      wp_apply wp_isSafeRetry c (GoInterface.ok ei) co cov.retryPolicy' d $$ [$Hc $Hco $Hse $Hcop $Hd $Hnl $Htok] as %b3 ⟨Htok, %Hb3⟩
      · ipureintro; exact ⟨Hne, Hce⟩
      cases b3
      · (try wp_auto)
        wp_for_post
        iapply HΨ
        iframe
        iright
        iframe Hcl Hse
        isplitl []
        · ipureintro; exact ⟨Hne, Hce⟩
        · iapply ifcErrOutA_of_attempt $$ Hd Heo'
      · (try wp_auto)
        wp_for_post
        iframe
        iexists a + W64 1, GoInterface.ok ei
        simp only [named]
        isplitr
        · -- (D29) a write is retried only after a refusal
          ipureintro; intro hw; exfalso
          rcases Hb3 rfl with h | h
          · exact Hnd hw h
          · rw [Hcovpol hw] at h; simp at h
        iframe
        isplitl []
        · iright; iframe Hcl Hse; ipureintro; exact ⟨Hne, Hce⟩
        · iright; iapply ifcErrOutA_of_attempt $$ Hd Heo'
  · iapply HΨ
    iframe
    iright
    icases Hle with (%Ha | ⟨%Hl, #Hls, #Hlcl⟩)
    · exfalso
      subst Ha
      apply Hif
      have h1 : uint.Z cov.max' ≠ 0 := fun h => Hmax0 (by word)
      word
    · iframe Hlcl Hls
      isplitl []
      · ipureintro; exact Hl
      icases Heo with (%Ha | Heo)
      · exfalso
        subst Ha
        apply Hif
        have h1 : uint.Z cov.max' ≠ 0 := fun h => Hmax0 (by word)
        word
      · iexact Heo

end proof

end EtcdGrove
end Perennial
