/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart); auth-mediation M2 (2026-11-20).
The forwarding follows `LeaseRenew`'s (`EtcdServer__LeaseRenew.lean`), over a `context.WithTimeout`
child of an `isContext`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__PromoteMember
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__promoteMember
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeader
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues
public import Spec.errors.Is
public import Spec.errors.IsCtxErr
public import Spec.errors.IsStatusErr
public import Proof.errors.CtxErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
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

/-- An `errors.New` variable holds a pointer error (a target `errors.Is` takes). -/
private theorem errorsNewVar_ptr (X msg : GoString) :
    EtcdGrove.errorsNewVar (GF := GF) X msg ⊢
      ∃ e : GoInterfaceOk, globalAddr X ↦□ GoInterface.ok e ∗ ⌜ptrTarget (GoInterface.ok e)⌝ := by
  iintro #Hv
  iunfold EtcdGrove.errorsNewVar at Hv
  icases Hv with ⟨%x, #Hx, -⟩
  iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  iframe Hx
  ipureintro
  intro tii h
  cases h
  exact _root_.Perennial.errors.newVar_isPointerError x

/-- `errors.Is(err, target)` of an error `errors.Is` can take and a pointer target: some boolean. -/
private theorem wp_Is_any (hIs : errors.Is.spec (GF := GF) (hG := hG)) (err target : GoInterface)
    (hpt : ptrTarget target) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ applyErrIs err }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #err)) (Val #target))
    {{ (b : Bool), RET #b; True }} := by
  iintro %Φ ⟨#Hpk, #Hae⟩ HΦ
  ihave #HT := applyErrIs_tree _ $$ Hae
  ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %target
  wp_apply hIs S M err target hpt (HS.2 hpt) $$ [] as %b -
  · iframe #; ipureintro; exact HS.1
  iapply HΦ; itrivial

/-- An `errors.New` variable's error is one the gRPC layer can take (`applyErrIs`; etcd#22869's
`errMemberPromoteOutcomeUnknown`). -/
private theorem errorsNewVar_applyErrIs [_root_.Perennial.errors.Assumptions] (X msg : GoString) :
    EtcdGrove.errorsNewVar (GF := GF) X msg ⊢
      ∃ e : GoInterfaceOk, globalAddr X ↦□ GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) := by
  iintro #Hv
  iapply errVarLeaf_get
  unfold EtcdGrove.errorsNewVar EtcdGrove.errVarLeaf
  icases Hv with ⟨%x, #Hx, #Hm⟩
  iexists _
  iframe Hx
  isplitr
  · ipureintro; first | exact EtcdGrove.errorString_errLeaf x | exact EtcdGrove.errorString_leaf x
  unfold EtcdGrove.errMsgOk
  iapply EtcdGrove.errorMsg_triple
  iexact Hm

/-- **What a context's `Err()` returns** (etcd#22869: `cctx.Err() == context.Canceled`,
`cctx.Err() == context.DeadlineExceeded`): `nil`, `Canceled`'s value (a `*errorString`, at `xc`), or
`DeadlineExceeded`'s (`deadlineExceededError{}`), so that Go's interface `==` with either error steps
(values of different dynamic types are unequal, two `*errorString`s compare as pointers, two
`deadlineExceededError{}` as a field-less struct). -/
private theorem ctxErr_cases (c : GoInterface) (xc : Loc) :
    globalAddr _root_.Perennial.context.Canceled ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xc ⊢
      (if c = interface.nil then iprop(True) else _root_.Perennial.context.isCtxErr (GF := GF) c) -∗
      ⌜c = interface.nil ∨
        c = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xc ∨
        c = interface.mkOk _root_.Perennial.context.deadlineExceededError.ty
          #(zero_val _root_.Perennial.context.deadlineExceededError)⌝ := by
  rcases c with ci | _
  rotate_left
  · iintro #_ #_; ipureintro; exact Or.inl rfl
  simp only [reduceCtorEq, ↓reduceIte]
  iintro #HeC #Hc
  iunfold _root_.Perennial.context.isCtxErr at Hc
  icases Hc with (⟨#Hc1, %x, %hx, -⟩ | ⟨-, %hx⟩)
  · icombine Hc1 HeC gives %h
    ipureintro; exact Or.inr (Or.inl h)
  · ipureintro; exact Or.inr (Or.inr hx)

/-- `promoteMember`'s outcome at a non-`nil` error, with what `PromoteMember` needs of the error
(`errors.Is` and `Error()` take it, its message valid UTF-8), kept. -/
private theorem promote_errFacts [_root_.Perennial.errors.Assumptions] (s : Loc) (E : apply.AEnv GF)
    (n : Nat) (tok : Option GoString) (Pin Pm : IProp GF) (Qm : GoInterface → IProp GF)
    (Qin : GoSlice → GoInterface → IProp GF) (sl : GoSlice) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      (memCfgAns Qin sl err ∨ (⌜err ≠ GoInterface.nil⌝ ∗ Pin ∗
        ((applyErrIs err ∗ authErrVarIs err ∗ adminWhy s E.authMode n tok err ∗ Pm) ∨
         ((∃ ai : Option go_etcd_io.etcd.server.v3.auth.AuthInfo, adminRes E.authMode ai) ∗
          memChkAns Qm err)))) -∗
      (memCfgAns Qin sl err ∨ (⌜err ≠ GoInterface.nil⌝ ∗ Pin ∗
        ((applyErrIs err ∗ authErrVarIs err ∗ adminWhy s E.authMode n tok err ∗ Pm) ∨
         ((∃ ai : Option go_etcd_io.etcd.server.v3.auth.AuthInfo, adminRes E.authMode ai) ∗
          memChkAns Qm err)))) ∗
      (applyErrIs err ∗ v3rpc.errMsgP err utf8Valid) := by
  iintro #Hpa Hout
  icases Hout with (Hc | ⟨%Hne, HPin, (⟨#Hae, #Hv, Hw, HPm⟩ | ⟨Hai, Hc⟩)⟩)
  · iunfold memCfgAns at Hc
    icases Hc with ⟨HQ, (⟨%Hen, -⟩ | ⟨%Hn2, #Hae, #Hm⟩)⟩
    · exact absurd Hen hne
    isplitl [HQ]
    · ileft; iunfold memCfgAns; iframe HQ; iright; iframe Hae Hm; ipureintro; exact Hn2
    iframe Hae Hm
  · ihave #Hm := errMsgP_of_authErrVarIs err hne $$ Hpa Hv
    isplitl [HPin Hw HPm]
    · iright; iframe HPin; isplitl []
      · ipureintro; exact Hne
      ileft; iframe Hw HPm Hae Hv
    iframe Hae Hm
  · iunfold memChkAns at Hc
    icases Hc with ⟨HQ, (%Hen | ⟨#Hae, #Hm⟩)⟩
    · exact absurd Hen hne
    isplitl [HPin Hai HQ]
    · iright; iframe HPin; isplitl []
      · ipureintro; exact Hne
      iright; iframe Hai; iunfold memChkAns; iframe HQ; iright; iframe Hae Hm
    iframe Hae Hm

set_option hygiene false in
/-- A return of an error of the forwarding (`err ≠ nil`, `Herr : applyErrIs err`): the deferred
`cancel()`, then the postcondition's last disjunct. -/
local macro "promote_err" Herr:ident : tactic => `(tactic| (
  (try wp_auto)
  (try wp_for_post)
  (try wp_for_post)
  (try wp_apply Hcancel)
  (try wp_auto)
  iapply HΦ
  iframe HRD
  iright; iright; iright
  isplitr
  · ipureintro; nofun
  iexact $Herr))

set_option hygiene false in
/-- (etcd#22869) A context error `cx` (`Hcx`, a context's `Err()`'s), compared with `context.Canceled`
or `context.DeadlineExceeded`: its three cases (`ctxErr_cases`), each comparison stepped. -/
local macro "ctx_split" : tactic => `(tactic| (
  ihave %Hcs := ctxErr_cases cx xc $$ HeC Hcx
  iclear Hcx
  rcases Hcs with rfl | rfl | rfl <;>
    ((try wp_auto) <;> (try simp only [interface.mkOk, hne, hne', ↓reduceIte, decide_true]) <;>
      (try wp_auto))))

set_option hygiene false in
/-- (etcd#22869) After the forwarding loop: `if cctx.Err() == context.DeadlineExceeded { if
mayHaveApplied && ctx.Err() == nil { return nil, errMemberPromoteOutcomeUnknown }; return nil,
ErrTimeout }; return nil, ErrCanceled`: each an error of the forwarding. -/
local macro "promote_tail" : tactic => `(tactic| (
  (try icases IHo with ⟨%m, mHA⟩)
  (try wp_auto)
  wp_apply HErrU $$ [] as %cx - #Hcx
  ctx_split
  all_goals first
    | promote_err HeCanE
    | (cases m with
       | false => promote_err HeToE
       | true =>
         (try wp_auto)
         wp_apply HErrPU $$ [] as %pe2 - -
         rcases pe2 with pei2 | _
         · (try wp_auto)
           promote_err HeToE
         · (try wp_auto)
           promote_err HeUE)
    | ((try wp_auto)
       wp_apply HErrPU $$ [] as %pe2 - -
       rcases pe2 with pei2 | _
       · (try wp_auto)
         promote_err HeToE
       · (try wp_auto)
         promote_err HeUE)))

theorem EtcdServer.PromoteMember.wp_proof
    (hPM : EtcdServer.promoteMember.spec (GF := GF) (hG := hG))
    (hWl : EtcdServer.waitLeader.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hWLV : prometheus.CounterVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG)) :
    EtcdServer.PromoteMember.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr ctx cd tok id Pin Pm Qm Qin Qfw n
  -- (etcd#22869) Go's `==` on `deadlineExceededError{}` (a field-less struct) and the type facts
  -- `ctx_split` steps the interface comparisons with
  have hf : _root_.Perennial.context.deadlineExceededError.fields = [] := by
    unfold _root_.Perennial.context.deadlineExceededError.fields; rfl
  haveI : ⟦CheckComparable (go.StructType _root_.Perennial.context.deadlineExceededError.fields),
      #()⟧ ⤳[under] #() := by
    rw [hf]; infer_instance
  haveI : ⟦CheckComparable _root_.Perennial.context.deadlineExceededError.ty, #()⟧ ⤳ #() := by
    infer_instance
  haveI : ⟦GoOp GoEquals _root_.Perennial.context.deadlineExceededError.ty,
      (#(zero_val _root_.Perennial.context.deadlineExceededError),
       #(zero_val _root_.Perennial.context.deadlineExceededError))⟧ ⤳ #true := by
    infer_instance
  have hne : ∀ t', _root_.Perennial.context.deadlineExceededError.ty ≠ go.GoType.PointerType t' :=
    _root_.Perennial.context.deadlineExceededError_ne_ptr
  have hne' : ∀ t', go.GoType.PointerType t' ≠ _root_.Perennial.context.deadlineExceededError.ty :=
    fun t' h => hne t' h.symm
  wp_start as ⟨#Hq, #Hr, #Hprt, #Hau, #Hlb, #Hctx, #Hlib, #HtokC, HRD, HPin, HPm, #Hmay, #Hconf,
    #Hfw⟩
  -- `errors.IsCtxErr` takes `context`'s initialization (errors-is-axioms, 2026-11-22)
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold srvPeerRt at Hprt
  icases Hprt with ⟨%rt, #Hrtf, %Hrt⟩
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, -, #HsEV⟩, ⟨-, -, -, -, ⟨%cS, #HcS, #HcSs⟩, ⟨%hvF, #HhvF, %HhvFl⟩, -, -, #HUnk, -⟩⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (hPM s E ctx cd tok id Pin Pm (memChkAns Qm) (memCfgAns Qin) n) $$ [$HRD $HPin $HPm]
    as %sl %err ⟨HRD, Hout⟩
  · iframe #
    iunfold mvcc.txnCtx; iright; iexact Hctx
  (try wp_auto)
  rcases err with ei | _
  rotate_left
  · -- `nil`: `learnerPromoteSucceed.Inc()`, the local answer
    (try wp_auto)
    iunfold prometheus.metric.counterSpec at HcSs
    icases HcSs with ⟨#HInc, -⟩
    wp_apply HInc
    (try wp_auto)
    iapply HΦ
    iframe HRD
    icases Hout with (Hc | ⟨%Hne, -⟩)
    · ileft; iexact Hc
    · exact absurd rfl Hne
  (try wp_auto)
  ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave ⟨Hout, #Hae, #Hmsg⟩ := promote_errFacts s E n tok Pin Pm Qm Qin sl (GoInterface.ok ei)
    (by nofun) $$ Pa Hout
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #HNV, -⟩
  ihave #HvNL := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNotLeader)
    (m := go!"etcdserver: not leader")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
  ihave ⟨%eNL, #HeNL, %HptNL⟩ := errorsNewVar_ptr _ _ $$ HvNL
  (try wp_auto)
  wp_apply (wp_Is_any hIs (GoInterface.ok ei) (GoInterface.ok eNL) HptNL) $$ [] as %bNL -
  · iframe #
  (try wp_auto)
  cases bNL with
  | false =>
    -- `learnerPromoteFailed.WithLabelValues(err.Error()).Inc()`, then the error
    (try wp_auto)
    iunfold v3rpc.errMsgP at Hmsg
    icases Hmsg with ⟨%ei', %Hei', #HEm⟩
    injection Hei' with Hei'
    subst Hei'
    wp_apply HEm as %msg %Hmu
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    (try wp_auto)
    wp_apply hWLV hvF _ [go!"Reason"] [msg] _ $$ [Hlsl] as %c ⟨%ci, %Hci, #Hcs, -⟩
    · iframe #; iframe Hlsl; ipureintro
      refine ⟨HhvFl, rfl, ?_⟩
      intro v hv
      rw [List.mem_singleton] at hv
      subst hv; exact Hmu
    subst Hci
    iunfold prometheus.counterSpec at Hcs
    icases Hcs with ⟨#HInc, -⟩
    (try wp_auto)
    wp_apply HInc
    (try wp_auto)
    iapply HΦ
    iframe HRD
    icases Hout with (Hc | ⟨%Hne, HPin, (⟨#Hae', -, Hw, HPm⟩ | ⟨Hai, Hc⟩)⟩)
    · ileft; iexact Hc
    · iright; ileft; iframe HPin Hae; isplitl []
      · ipureintro; exact Hne
      ileft; iframe Hw HPm
    · iright; ileft; iframe HPin Hae; isplitl []
      · ipureintro; exact Hne
      iright; iframe Hai Hc
  | true =>
    -- off the leader: the forwarding
    iclear Hout
    (try wp_auto)
    ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hq
    ihave #Hrf' := Hrf
    iunfold srvReqFieldsAtM at Hrf'
    icases Hrf' with ⟨-, -, -, -, -, -, #Hfg, #Hfgok, -, #Het, #Htm, -, -, -, -, #Hmid, #Hlead, -, -,
      -, -, -, -, -, -, %Hcfg⟩
    wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) rv.electionTicks rv.tickMs as %tmo -
    · iframe #
    (try wp_auto)
    wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
    · iframe #
    (try wp_auto)
    ihave #Hcc := Hcctx
    iunfold context.isContext at Hcc
    iNamed Hcc
    ihave #HErrU := HErr $$ %Broadcast.Unknown
    -- (etcd#22869) the parent's `Err()`: `ctx.Err() == nil`
    ihave #Hpc := Hctx
    iunfold context.isContext at Hpc
    iNamedSuffix Hpc "P"
    ihave #HErrPU := HErrP $$ %Broadcast.Unknown
    -- the errors the forwarding compares with or returns
    ihave #Prd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
    · iPkgInit
    ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Prd
    icases Hri with ⟨-, -, -, -, -, -, -, -, #HDE⟩
    icases HDE with ⟨%eD, #HeD, %HlD, -⟩
    ihave %HvD := deadlineExceeded_value _ $$ Pctx HeD
    unfold interface.mkOk at HvD
    injection HvD with HvD
    subst HvD
    ihave #Hci := _root_.Perennial.context.isInit_access $$ Pctx
    icases Hci with ⟨-, -, -, -, -, ⟨%xc, #HeC, -⟩, -⟩
    icases HsEV with ⟨-, -, -, #HECan, #HETo, -⟩
    ihave ⟨%eCan, #HeCan, #HeCanE⟩ := errVarLeaf_get _ $$ HECan
    ihave ⟨%eTo, #HeTo, #HeToE⟩ := errVarLeaf_get _ $$ HETo
    ihave ⟨%eU, #HeU, #HeUE⟩ := errorsNewVar_applyErrIs _ _ $$ HUnk
    ihave #HvNoL := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoLeader)
      (m := go!"etcdserver: no leader")
      (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
    ihave ⟨%eNoL, #HeNoL, %HptNoL⟩ := errorsNewVar_ptr _ _ $$ HvNoL
    -- the three refusals' error variables
    ihave #HvLNR := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLearnerNotReady)
      (m := go!"etcdserver: can only promote a learner member which is in sync with leader")
      (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
    ihave ⟨%eLNR, #HeLNR, %HptLNR⟩ := errorsNewVar_ptr _ _ $$ HvLNR
    ihave #Pmb : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
    · iPkgInit
    ihave Hmi : (go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pmb
    icases Hmi with ⟨-, #HMV, -⟩
    ihave #HvINF := errorsNewVars_mem
      (X := go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrIDNotFound)
      (m := go!"membership: ID not found")
      (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipErrMsgs]) $$ HMV
    ihave ⟨%eINF, #HeINF, %HptINF⟩ := errorsNewVar_ptr _ _ $$ HvINF
    ihave #HvMNL := errorsNewVars_mem
      (X := go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrMemberNotLearner)
      (m := go!"membership: can only promote a learner member")
      (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipErrMsgs]) $$ HMV
    ihave ⟨%eMNL, #HeMNL, %HptMNL⟩ := errorsNewVar_ptr _ _ $$ HvMNL
    ihave #Hfw' := Hfw
    iunfold promoteHTTPOk at Hfw'
    -- `for cctx.Err() == nil`, with `mayHaveApplied`
    ihave IHo : iprop(∃ (m : Bool), "mHA" ∷ mayHaveApplied_ptr ↦ m) $$ [mayHaveApplied]
    · iexists _; iframe
    wp_for IHo
    wp_apply HErrU $$ [] as %ce - -
    rcases ce with cei | _
    · -- the loop ends: the child is done
      (try wp_auto)
      simp only [reduceCtorEq, ↓reduceIte]
      cleanup_bool_decide
      try simp only [false_neq_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      try simp only [_root_.decide_true, ↓reduceIte]
      promote_tail
    (try wp_auto)
    try simp only [_root_.decide_true, ↓reduceIte]
    (try wp_auto)
    -- `leader, err := s.waitLeader(cctx)`
    wp_apply (hWl s E ρ γr cctx _) $$ [] as %ldr %lerr Hl
    · iframe #; iapply v3rpc.ctxDoneErr_of_isContext; iexact Hcctx
    (try wp_auto)
    icases Hl with (⟨%Hln, %mv, %urls, #Hm, #Hurls⟩ | ⟨%Hln, #Hle⟩)
    rotate_left
    · obtain ⟨rfl, Hne⟩ := Hln
      rcases lerr with lei | _
      rotate_left
      · exact absurd rfl Hne
      (try wp_auto)
      -- `if errorspkg.Is(err, errors.ErrNoLeader)`
      wp_apply (wp_Is_any hIs (GoInterface.ok lei) (GoInterface.ok eNoL) HptNoL) $$ [] as %bNoL -
      · iframe #
      cases bNoL with
      | false => promote_err Hle
      | true =>
        (try wp_auto)
        -- `if cctx.Err() == context.Canceled`
        wp_apply HErrU $$ [] as %cx - #Hcx
        ctx_split
        all_goals first
          | promote_err HeCanE
          | (-- `if mayHaveApplied && cctx.Err() == context.DeadlineExceeded && ctx.Err() == nil`
             cases m with
             | false => promote_err Hle
             | true =>
               (try wp_auto)
               wp_apply HErrU $$ [] as %cx - #Hcx
               ctx_split
               all_goals first
                 | promote_err Hle
                 | (wp_apply HErrPU $$ [] as %pe - -
                    rcases pe with pei | _
                    · (try wp_auto)
                      promote_err Hle
                    · -- `break`: after the loop
                      (try wp_auto)
                      wp_for_post
                      promote_tail))
    subst Hln
    (try wp_auto)
    ihave %Hul := ownSlice_len $$ Hurls
    ihave #Hm2 := Hm
    iStructNamed Hm2
    iStructNamed RaftAttributes
    (try wp_auto)
    -- `for _, url := range leader.PeerURLs`
    ihave IH : iprop(∃ (j : w64) (u : GoString) (m' : Bool), "i" ∷ i_ptr ↦ j ∗ "url" ∷ url_ptr ↦ u ∗
        "mHA" ∷ mayHaveApplied_ptr ↦ m' ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z mv.RaftAttributes'.PeerURLs'.len⌝) $$ [i url mHA]
    · iexists W64 0, _, _
      simp only [named]
      iframe
      ipureintro; constructor
      · decide
      · have := Hul.2; word
    wp_for IH
    try simp only [if_decide_bool_eq_true]
    wp_if_destruct
    · have Hlt : sint.nat j < urls.length := by unfold sint.nat at *; word
      obtain ⟨u', Hu⟩ : ∃ u, urls[sint.nat j]? = some u := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z mv.RaftAttributes'.PeerURLs'.len := ⟨Hj.1, Hif⟩
      rw [ite_eq_left Hbnd]
      icases ownSlice_elem_acc (sint.Z j) u' _ DFrac.discard urls Hj.1 Hu $$ Hurls with ⟨#Hue, -⟩
      (try wp_auto)
      -- `if cctx.Err() != nil { break }`
      wp_apply HErrU $$ [] as %ce4 - -
      rcases ce4 with cei4 | _
      · (try wp_auto)
        wp_for_post
        (try wp_for_post)
        iframe
        iexists _
        iframe
      (try wp_auto)
      -- `resp, attemptMayHaveApplied, err := promoteMemberHTTP(cctx, url, id, s.peerRt)`
      wp_apply Hfw' $$ %cctx %u' %rt as %hsl %hmay %herr ⟨HQf, #Hhe⟩
      (try wp_auto)
      rcases herr with hei | _
      rotate_left
      · -- `nil`: the leader's answer
        (try wp_auto)
        wp_for_post
        wp_for_post
        wp_apply Hcancel
        (try wp_auto)
        iapply HΦ
        iframe HRD
        iright; iright; ileft
        isplitr
        · ipureintro; rfl
        iexact HQf
      (try wp_auto)
      -- `mayHaveApplied = mayHaveApplied || attemptMayHaveApplied`
      cases m' <;> cases hmay <;> (try wp_auto)
      all_goals
        -- `errorspkg.Is(err, ErrLearnerNotReady) || ... ErrIDNotFound || ... ErrMemberNotLearner`
        wp_apply (wp_Is_any hIs (GoInterface.ok hei) (GoInterface.ok eLNR) HptLNR) $$ [] as %b1 -
        · iframe #
        (try wp_auto)
        cases b1 with
        | true =>
          (try wp_auto)
          first
          | promote_err HeUE
          | promote_err Hhe
        | false =>
          (try wp_auto)
          wp_apply (wp_Is_any hIs (GoInterface.ok hei) (GoInterface.ok eINF) HptINF) $$ [] as %b2 -
          · iframe #
          (try wp_auto)
          cases b2 with
          | true =>
            (try wp_auto)
            first
            | promote_err HeUE
            | promote_err Hhe
          | false =>
            (try wp_auto)
            wp_apply (wp_Is_any hIs (GoInterface.ok hei) (GoInterface.ok eMNL) HptMNL) $$ [] as %b3 -
            · iframe #
            (try wp_auto)
            cases b3 with
            | true =>
              (try wp_auto)
              first
              | promote_err HeUE
              | promote_err Hhe
            | false =>
              (try wp_auto)
              wp_for_post
              iframe
              iexists j + W64 1, u', _
              iframe
              ipureintro; constructor <;> word
    · (try wp_auto)
      wp_for_post
      (try wp_for_post)
      iframe
      iexists _
      iframe


end proof

end EtcdGrove
end Perennial
