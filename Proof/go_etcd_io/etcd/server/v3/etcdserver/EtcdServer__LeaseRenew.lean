/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseRenew.lean`. Lean-first (no
Rocq counterpart); the lease-renew plan (2026-11-01).

On the leader: `ensureLeadership`, `waitAppliedIndex` (unless `FastLeaseKeepAlive` finds the lease),
`checkLeaseRenew`, then the lessor's `Renew`; on `ErrNotPrimary` (or not the leader), the forwarding
loop: `waitLeader`, `checkLeaseRenew`, `RenewHTTP` to each of the leader's peer URLs, over the
`context.WithTimeout` child of a weak context (`v3rpc.wp_WithTimeout_weak`, k8s 7f-4 Addendum T-k).
After the loop, the child's `Err()` is `nil`, a context error or etcd's no-leader error: on a context
error the switch's default case (an unexpected context error, logged) is unreachable (`errors.Is` of
an error with itself is `true`, `errors.IsCtxErr`); otherwise (`errors.IsStatusErr`) it may be
reached, and logs and returns `ErrCanceled`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseRenew
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__checkLeaseRenew
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ensureLeadership
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitAppliedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseRenewAsPrimary
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewHTTP
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerUrls
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RenewForward
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__isLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__FeatureEnabled
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.attribute.Int64
public import Spec.errors.Is
public import Spec.errors.IsCtxErr
public import Spec.errors.IsStatusErr
public import Proof.errors.CtxErr
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WithTimeoutWeak
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- (#90 R2, the forwarded `404`) The forwarded renewal's grant witness: `some id` when `b` (the caller's witness is
there and the lease mode revocable), else none. -/
private noncomputable def renewOg (b : Prop) (id : w64) : Option w64 :=
  @ite _ b (Classical.propDecidable b) (some id) none

private theorem renewOg_some {b : Prop} {id i : w64} (h : renewOg b id = some i) : b ∧ i = id := by
  unfold renewOg at h
  split at h
  · injection h with h; exact ⟨by assumption, h.symm⟩
  · cases h

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The lessor's error variables `LeaseRenew` returns or compares with (`leaseInit`). -/
private theorem renewErrs [_root_.Perennial.errors.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrNotPrimary ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) ∗ ⌜errLeaf e⌝) ∗
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) ∗ ⌜errLeaf e⌝) := by
  iintro #Hpkg
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, -, -, -, -, -, -, -, -, -, #Hnp, -⟩
  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hnf Hnp
  icases Hnp with ⟨%e1, #He1, %Hl1, #Hm1⟩
  icases Hnf with ⟨%e2, #He2, %Hl2, #Hm2⟩
  isplitl
  · iexists e1; iframe He1; isplitl
    · iapply applyErrIs_leaf e1 Hl1; iunfold errMsgOk; iexact Hm1
    · ipureintro; exact Hl1
  · iexists e2; iframe He2; isplitl
    · iapply applyErrIs_leaf e2 Hl2; iunfold errMsgOk; iexact Hm2
    · ipureintro; exact Hl2

/-- etcd's no-leader error is a status error (`rpctypes`' package facts). -/
private theorem noLeader_statusErrOk :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      □ ∀ err : GoInterface, noLeaderErr err -∗ go_etcd_io.etcd.cache.v3.statusErrOk err := by
  iintro #Hp
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%e, #He, #Hs⟩, -⟩
  iintro !> %err #Hn
  iunfold noLeaderErr at Hn
  icases Hn with ⟨%e', #He', %Heq⟩
  icombine He He' gives %h
  subst Heq
  rw [← h]
  iexact Hs

set_option hygiene false in
/-- A return of an error (`err ≠ nil`, `Herr : applyErrIs err`): the span's `End`, then the
postcondition. -/
local macro "renew_err" Herr:ident Hn:ident : tactic => `(tactic| (
  (try wp_auto)
  (try wp_for_post)
  (try wp_apply Hcancel)
  (try wp_auto)
  wp_apply HEnd
  (try wp_auto)
  iapply HΦ
  iframe HRD Htok Hetok Hlgr Hrrd
  iright
  isplitr
  · ipureintro; nofun
  isplitr
  · iexact $Herr
  first | (iright; iexact $Hn) | (ileft; iexact $Hn)))

set_option hygiene false in
/-- A return of the leader's block (`err ≠ nil`, `Herr : applyErrIs err`) at the join after it
(`wp_join` at `if s.isLeader()`): the join's return disjunct. -/
local macro "renew_ret" Herr:ident Hn:ident : tactic => `(tactic| (
  (try wp_auto)
  iright
  isplitr
  · ipureintro; first | rfl | trivial
  iexists _, _
  iframe HRD Htok Hetok Hlgr Hrrd
  iframe
  iright
  isplitr
  · ipureintro; nofun
  isplitr
  · iexact $Herr
  first | (iright; iexact $Hn) | (ileft; iexact $Hn)))

set_option hygiene false in
/-- The switch on the done child's error `cerr` when it is `nil` or etcd's no-leader error
(`Hso : statusErrOk cerr`): each arm returns `ErrTimeout` or `ErrCanceled`, the default one after
logging. -/
local macro "renew_switch_weak" : tactic => `(tactic| (
  -- `case errorspkg.Is(err, context.DeadlineExceeded): return -1, errors.ErrTimeout`
  wp_apply (hIsS cerr (GoInterface.ok eD) none (Or.inr (Or.inr HvD))) $$ [] as %b1 -
  · iframe #; try iapply go_etcd_io.etcd.cache.v3.isDescs_none
  (try wp_auto)
  cases b1 with
  | true =>
    (try wp_auto)
    renew_err HeToE NTo
  | false =>
    (try wp_auto)
    -- `case errorspkg.Is(err, context.Canceled): return -1, errors.ErrCanceled`
    wp_apply (hIsS cerr (GoInterface.ok eC) none (Or.inr (Or.inl ⟨eC, rfl, HlC.1⟩))) $$ [] as %b2 -
    · iframe #; try iapply go_etcd_io.etcd.cache.v3.isDescs_none
    (try wp_auto)
    cases b2 with
    | true =>
      (try wp_auto)
      renew_err HeCanE NCan
    | false =>
      (try wp_auto)
      -- `default: s.Logger().Warn("Unexpected lease renew context error", zap.Error(err))`
      wp_apply hZE as %f2 -
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply hLg s w.lg $$ [Hlgr] as ⟨-, Hlgr⟩
      · iframe #; iframe Hlgr
      (try wp_auto)
      wp_apply hWarn w.lg $$ []
      · iframe #
      (try wp_auto)
      renew_err HeCanE NCan))

set_option hygiene false in
/-- The forwarding to the leader (from `cctx, cancel := context.WithTimeout(...)` on). -/
local macro "renew_forward" : tactic => `(tactic| (
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) rv.electionTicks rv.tickMs as %tmo -
  · iframe #
  (try wp_auto)
  wp_apply v3rpc.wp_WithTimeout_weak ctx1 cd tmo $$ [Hetok]
    as %cctx %γc %cancel %dl ⟨Hetok, #Hcancel, #Hcctx, #Hcvf, #Hccause⟩
  · iframe #; iframe Hetok; try iPkgInit
  (try wp_auto)
  ihave #Hnetw' : http.netCtxOk cctx $$ []
  · iapply http.netCtxOk_of_netCtxOkC
    isplitl []
    · iPkgInit
    iapply http.netCtxOkC_from
    iframe #
  ihave #Hcc := Hcctx
  iunfold v3rpc.ctxChildErr at Hcc
  iNamed Hcc
  wp_for
  wp_apply HErr $$ [] as %ce -
  rcases ce with cei | _
  · -- the loop ends: the context's `Err()` is not `nil`
    (try wp_auto)
    simp only [reduceCtorEq, ↓reduceIte]
    cleanup_bool_decide
    try simp only [false_neq_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    try simp only [_root_.decide_true, ↓reduceIte]
    (try wp_auto)
    -- `err := cctx.Err()`: `nil`, a context error or etcd's no-leader error
    wp_apply HErr $$ [] as %cerr #Hcv
    ihave #Prd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
    · iPkgInit
    ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Prd
    icases Hri with ⟨-, -, -, -, -, -, -, #HCan, #HDE⟩
    iunfold errVarLeaf at HCan
    icases HCan with ⟨%eC, #HeC, %HlC, -⟩
    icases HDE with ⟨%eD, #HeD, %HlD, -⟩
    ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    ihave %HvD := deadlineExceeded_value _ $$ Pctx HeD
    -- (#45) the two targets' descriptions, which `errors.Is` takes
    ihave #HtdC : (∃ m', go_etcd_io.etcd.cache.v3.descIs (GF := GF) (GoInterface.ok eC) m') $$ []
    · iapply go_etcd_io.etcd.cache.v3.isCtxErr_descIs
      iapply _root_.Perennial.context.isCtxErr_of_Canceled $$ Pctx HeC
    ihave #HtdD : (∃ m', go_etcd_io.etcd.cache.v3.descIs (GF := GF) (GoInterface.ok eD) m') $$ []
    · rw [HvD]
      iexists _
      iapply go_etcd_io.etcd.cache.v3.descIs_deadlineZero
    icases HsEV with ⟨-, -, -, #HECan, #HETo, -⟩
    ihave ⟨%eCan, #HeCan, #HeCanE⟩ := errVarLeaf_get _ $$ HECan
    ihave ⟨%eTo, #HeTo, #HeToE⟩ := errVarLeaf_get _ $$ HETo
    -- (#90 keepAliveOnce) the two are `etcdserver/errors`' variables, not `ErrLeaseNotFound`
    ihave #VCan := EtcdGrove.errVarIn_of_cells (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
      (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCanceled) (m := go!"etcdserver: request cancelled")
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) eCan $$ Hcells HeCan
    ihave #NCan := leasehttp.notLeaseNotFound_of_errVarIn _ hlE _ $$ CLNF VCan
    ihave #VTo := EtcdGrove.errVarIn_of_cells (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
      (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) eTo $$ Hcells HeTo
    ihave #NTo := leasehttp.notLeaseNotFound_of_errVarIn _ hlE _ $$ CLNF VTo
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #HsoL := noLeader_statusErrOk $$ Prt
    (try wp_auto)
    icases Hcv with (%Hcn | #HcE | #HnL)
    · -- `nil` (the model does not keep `Err()` non-nil once it was)
      ihave #Hso : go_etcd_io.etcd.cache.v3.statusErrOk (GF := GF) cerr $$ []
      · iunfold go_etcd_io.etcd.cache.v3.statusErrOk; iintro !> %e %h; rw [Hcn] at h; cases h
      renew_switch_weak
    rotate_left
    · -- etcd's no-leader error (the parent was the require-leader wrapper, cancelled)
      ihave #Hso := HsoL $$ HnL
      renew_switch_weak
    -- a context error: the default case is unreachable
    -- `case errorspkg.Is(err, context.DeadlineExceeded): return -1, errors.ErrTimeout`
    wp_apply hIsC cerr (GoInterface.ok eD) $$ [] as %b1 %Hb1
    · iframe #
    (try wp_auto)
    cases b1 with
    | true =>
      (try wp_auto)
      renew_err HeToE NTo
    | false =>
      (try wp_auto)
      -- `case errorspkg.Is(err, context.Canceled): return -1, errors.ErrCanceled`
      wp_apply hIsC cerr (GoInterface.ok eC) $$ [] as %b2 %Hb2
      · iframe #
      (try wp_auto)
      cases b2 with
      | true =>
        (try wp_auto)
        renew_err HeCanE NCan
      | false =>
        -- the default case: `err` is one of the two
        iunfold _root_.Perennial.context.isCtxErr at HcE
        icases HcE with (⟨#Hcv, -⟩ | ⟨#Hcv, -⟩)
        · ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hcv HeC
          exact absurd (Hb2 Hag) (by simp)
        · ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hcv HeD
          exact absurd (Hb1 Hag) (by simp)
  (try wp_auto)
  simp only [_root_.decide_true, ↓reduceIte]
  (try wp_auto)
  -- `leader, lerr := s.waitLeader(cctx)`
  wp_apply (hWl s E ρ γr cctx _) $$ [] as %ldr %lerr Hl
  · iframe #; try (iapply v3rpc.ctxDoneErr_of_child; iexact Hcctx)
  (try wp_auto)
  icases Hl with (⟨%Hln, %mv, %urls, #Hm, #Hurls, %Hplain, #Hlurls⟩ | ⟨%Hln, #Hle, #Hlv⟩)
  rotate_left
  · obtain ⟨rfl, Hne⟩ := Hln
    ihave #NLe := leasehttp.notLeaseNotFound_of_errVarIn _ hlE _ $$ CLNF Hlv
    rcases lerr with lei | _
    · renew_err Hle NLe
    · exact absurd rfl Hne
  subst Hln
  -- (#90 R2) the leader's network: each URL `http://` and a raft host, and the network's renewal registry
  ihave ⟨%γn, %HγnN, #Hreg, #Hhosts⟩ := srvLeaderUrls_hosts _ _ $$ Hlurls
  -- (#90 R2) the member's tie to the cluster's KV-names pin, which unwraps the network's promise
  ihave #Htie := isServerReqM_kvTie _ _ _ _ $$ Hq
  (try wp_auto)
  -- `if err := s.checkLeaseRenew(ctx, id); err != nil { return 0, err }`
  wp_apply (hChk s E γl ctx1 _ tok ρ.kv.au id n m) $$ [HRD Htok] as %cerr ⟨%Hcau, HRD, Htok, #Hce, Hcok⟩
  · iframe #; iframe HRD Htok; ipureintro; exact Hbound
  rcases cerr with cei | _
  · ihave #Hcev : iprop(⌜oPg.isSome⌝ -∗ ⌜ρ.kv.lm = .revocable⌝ -∗ ⌜ρ.kv.au = true⌝ ∨ revokedK ρ.kv id) $$ []
    · iintro %_ %_; ileft; ipureintro; exact Hcau (by nofun)
    renew_err Hce Hcev
  ihave #Hchk1 := Hcok $$ %rfl
  (try wp_auto)
  ihave %Hul := ownSlice_len $$ Hurls
  ihave #Hm2 := Hm
  iStructNamed Hm2
  iStructNamed RaftAttributes
  ihave #Plh : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp $$ []
  · iPkgInit
  ihave Hlh : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plh
  icases Hlh with ⟨#Hpfx, -⟩
  (try wp_auto)
  -- `for _, url := range leader.PeerURLs`
  ihave IH : iprop(∃ (j : w64) (u : GoString), "i" ∷ i_ptr ↦ j ∗ "url" ∷ url_ptr ↦ u ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z mv.RaftAttributes'.PeerURLs'.len⌝) $$ [i url]
  · iexists W64 0, _
    simp only [named]
    iframe
    ipureintro; constructor
    · decide
    · have := Hul.2; word
  wp_for IH
  try simp only [if_decide_bool_eq_true]
  wp_if_destruct
  · have Hlt : sint.nat j < urls.length := by unfold sint.nat at *; word
    obtain ⟨u, Hu⟩ : ∃ u, urls[sint.nat j]? = some u := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z mv.RaftAttributes'.PeerURLs'.len := ⟨Hj.1, Hif⟩
    rw [ite_eq_left Hbnd]
    icases ownSlice_elem_acc (sint.Z j) u _ DFrac.discard urls Hj.1 Hu $$ Hurls with ⟨#Hue, -⟩
    (try wp_auto)
    -- `ttl, err := leasehttp.RenewHTTP(cctx, id, lurl, s.peerRt)`
    -- (#90 R2) `RenewHTTP` at the leader's host `h` and raft's protocol there (`RenewHTTP.spec`), at the caller's
    -- send time `oτ0` (`realTimeLbX oτ0`, `Hτ`)
    ihave ⟨%h, %Hhu, #Hpa⟩ := Hhosts $$ %u %(List.mem_of_getElem? Hu)
    -- (#90 R2, the forwarded `404`) the ticket's grant witness: the caller's (`HPg`) at the network's names (`Htie`)
    ihave #Hgw : iprop(□ (∀ i : w64, ⌜renewOg (oPg.isSome = true ∧ ρ.kv.lm = .revocable) id = some i⌝ -∗
        γn.N.grantW i)) $$ []
    · imodintro
      iintro %i %hi
      obtain ⟨⟨hs, hl⟩, hi'⟩ := renewOg_some hi
      rw [hi', HγnN]
      iapply srvNet_grantW_intro ρ.raft.raft ρ.kv id $$ Htie
      rw [hkv]
      have hl' : γr.kv.lm = .revocable := by rw [← hkv]; exact hl
      ihave Hg := HPg $$ %hs %hl'
      iexact Hg
    wp_apply (hHttp cctx _ id (u ++ go!"/leases") h rt (raftProto (netRh γn)) γn.rnw lease.realTimeLbX
        γn.N.renewP oτ0 γn.N.nfP γn.N.grantW (renewOg (oPg.isSome = true ∧ ρ.kv.lm = .revocable) id)
        (by rw [Hhu.1, List.append_assoc]) Hhu.2 (fun i hi => (renewOg_some hi).2)
        (leasehttp.raftProto_renewProtoOk (netRh γn)))
        $$ [] as %ttl %herr Hh
    · iframe #
      iapply v3rpc.ctxDoneErr_of_child; iexact Hcctx
    (try wp_auto)
    -- `if err == nil || errorspkg.Is(err, lease.ErrLeaseNotFound) { return ttl, err }`
    icases Hh with (⟨%Hhn, %Hpos, Hnil⟩ | ⟨%Hhn, #Hhe, #Hnf⟩ | ⟨%Hhn, #Hhx⟩)
    · subst Hhn
      (try wp_auto)
      wp_for_post
      wp_for_post
      wp_apply Hcancel
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe HRD Htok Hetok Hlgr Hrrd
      ileft
      isplitr
      · ipureintro; rfl
      isplitl []
      · iexact Hchk1
      isplitl []
      · -- (#90 R2, the forwarded TTL) `RenewHTTP`'s nil arm: the leader's `200` carries `0 < ttl` (`raftProto`)
        ipureintro; exact Hpos
      -- (#90 R2) the forwarded promise: `RenewHTTP`'s nil arm at the network's `renewP`, unwrapped at the member's KV
      -- names through its tie (`srvNet_renewP_elim`), is `LeaseRenew.spec`'s (`renewPromiseK_nilArm`)
      iapply renewPromiseK_nilArm ρ.kv id ttl oτ0
      iintro %τ0 %hτ
      ihave Hp := Hnil $$ %τ0 %hτ
      iapply srvNet_renewP_elim ρ.raft.raft ρ.kv id (τ0 : Rat) ttl $$ Htie
      rw [← HγnN]
      iexact Hp
    rotate_left
    · -- (mapkeys, 2026-11-26) a library's error, not `ErrLeaseNotFound`: `errors.Is` is `false`
      rcases herr with hei | _
      rotate_left
      · exact absurd rfl Hhn
      (try wp_auto)
      iunfold leasehttp.notLeaseNotFound at Hhx
      ihave #Hnm := Hhx $$ %eNF HNF
      iunfold errors.noMatchTree at Hnm
      icases Hnm with ⟨%S, %M, #Htree, %HS, -⟩
      have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
      wp_apply hIs S M _ (GoInterface.ok eNF) hpt HS.2.1 $$ [] as %b ⟨-, -, %Hb⟩
      · iframe #; ipureintro; exact HS.1
      have hb : b = false := by
        cases b
        · rfl
        · exfalso
          obtain ⟨ii, hS, hii⟩ := Hb eNF rfl HNFl.1 Hhn rfl
          obtain ⟨hne, hM⟩ := HS.2.2 ii hS
          rcases hii with h | h
          · exact hne h
          · exact hM h
      subst hb
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, u
      iframe
      ipureintro; constructor <;> word
    rcases herr with hei | _
    rotate_left
    · exact absurd rfl Hhn
    (try wp_auto)
    ihave #HT := applyErrIs_tree _ $$ Hhe
    ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eNF)
    have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
    wp_apply hIs S M _ (GoInterface.ok eNF) hpt (HS.2 hpt) $$ [] as %b -
    · iframe #; ipureintro; exact HS.1
    (try wp_auto)
    cases b with
    | true =>
      (try wp_auto)
      wp_for_post
      -- (#90 R2, the forwarded `404`) `RenewHTTP`'s `ErrLeaseNotFound` arm: the network's not-found evidence at the
      -- ticket's grant witness `id` (`Hnf`), unwrapped at the member's KV names (`srvNet_nfP_elim`, `Htie`)
      ihave #Hfw : iprop(⌜oPg.isSome⌝ -∗ ⌜ρ.kv.lm = .revocable⌝ -∗ ⌜ρ.kv.au = true⌝ ∨ revokedK ρ.kv id) $$ []
      · iintro %hs %hl
        cases hlr : ρ.raft.raft.lr with
        | false =>
          -- #90 R2 SORRY (forwarded 404, `γ.lr = false`): where the peer addresses do not route `/leases` to the
          -- lease handler, the network's not-found evidence is vacuous (`srvNet_nfP_vac`), and the leader's mux
          -- answers a forwarded renewal `404` (`ErrLeaseNotFound`) of a live lease. Needs `LeaseRenew.spec` to take
          -- `oPg.isSome → ρ.raft.raft.lr = true` (`ltr2-handoff.md`, r2g's item 4), threaded to its callers.
          sorry
        | true =>
          ihave Hn : iprop((srvNet ρ.raft.raft).nfP id) $$ []
          · rw [← HγnN]
            iapply Hnf
            ipureintro
            unfold renewOg
            exact if_pos ⟨hs, hl⟩
          ihave H := srvNet_nfP_elim ρ.raft.raft ρ.kv id hlr $$ Htie
          ispecialize H $$ Hn %hl
          iexact H
      renew_err Hhe Hfw
    | false =>
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, u
      iframe
      ipureintro; constructor <;> word
  · (try wp_auto)
    -- `time.Sleep(50 * time.Millisecond)`, then the next round
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_apply time.wp_Sleep
    (try wp_auto)
    wp_for_post
    iframe))

set_option hygiene false in
/-- The leader's block falls through to the forwarding: the join's first disjunct. -/
local macro "renew_fall" : tactic => `(tactic| (
  (try wp_auto)
  ileft
  isplitr
  · ipureintro; first | rfl | trivial
  iframe))

set_option hygiene false in
/-- `if err := s.waitAppliedIndex(); err != nil { return 0, err }`. -/
local macro "renew_wait" : tactic => `(tactic| (
  wp_apply (hWai s E ρ γr) as %werr Hw
  · iframe #
  rcases werr with wei | _
  · icases Hw with (%Hwn | ⟨%Hwn, #Hwe, #Hwv⟩)
    · cases Hwn
    ihave #NWa := leasehttp.notLeaseNotFound_of_errVarIn _ hlE _ $$ CLNF Hwv
    renew_ret Hwe NWa
  iclear Hw
  (try wp_auto)))

set_option hygiene false in
/-- The leader's tail: `checkLeaseRenew`, then the lessor's `Renew`; on `ErrNotPrimary`, the fall
through to the forwarding (the join's first disjunct). -/
local macro "renew_leader_tail" : tactic => `(tactic| (
  wp_apply (hChk s E γl ctx1 _ tok ρ.kv.au id n m) $$ [HRD Htok] as %cerr ⟨%Hcau, HRD, Htok, #Hce, Hcok⟩
  · iframe #; iframe HRD Htok; ipureintro; exact Hbound
  rcases cerr with cei | _
  · ihave #Hcev : iprop(⌜oPg.isSome⌝ -∗ ⌜ρ.kv.lm = .revocable⌝ -∗ ⌜ρ.kv.au = true⌝ ∨ revokedK ρ.kv id) $$ []
    · iintro %_ %_; ileft; ipureintro; exact Hcau (by nofun)
    renew_ret Hce Hcev
  ihave #Hchk1 := Hcok $$ %rfl
  (try wp_auto)
  -- (lease timing S5 stage B, 2026-12-06) the fork's `leaseRenewAsPrimary(ctx, id)`, at the span's
  -- weak context: `Renew` within the primary's acknowledgement window, its errors `Renew`'s
  -- (#90 keepAliveOnce) at the caller's send time `oτ0`
  -- (#90 keepAliveOnce E1) the caller's grant witness `oPg`
  wp_apply (hRAP s E γr γl rv.electionTicks rv.tickMs true ctx1 cd id oτ0 _ oPg) $$ [Htok Hrrd Hetok]
    as %ttl %rerr ⟨Hlc, Hrrd, Htok, Hre⟩
  · iframe #; iframe Htok Hrrd
    rw [show leaseCtx (GF := GF) true ctx1 cd =
      iprop(srvCtxWeak ctx1 cd ∗ v3rpc.ctxCauseOk ctx1 ∗ levelTok v3rpc.ctxErrLvl) from rfl]
    iframe Hetok; iframe #
    try iexact HPg
  ihave Hlc := (show leaseCtx (GF := GF) true ctx1 cd ⊢
      iprop(srvCtxWeak ctx1 cd ∗ v3rpc.ctxCauseOk ctx1 ∗ levelTok v3rpc.ctxErrLvl) by
    first | (rw [leaseCtx_true]; done) | (rw [leaseCtx_true]; exact .rfl)) $$ Hlc
  icases Hlc with ⟨-, -, Hetok⟩
  (try wp_auto)
  icases Hre with (⟨%Hrn, %Htpos, Hprm⟩ | ⟨%e, #He, %Hre⟩ | ⟨%e, #He, %Hre, #Hnfev⟩)
  · subst Hrn
    (try wp_auto)
    iright
    isplitr
    · ipureintro; first | rfl | trivial
    iexists _, _
    iframe HRD Htok Hlgr Hrrd
    iframe
    ileft
    isplitr
    · ipureintro; rfl
    isplitl []
    · iexact Hchk1
    isplitl []
    · -- (#90 T1) `Renew`'s TTL is positive (`leaseRenewAsPrimary`'s nil arm: `ttlInv`'s `1 ≤ minLeaseTTL`)
      ipureintro; exact Htpos
    rw [hkv]
    iexact Hprm
  all_goals (
    subst Hre
    first
      | (ihave %Hee := typedPointsto_agree_wand _ _ _ _ _ $$ He HNP
         injection Hee with Hee; subst e; ihave #Hre' := HNPe; ihave #Hn' := NLnp)
      | (ihave %Hee := typedPointsto_agree_wand _ _ _ _ _ $$ He HNF
         injection Hee with Hee; subst e; ihave #Hre' := HNFe
         ihave #Hn' := (show iprop(⌜oPg.isSome⌝ -∗ ⌜γr.kv.lm = .revocable⌝ -∗
             ⌜γr.kv.au = true⌝ ∨ revokedK γr.kv id) ⊢
           iprop(⌜oPg.isSome⌝ -∗ ⌜ρ.kv.lm = .revocable⌝ -∗ ⌜ρ.kv.au = true⌝ ∨ revokedK ρ.kv id) by
             rw [hkv]) $$ Hnfev)
    (try wp_auto)
    -- `if !errorspkg.Is(err, lease.ErrNotPrimary) { return -1, err }`
    ihave #HT := applyErrIs_tree _ $$ Hre'
    ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eNP)
    have hpt : ptrTarget (GoInterface.ok eNP) := fun tii h => by cases h; exact HNPl.1
    wp_apply hIs S M _ (GoInterface.ok eNP) hpt (HS.2 hpt) $$ [] as %b -
    · iframe #; ipureintro; exact HS.1
    (try wp_auto)
    cases b with
    | false => renew_ret Hre' Hn'
    | true =>
      (try wp_auto)
      renew_fall)))

set_option maxHeartbeats 4000000 in
theorem EtcdServer.LeaseRenew.wp_proof
    (hEns : EtcdServer.ensureLeadership.spec (GF := GF) (hG := hG))
    (hWai : EtcdServer.waitAppliedIndex.spec (GF := GF) (hG := hG))
    (hWl : EtcdServer.waitLeader.spec (GF := GF) (hG := hG))
    (hChk : EtcdServer.checkLeaseRenew.spec (GF := GF) (hG := hG))
    (hRAP : EtcdServer.leaseRenewAsPrimary.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hHttp : leasehttp.RenewHTTP.spec (GF := GF) (hG := hG))
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hFE : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hStart : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWithAttr : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hInt64 : «attribute».Int64.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hIsC : errors.IsCtxErr.spec (GF := GF) (hG := hG))
    (hIsS : errors.IsStatusErr.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseRenew.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr γl ctx cd tok id n m oτ0 oPg
  wp_start as ⟨#Hq, #Hr, #Hau, #Hlb, #Hlr, #Hpub, #Hmlb, #Hctx, Hetok, #Hlib, #HtokC, #Hnet, #Hcause, HRD, #Hpool,
    Htok, Hlgr, Hrrd, %Hbound, #Hprt, %Hρ, #Hτ, #HPg⟩
  have hkv : ρ.kv = γr.kv := by simp only [ReqNames.kv, Hρ]
  ihave #HpoolB := lease.lessorRdPoolB_intro γl Hbound $$ Hpool
  -- `errors.IsCtxErr` takes `context`'s initialization (errors-is-axioms, 2026-11-22)
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hlgf, #Hlgn, -⟩
  iunfold srvPeerRt at Hprt
  icases Hprt with ⟨%rt, #Hrtf, #Hrt⟩
  ihave #HrtOk := Hrt
  iunfold transport.peerRtOk at Hrt
  icases Hrt with ⟨%Hrt, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, #HsEV⟩, -⟩
  ihave #Pattr : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.«attribute» $$ []
  · iPkgInit
  ihave #Potr : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.trace $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hInt64 as %kv1 -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨-, -⟩
  (try wp_auto)
  wp_apply hWithAttr as %opt -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨-, -⟩
  (try wp_auto)
  ihave #Hlib' := Hlib
  iunfold context.libCtxOk at Hlib'
  icases Hlib' with ⟨-, -, -, #Hspv⟩
  wp_apply (hStart tr ctx cd _ _) $$ [] as %ctx1 %sp
    ⟨-, #Hwkw, -, #Hmd1, #Hsp, -, -, #Hlibw, #Hnetw, #Hcausew⟩
  · iframe #
  ihave #Hctx1 := Hwkw $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hnet1 := Hnetw $$ Hnet
  ihave #Hcause1 := Hcausew $$ Hcause
  ihave #HtokE := auth.ctxToken_transfer_gate ρ.kv.au ctx ctx1 tok $$ [$Hmd1 $HtokC]
  ihave #Hdis := isServerReadM_disabledGate ρ.kv.au s E γr $$ Hr
  iunfold trace.isSpan at Hsp
  icases Hsp with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hq
  ihave #Hrf' := Hrf
  iunfold srvReqFieldsAtM at Hrf'
  icases Hrf' with ⟨-, -, -, -, -, -, #Hfg, #Hfgok, -, #Het, #Htm, -, -, -, -, #Hmid, #Hlead, -, -, -, -, -, -, -, %Hcfg⟩
  (try wp_auto)
  -- `if s.isLeader()`
  wp_apply (hIsL s rv.memberID) as %isl -
  · iframe #; iunfold srvAtomicU64 at Hlead; iunfold srvLeadInv; iexact Hlead
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave ⟨⟨%eNP, #HNP, #HNPe, %HNPl⟩, ⟨%eNF, #HNF, #HNFe, %HNFl⟩⟩ := renewErrs $$ Hlp
  -- (#90 keepAliveOnce) what tells the errors `LeaseRenew` returns apart from `ErrLeaseNotFound`: the
  -- lessor's cells, and `etcdserver/errors`' (`notLeaseNotFound_of_errVarIn`)
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hlp
  icases Hli with ⟨-, -, -, -, -, -, -, #CLNF, -, -, -, #CLNP⟩
  ihave #VNP := EtcdGrove.errVarIn_of
    (l := [(go_etcd_io.etcd.server.v3.lease.ErrNotPrimary, go!"not a primary lessor")])
    (List.mem_singleton_self _) eNP $$ CLNP HNP
  ihave #NLnp := leasehttp.notLeaseNotFound_of_errVarIn
    [(go_etcd_io.etcd.server.v3.lease.ErrNotPrimary, go!"not a primary lessor")]
    (fun p hp => by
      rw [List.mem_singleton] at hp; subst hp
      exact (by decide : go!"not a primary lessor" ≠ go!"lease not found")) _ $$ CLNF VNP
  ihave #Herrp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Herrp
  icases Hei with ⟨-, -, #Hcells⟩
  have hlE : ∀ p ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs, p.2 ≠ go!"lease not found" := by
    intro p hp heq
    have h : go!"lease not found" ∉ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.snd := by
      simp only [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs, List.map_cons, List.map_nil]; decide
    apply h; rw [← heq]; exact List.mem_map_of_mem hp
  ihave #Hlr' := Hlr
  iunfold srvLessorRd at Hlr'
  icases Hlr' with ⟨%lp, #Hlf, #Hinv⟩
  ihave #Hinv' := Hinv
  iunfold lease.lessorInv at Hinv'
  icases Hinv' with ⟨-, #Hpin, -, -⟩
  ihave #Htx1 : (mvcc.txnCtx (GF := GF) ctx1 cd ∨ srvCtxWeak ctx1 cd) $$ []
  · iright; iexact Hctx1
  (try wp_auto)
  -- `if s.isLeader() { ... }`, joined before the forwarding (proved once, not once per way the
  -- leader's block falls through): the block falls through with the locals and resources, or
  -- returns with the results in `$res0`/`$res1` and the postcondition's facts
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ «$res0_ptr» ↦ zero_val w64 ∗ «$res1_ptr» ↦ GoInterface.nil ∗ s_ptr ↦ s ∗
        id_ptr ↦ id ∗ ctx_ptr ↦ GoInterface.ok ctx1 ∗ E.RD ∗ levelTok lease.lessorLvl ∗
        levelTok v3rpc.ctxErrLvl ∗ srvLgReader s ∗ srvReadReader s γr) ∨
      (⌜v = returnVal #()⌝ ∗ ∃ (ttl : w64) (err : GoInterface), «$res0_ptr» ↦ ttl ∗
        «$res1_ptr» ↦ err ∗ E.RD ∗ levelTok lease.lessorLvl ∗ levelTok v3rpc.ctxErrLvl ∗ srvLgReader s ∗
        srvReadReader s γr ∗
        ((⌜err = GoInterface.nil⌝ ∗ leaseCheckFrom (srvTLSId s) E tok n
            (fun info => leaseKeysVerdictFrom E.authMode n info γl m id .write) ∗ ⌜0 < sint.Z ttl⌝ ∗
            (⌜ρ.kv.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ∃ e : w64,
              validUntilUnderK ρ.kv id e (promiseUntilK (τ0 : Rat) ttl))) ∨
         (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
           ((⌜oPg.isSome⌝ -∗ ⌜ρ.kv.lm = .revocable⌝ -∗ ⌜ρ.kv.au = true⌝ ∨ revokedK ρ.kv id) ∨
            leasehttp.notLeaseNotFound err))))))
    with [«$res0» «$res1» s id ctx HRD Htok Hetok Hlgr Hrrd]
  · renew_fall
  · (try wp_auto)
    -- `if !s.ensureLeadership() { return -1, lease.ErrNotPrimary }`
    -- (srvloops2, 2026-11-21) `ensureLeadership` takes a level of the thread token for `tickMu`'s
    -- pool, 3 or 4: the spare level the spec takes (`v3rpc.ctxErrLvl`, 4; until then level 0,
    -- `lessorLvl`), returned before the check and `Renew`
    wp_apply (hEns s E ρ γr v3rpc.ctxErrLvl) $$ [$Hlgr $Hrrd $Hetok] as %b ⟨Hlgr, Hrrd, Hetok⟩
    · iframe #; ipureintro; right; rfl
    (try wp_auto)
    cases b with
    | false =>
      (try wp_auto)
      renew_ret HNPe NLnp
    | true =>
    (try wp_auto)
    -- `if s.FeatureEnabled(features.FastLeaseKeepAlive)`
    wp_apply (hFE s rv.fg _ none) as %fe -
    · iframe #; ipureintro; simp [serverFeatures]
    (try wp_auto)
    cases fe with
    | true =>
      -- `le := s.lessor.Lookup(id)`, its slot borrowed from the pool for the call (the lease-src
      -- plan), its later stripped by the next steps
      iapply fupd_wp
      imod lease.lessorRdPool_borrow γl ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Htok]
        with ⟨Hrdo, Hback⟩
      · iframe #; iframe
      imodintro
      (try wp_auto)
      iunfold lease.lessorRdOf at Hrdo
      icases Hrdo with ⟨%lp', #Hpin', Hrd⟩
      ihave %Heq := lease.lessorPin_agree γl lp lp' $$ [$Hpin $Hpin']
      subst Heq
      wp_apply (hLk lp γl id m none none) $$ [$Hrd] as %l ⟨Hrd, -, -⟩
      · iframe Hinv Hmlb
        rw [show lease.lookupViewW (GF := GF) γl none none = iprop(True) from rfl]; itrivial
      -- the slot back, for the token
      iapply fupd_wp
      imod Hback $$ [Hrd] with Htok
      · iunfold lease.lessorRdOf; iexists lp; iframe Hpin Hrd
      imodintro
      (try wp_auto)
      wp_if_destruct
      · renew_wait
        renew_leader_tail
      · (try wp_auto)
        renew_leader_tail
    | false =>
      (try wp_auto)
      renew_wait
      renew_leader_tail
  · iintro HQ
    icases HQ with (⟨%Hv, Hr0, Hr1, Hs, Hid, Hc, HRD, Htok, Hetok, Hlgr, Hrrd⟩ |
      ⟨%Hv, %ttl, %err, Hr0, Hr1, HRD, Htok, Hetok, Hlgr, Hrrd, Hpost⟩)
    · subst Hv
      (try wp_auto)
      renew_forward
    · subst Hv
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe HRD Htok Hetok Hlgr Hrrd
      iexact Hpost

end proof

end EtcdGrove
end Perennial
