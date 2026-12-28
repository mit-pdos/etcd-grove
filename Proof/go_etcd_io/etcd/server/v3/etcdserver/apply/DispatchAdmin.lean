/-
**`dispatch` on an admitted admin request in the mode `on`** (the auth plan's E2n, 2026-10-26;
`notes/decisions.md`, "E2n of the auth plan"). Lean-first (no Rocq counterpart).

A second triple of `apply.uberApplier.dispatch` (`uber_applier.go`), beside its spec
(`Spec/.../apply/uberApplier__dispatch.lean`), for the requests the mode `on` admits by their shape
(`adminKindOk`: `SetUp`'s five, `UserAdd`, `RoleAdd`, `UserGrantRole`, `RoleGrantPermission`,
`AuthEnable`): with the current applier's admin triples (`applierAdmin E c a W`, E2m), the admin
side's authority with its fuel (`auth.authOwnFu γa hs`) and the store's write resource `W`, the
request's method runs on a time receipt the caller takes at a Go step of its own (`⧗ 1`, as
`srvWTPool_take_extra` pays for an entry), and its result (`AdminReq.result`: the model's step or its refusal, E2l's
`adminOutFu`) is the admin outcome of `dispatch`'s result (`adminDone`); without `shouldApplyV3`
nothing runs and the authority comes back. The KV, the chain's resources and the critical
section's contract are as for a request that leaves the log as it is (`fin_same` of the spec's
proof). The proof walks the same code as the spec's: every other request kind is ruled out by
`adminKindOk` at its branch.

Not here: its use at `uberApplier.Apply` and `applyEntryNormal` (the mode-on request path), the
current applier's admin triples at the apply thread (`uberOwn` after `restoreAlarms`), and the
borrow of the rest's half of `be` that `W` holds at the server ("E2n of the auth plan").
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__dispatch
public import Spec.errors.Is
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.ApplySecObserve
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminCall
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

/-- **The admin request a request model `rq` carries**, by the field `dispatch` takes
(`dispatchKind`): one of `SetUp`'s five, an `Authenticate` (C1's A2), an auth query (#102 item 5; asked by the
request's principal), or none. -/
def apply.adminReqOf [GooseExts] (rq : apply.IRRModel) : Option apply.AdminReq :=
  match apply.dispatchKind rq with
  | .authUserAdd => rq.authUserAdd.map (fun m => .userAdd m.name m.noPassword)
  | .authRoleAdd => rq.authRoleAdd.map .roleAdd
  | .authUserGrantRole => rq.authUserGrantRole.map (fun ur => .userGrantRole ur.1 ur.2)
  | .authRoleGrantPermission => rq.authRoleGrantPermission.map (fun nw => .roleGrantPermission nw.1 nw.2)
  | .authEnable => some .authEnable
  | .authenticate => rq.authenticate.map (fun am => .authenticate am.name am.simpleToken)
  | .authDisable => some .authDisable
  | .authUserDelete => rq.authUserDelete.map .userDelete
  | .authUserChangePassword => rq.authUserChangePassword.map (fun m => .userChangePassword m.name m.password m.hashed)
  | .authUserRevokeRole => rq.authUserRevokeRole.map (fun nr => .userRevokeRole nr.1 nr.2)
  | .authRoleDelete => rq.authRoleDelete.map .roleDelete
  | .authRoleRevokePermission =>
      rq.authRoleRevokePermission.map (fun rke => .roleRevokePermission rke.1 rke.2.1 rke.2.2)
  | .authUserGet => rq.authUserGet.map (.userGet (apply.principalOf rq).Username')
  | .authUserList => some .userList
  | .authRoleGet => rq.authRoleGet.map (.roleGet (apply.principalOf rq).Username')
  | .authRoleList => some .roleList
  | .authStatus => some .authStatus
  | _ => none

/-- The admin request of an admitted admin kind is no auth query. -/
theorem apply.adminReqOf_isStep [GooseExts] (rq : apply.IRRModel) (h : apply.adminKindOk rq) (ar : apply.AdminReq)
    (har : apply.adminReqOf rq = some ar) : ar.isStep := by
  unfold apply.adminReqOf at har
  unfold apply.adminKindOk at h
  split at har <;> rename_i hk <;> (try rw [hk] at h) <;> (try exact absurd h id) <;>
    first
      | (obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp har; exact trivial)
      | (cases har <;> first | exact trivial | exact absurd h id)

/-- An auth query is of no admitted admin kind. -/
theorem apply.not_adminKindOk_of_query [GooseExts] (rq : apply.IRRModel) (h : apply.authQueryOk rq) :
    ¬ apply.adminKindOk rq := by
  intro ha
  obtain ⟨h, -⟩ := h
  unfold apply.adminKindOk at ha
  unfold apply.authQueryOf at h
  split at h <;> rename_i hk <;> first | (simp only [hk] at ha; done) | simp at h

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What an admitted admin request needs besides `mPre`** (C1's A2, 2026-10-28): its
`AdminReq.extraPre` (an `Authenticate`'s right to issue its token at the index `ConsistentIndex()`
returns under what it borrows from the critical section's precondition `Pre`; H5: an appending
step's cap permission at the history `hs`). -/
def apply.adminExtra (E : apply.AEnv GF) (γa : auth.AuthNames) (rq : apply.IRRModel)
    (hs : List auth.AuthState) (Pre : IProp GF) : IProp GF :=
  match apply.adminReqOf rq with
  | some ad => ad.extraPre E γa hs Pre
  | none => iprop(True)

/-- An `Authenticate`'s `adminExtra`: an index `x` that `ConsistentIndex()` reads under what it
borrows from `Pre`, and the right to its token at `x`, which is positive (`hx`; #84 part 2 authnPos A′). -/
theorem apply.adminExtra_authenticate (E : apply.AEnv GF) (γa : auth.AuthNames)
    (rq : apply.IRRModel) (hs : List auth.AuthState) (Pre : IProp GF) (am : apply.AuthenticateModel)
    (x : w64) (hk : apply.dispatchKind rq = .authenticate) (ha : rq.authenticate = some am)
    (hx : 1 ≤ uint.Z x) :
    apply.ciSplitAt E Pre x ∗ auth.tokFresh γa (auth.simpleTok am.simpleToken x) am.name ⊢
      apply.adminExtra E γa rq hs Pre := by
  iintro ⟨#H, Hf⟩
  unfold apply.adminExtra apply.adminReqOf
  simp only [hk, ha, Option.map_some, apply.AdminReq.extraPre]
  iexists x
  iframe H Hf
  ipureintro; exact hx

/-- Of a request that is none of the six (`adminReqOf rq = none`), `adminExtra` is free. -/
theorem apply.adminExtra_of_none (E : apply.AEnv GF) (γa : auth.AuthNames) (rq : apply.IRRModel)
    (hs : List auth.AuthState) (Pre : IProp GF) (h : apply.adminReqOf rq = none) :
    ⊢ apply.adminExtra E γa rq hs Pre := by
  unfold apply.adminExtra
  rw [h]
  itrivial

/-- **The admin outcome of `dispatch`'s result `ar`** (the auth plan's E2n): with `v3`, the
request's result (`AdminReq.result` at the result's response and error: the step on the latest
recorded state, the authority with its fuel after it, or the model's refusal; C1's A2: an
`Authenticate`'s token); without, the authority as it was. (T10 step 2) `k` is the admin triple's
no-lock fact, carried to `AdminReq.result`. -/
def apply.adminDone (Own : auth.AuthNames → List auth.AuthState → IProp GF) (γa : auth.AuthNames) (M : auth.AuthMode)
    (hs : List auth.AuthState)
    (rq : apply.IRRModel) (v3 : Bool) (ar : Loc) (k : Prop) : IProp GF :=
  if v3 then iprop(∃ (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (ad : apply.AdminReq)
      (resp : Loc), ⌜apply.adminReqOf rq = some ad ∧
        v.Resp' = interface.mkOk (go.GoType.PointerType ad.respTy) #resp⌝ ∗
    ar ↦□ v ∗ ad.result Own γa M hs resp v.Err' k)
  else Own γa hs

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.dispatch(r, shouldApplyV3)` on an admitted admin request in the mode `on γa`** (see the
file header): `dispatch.spec`'s precondition but for the KV floor, the store's write token, the
rest buckets and the certificates (which an admin request does not use), with `adminKindOk rq` in
place of `rqOk`, the current applier's admin triples, the authority with its fuel, a time
receipt (the admin step's cost, E2l) and `W`; (C1's A2) with `v3`, the request's `adminExtra` (an
`Authenticate`'s token right at the index `ConsistentIndex()` reads). (Strict M1, 2026-11-06: as
`dispatch.spec`, the thread's resources `kvOwnPre` with the contract at the backend's batch lock,
and the thread's token, in place of `kvOwn ∗ cPre v3 E.P E.f …`; the token and a reader token of
the backend back.) -/
abbrev apply.uberApplier.dispatch.adminSpec : Prop :=
  ∀ (AG : Prop) (E : apply.AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions) (c : apply.Chain) (a : GoInterface)
    (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (W : IProp GF) (γa : auth.AuthNames)
    (hs : List auth.AuthState) (Own : auth.AuthNames → List auth.AuthState → IProp GF) (T : List w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF) (cl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.chainRes c a info ∗
      structFieldRef uberApplier go!"applyV3" p ↦ a ∗ apply.applierSpec E Ch c a ∗
      apply.applierAdmin E c a W Own AG ∗
      apply.kvOwnPre v3 E Ch c rq log T (fun _ => True) Pre Q Post cl BLf ∗ apply.applyTok E ∗
      ⌜E.authMode = .on γa ∧ apply.adminKindOk rq ∧ apply.dispatchOk E.authOn rq ∧
        receiptBound GF ≤ 2 ^ 48 ∧ (apply.needAdminPermission rq = true → AG) ∧
        (apply.needAdminPermission rq = true → BLf = apply.noRd)⌝ ∗ ⌜c.authOn = E.authOn⌝ ∗
      Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtra E γa rq hs Pre else iprop(True)) }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"dispatch")) (Val #r)) (Val #v3))
  {{ (ar : Loc), RET #ar; apply.applyTok E ∗ apply.bkRTOf E ∗
      apply.chainResAny c a ∗ structFieldRef uberApplier go!"applyV3" p ↦ a ∗
      ∃ (o : apply.Outcome) (k : Prop), apply.kvOwn E (o.logAfter log) ∗ apply.cPost v3 Pre Post k ∗
        ⌜apply.dispatchStep c rq v3 log o⌝ ∗ apply.resTrace ar ∗
        apply.dispatchResult rq v3 log skip ar o ∗ W ∗ apply.adminDone Own γa E.authMode hs rq v3 ar k }}

/-- Dispatch needs only the selected method's one-use contract when applying
v3. Skipping v3 keeps the KV and precondition resources unchanged. (#102 item 5) Of an admitted admin request or auth
query, whose principal the auth layer holds (`info`). -/
abbrev apply.uberApplier.dispatch.callSpec : Prop :=
  ∀ (AG : Prop) (E : apply.AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions) (c : apply.Chain) (a : GoInterface)
    (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool) (log : mvcc.Log) (Pre Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (W : IProp GF) (γa : auth.AuthNames)
    (hs : List auth.AuthState) (Own : auth.AuthNames → List auth.AuthState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.chainRes c a info ∗
      structFieldRef uberApplier go!"applyV3" p ↦ a ∗ apply.applierSpec E Ch c a ∗
      apply.bkRTOf E ∗
      (if v3 then apply.adminCall E c a W Own AG (apply.adminReqOf rq) (apply.needAdminPermission rq)
          γa hs log Pre Post else iprop(apply.kvOwn E log ∗ Pre)) ∗ apply.applyTok E ∗
      ⌜E.authMode = .on γa ∧ (apply.adminKindOk rq ∨ apply.authQueryOk rq) ∧ apply.dispatchOk E.authOn rq ∧
        receiptBound GF ≤ 2 ^ 48 ∧ (apply.needAdminPermission rq = true → AG) ∧
        (apply.authQueryOk rq → info.Username' = (apply.principalOf rq).Username')⌝ ∗ ⌜c.authOn = E.authOn⌝ ∗
      Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtra E γa rq hs Pre else iprop(True)) }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"dispatch")) (Val #r)) (Val #v3))
  {{ (ar : Loc), RET #ar; apply.applyTok E ∗ apply.bkRTOf E ∗
      apply.chainResAny c a ∗ structFieldRef uberApplier go!"applyV3" p ↦ a ∗
      ∃ (o : apply.Outcome) (k : Prop), apply.kvOwn E (o.logAfter log) ∗ apply.cPost v3 Pre Post k ∗
        ⌜apply.dispatchStep c rq v3 log o⌝ ∗ apply.resTrace ar ∗
        apply.dispatchResult rq v3 log skip ar o ∗ W ∗ apply.adminDone Own γa E.authMode hs rq v3 ar k }}

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

set_option hygiene false in
/-- Persist the result struct `ar` (all stores done) and split it into its fields (read-only
from now on: the deferred metrics read `Resp` and `Err`). -/
local macro "persist_ar" : tactic => `(tactic| (
  ihave ⟨H0, %hn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  ipersist H0
  ihave #H0' := H0
  iStructNamed H0'))

set_option hygiene false in
/-- A warning's precondition (#81 F1, F5): the logger, a fresh stringer `s` of the decoded request
`ip` (`Hirr`) with its unknown fields (`Hufw`, F7), the reply's lent resources `HPw` and what the warning takes of the reply (`Hdw`). -/
local macro "warn_pre" s:ident Hs:ident : tactic => `(tactic| (
  isplitr
  · iexact HlgN
  isplitl [$Hs:ident]
  · iexists $s:ident, ip
    iframe $Hs:ident
    isplitr
    · ipureintro; exact ⟨rfl, Hipn⟩
    iexists rq
    iframe Hirr Hufw
  isplitl [HPw]
  · iexact HPw
  iexact Hdw))

set_option hygiene false in
/-- The deferred metrics with `success` (`ar.Err == nil`), lending `Pw` to the warning. -/
local macro "ok_path" Pw:term : tactic => `(tactic| (
  wp_apply (time.wp_Since _) $$ [Hmclk] as %d -
  all_goals try iexact Hmclk
  wp_apply hASO $$ []
  · ipureintro; exact ⟨by decide, by first | exact Hop | decide⟩
  wp_alloc s1 as Hs1
  wp_auto
  wp_apply (hWER _ _ _ _ _ _ $Pw) $$ [Hs1 HPw] as HPw
  · warn_pre s1 Hs1))

set_option hygiene false in
/-- The deferred metrics of a result whose reply is the nil interface (`ar` as allocated). -/
local macro "ok_path_nil" : tactic => `(tactic| (
  ihave HPw : iprop(True) $$ []
  · itrivial
  ihave #Hdw := apply.warnRespOk_nil (GF := GF) iprop(True)
  wp_apply (time.wp_Since _) $$ [Hmclk] as %d -
  all_goals try iexact Hmclk
  wp_apply hASO $$ []
  · ipureintro; exact ⟨by decide, by first | exact Hop | decide⟩
  wp_alloc s1 as Hs1
  wp_auto
  wp_apply (hWER _ _ _ _ _ _ iprop(True)) $$ [Hs1 HPw]
  · warn_pre s1 Hs1))

set_option hygiene false in
/-- The failure's warning (`WarnOfFailedRequest`), with a fresh stringer of the request. -/
local macro "wfr_step" Pw:term : tactic => `(tactic| (
  wp_alloc s2 as Hs2
  wp_auto
  wp_apply (hWFR _ _ _ _ _ $Pw) $$ [Hs2 HPw] as HPw
  · warn_pre s2 Hs2))

set_option hygiene false in
/-- The deferred metrics with `ar.Err` not nil: `errors.Is(ar.Err, ErrCompacted)`, then the
warnings (the failure's if not `success`). -/
local macro "err_path" Pw:term : tactic => `(tactic| (
  ihave #HeIu := applyErrIs_tree _ $$ HeI
  ihave ⟨%S, %M, #Htree, %HS⟩ := HeIu $$ %(GoInterface.ok ec)
  wp_apply (hIs S M _ (GoInterface.ok ec) (fun tii h => by cases h; exact Hecl.1)
    (HS.2 (fun tii h => by cases h; exact Hecl.1)))
    $$ [] as %b -
  · iframe Htree; ipureintro; exact HS.1
  wp_apply (time.wp_Since _) $$ [Hmclk] as %d -
  all_goals try iexact Hmclk
  wp_apply hASO $$ []
  · ipureintro; exact ⟨by decide, by first | exact Hop | decide⟩
  wp_alloc s1 as Hs1
  wp_auto
  wp_apply (hWER _ _ _ _ _ _ $Pw) $$ [Hs1 HPw] as HPw
  · warn_pre s1 Hs1
  cases b <;> (try wp_auto) <;> (try wfr_step $Pw)))

set_option hygiene false in
/-- The deferred metrics, whatever `ar.Err`, lending `Pw` (`HPw`, `Hdw`) to the warnings. -/
local macro "dtail" : tactic => `(tactic| (
  cases err <;> (try wp_auto) <;> first | ok_path Pw | err_path Pw))

set_option hygiene false in
/-- The postcondition for a request that leaves the KV and the chain as they are. -/
local macro "fin_same" : tactic => `(tactic| (
  (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
  iframe Hres
  iexists (GoInterface.ok ai), c, (Outcome.applied log false)
  simp only [apply.Outcome.logAfter]
  iframe Ha Hs Hkv
  isplitl [HPP]
  · simp only [apply.cPost, ↓reduceIte]; iexact HPP
  isplitr
  · ipureintro; simp [apply.kvFloorOk, apply.isFloorKind, apply.dispatchStep, apply.chainAfter, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
  isplitl []
  · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
  first | isplitl [Htrc] | isplitl []
  · iapply apply.resTrace_of $$ H0
    first | iexact Htrc | iapply apply.traceRes_null
  simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.true_or, _root_.or_true, ↓reduceIte]
  iframe %hn
  iexists _
  iframe H0
  isplitl; rotate_left
  · first | iexact HeI | iapply applyErrIs_nil
  simp only [apply.dispatchAnswer, hk]))

set_option hygiene false in
/-- The postcondition for a request whose outcome `oc` is the chain's (`Hst`). -/
local macro "fin_kv" : tactic => `(tactic| (
  (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
  iframe Hres
  iexists (GoInterface.ok ai), c, oc
  iframe Ha Hs Hkv
  isplitl [HPP]
  · simp only [apply.cPost, ↓reduceIte]; iexact HPP
  isplitr
  · ipureintro
    refine ⟨?_, Or.inl rfl, ?_⟩
    · simp only [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind,
        Bool.false_eq_true, _root_.or_self, ↓reduceIte]
      first | exact Hst.1 | exact Hst
    · first | exact fun _ _ => Hst.2 | simp [apply.kvFloorOk, apply.isFloorKind, hk]
  isplitl []
  · iintro %_; iexact Hcls
  first | isplitl [Htrc] | isplitl []
  · iapply apply.resTrace_of $$ H0
    first | iexact Htrc | iapply apply.traceRes_null
  simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
  iframe %hn
  iexists _
  iframe H0
  isplitl; rotate_left
  · first | iexact HeI | iapply applyErrIs_nil
  simp only [apply.dispatchAnswer, hk]))

set_option hygiene false in
/-- A case of the second `switch` at the join point (`R` of the `wp_join` below): `ar` (made
read-only) and `op` as computed, then the postcondition of `dispatch` at `ar`. -/
local macro "join_ar" : tactic => `(tactic| (
  wp_join_done
  persist_ar
  imodintro
  iexists _, _, _, _, _
  iframe a r ar op H0 HeI Htt Hrt
  -- (prove-etcdserver, 2026-11-20) `op` is a literal operation name: valid UTF-8, for the metrics
  isplitr
  · ipureintro; decide))


open Iris.ProofMode in
/-- **`dispatch`'s result on an admitted admin request, lent to its deferred warnings** (#81 F1): an
admin kind's reply in `dispatchAnswer` (`apply.warnLend_ans`), an `Authenticate`'s in `adminDone`
(`authnOut`, `apply.warnRespOk_authnOut`), an auth query's there too (`queryRespRo`). -/
theorem apply.warnLend_admin (hW : apply.warnLend.law (GF := GF) (hG := hG)) (E : apply.AEnv GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (γa : auth.AuthNames) (M : auth.AuthMode)
    (hs : List auth.AuthState) (rq : apply.IRRModel) (log : mvcc.Log) (skip : Bool) (ar : Loc)
    (o : apply.Outcome) (k : Prop) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result)
    (hadm : apply.adminKindOk rq ∨ apply.authQueryOk rq) :
    ar ↦□ v ∗ apply.dispatchResult rq true log skip ar o ∗ apply.adminDone Own γa M hs rq true ar k ⊢
      apply.warnLent v.Resp' iprop(apply.dispatchResult rq true log skip ar o ∗
        apply.adminDone Own γa M hs rq true ar k) := by
  by_cases ha : apply.dispatchKind rq = .authenticate
  · simp only [apply.adminDone, ↓reduceIte]
    iintro ⟨#Har, Hdr, %v', %ad, %resp', %had, #Hv', Hres⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
    subst e
    obtain ⟨hreq, hresp⟩ := had
    have hex : ∃ am : apply.AuthenticateModel, ad = .authenticate am.name am.simpleToken := by
      simp only [apply.adminReqOf, ha] at hreq
      obtain ⟨am, -, h⟩ := Option.map_eq_some_iff.mp hreq
      exact ⟨am, h.symm⟩
    obtain ⟨am, rfl⟩ := hex
    icases Hres with ⟨HO, Hout⟩
    ihave ⟨Hout, #Hd⟩ := apply.warnRespOk_authnOut hW γa _ resp' _ $$ Hout
    iexists iprop(True)
    isplitl []
    · itrivial
    isplitl []
    · rw [hresp]; iexact Hd
    iintro -
    iframe Hdr
    iexists v, (.authenticate am.name am.simpleToken), resp'
    iframe Har
    isplitr
    · ipureintro; exact ⟨hreq, hresp⟩
    simp only [apply.AdminReq.result]
    iframe HO Hout
  · rcases hadm with hadm | hq
    rotate_left
    · -- (#102 item 5) an auth query: its reply in `adminDone`
      simp only [apply.adminDone, ↓reduceIte]
      iintro ⟨#Har, Hdr, %v', %ad, %resp', %had, #Hv', Hres⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      obtain ⟨hreq, hresp⟩ := had
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hUGt, hULs, hRGt, hRLs⟩ := id hW
      have hq1 := hq.1
      have hcase : ∃ (q : auth.AuthQuery) (u : GoString), ad.respTy = apply.authQueryRespTy q ∧
          ad.result (GF := GF) Own γa M hs resp' v.Err' k =
            iprop(Own γa hs ∗ ⌜v.Err' = GoInterface.nil → resp' ≠ null⌝ ∗ apply.queryRespRo resp' v.Err' q ∗
              apply.queryOut hs u q resp' v.Err') := by
        unfold apply.authQueryOf at hq1
        unfold apply.adminReqOf at hreq
        split at hq1 <;> rename_i hk <;> (try simp only [hk] at hreq) <;>
          first
            | (obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hreq; exact ⟨_, _, rfl, rfl⟩)
            | (cases hreq; exact ⟨_, _, rfl, rfl⟩)
            | simp at hq1
      obtain ⟨q, u, hty, hres⟩ := hcase
      irevert Hres
      rw [hres]
      iintro ⟨HO, Hnn, #Hro, #Hqo⟩
      iexists iprop(True)
      isplitl []
      · itrivial
      isplitl []
      · rw [hresp, hty]
        cases q <;> simp only [apply.queryRespRo]
        · iapply apply.warnRespOk_queryRo hW.1 _ hUGt go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse.ty rfl $$ Hro
        · iapply apply.warnRespOk_queryRo hW.1 _ hULs go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse.ty rfl $$ Hro
        · iapply apply.warnRespOk_queryRo hW.1 _ hRGt go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse.ty rfl $$ Hro
        · iapply apply.warnRespOk_queryRo hW.1 _ hRLs go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse.ty rfl $$ Hro
        · iapply apply.warnRespOk_queryRo hW.1 _ hW.2.2.2.2.2.2.2.2.2.2.1 go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse.ty rfl $$ Hro
      iintro -
      iframe Hdr
      iexists v, ad, resp'
      iframe Har
      isplitr
      · ipureintro; exact ⟨hreq, hresp⟩
      rw [hres]
      iframe HO Hnn Hro Hqo
    have hnr : apply.dispatchKind rq ≠ .leaseRevoke := by
      intro h; simp [apply.adminKindOk, h] at hadm
    iintro ⟨#Har, Hdr, Had⟩
    have hna : apply.dispatchKind rq ≠ .alarm := by
      intro h; simp [apply.adminKindOk, h] at hadm
    ihave Hrv := apply.opAnsR_other E rq [] ⟨∅, ∅⟩ ar hnr hna
    icases apply.warnLend_ans (T := []) (rs := ⟨∅, ∅⟩) hW E rq log skip ar o v (apply.warnKind_of_adminKindOk rq hadm ha)
      $$ [$Har $Hrv $Hdr] with ⟨%P, HP, #Hd, Hb⟩
    iexists P
    iframe HP Hd
    iintro HP
    ihave ⟨-, Hdr⟩ := Hb $$ HP
    iframe

set_option linter.unusedVariables false in
set_option maxHeartbeats 10000000 in
/-- **`dispatch` on an admitted admin request** (see the file header). -/
theorem apply.uberApplier.dispatch.wp_proofCallAt [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG)) :
    apply.uberApplier.dispatch.callSpec (GF := GF) (hG := hG) := by
  intro AG E Ch p opts c a r rq skip v3 log Pre Post info W γa hh Own
  wp_start as ⟨#Hu, #Hw, Hres, Ha, #Hs, Hrt, Hkv, Htt, %Hok, %HcE, Hown, Hrc, Hwb, HW, Hx⟩
  imod machineClockLb_min with #Hmclk
  obtain ⟨Hmode, Hadmk, Hdok, Hrb, Hag, Hinf⟩ := Hok
  ihave #Hu' := Hu
  iunfold apply.uberIs at Hu'
  icases Hu' with ⟨%Hpn, #Hopts, #Hlg, #Has, #Hwad, %base, #Hbase, #Hbs, -⟩
  ihave #Hopts' := Hopts
  iunfold apply.backendOptsOk at Hopts'
  icases Hopts' with ⟨#HlgN, -⟩
  ihave #Hw' := Hw
  iunfold apply.irrWrapperFullIs at Hw'
  icases Hw' with ⟨%Hrn, %ip, #Hip, #Hirr, #Hufw, #Hskip, %Hutf8⟩
  -- `Hirr` the full predicate (the warnings'), `Hirr'` the applier's view of it
  ihave #Hirr' := apply.internalRaftRequestFullIs_weak _ _ $$ Hirr
  iunfold apply.internalRaftRequestIs at Hirr'
  icases Hirr' with ⟨%Hipn, #FID, ⟨%lHd, #FHd, #HHd⟩, ⟨%lRa, #FRa, #HRa⟩, ⟨%lPu, #FPu, #HPu⟩,
    ⟨%lDe, #FDe, #HDe⟩, ⟨%lTx, #FTx, #HTx⟩, ⟨%lCo, #FCo, #HCo⟩, ⟨%lLG, #FLG, #HLG⟩,
    ⟨%lLR, #FLR, #HLR⟩, ⟨%lAl, #FAl, #HAl⟩, ⟨%lLC, #FLC, #HLC⟩, #FLRC, ⟨%lLP, #FLP, #HLP⟩, ⟨%lAE, #FAE, #HAE⟩,
    ⟨%lAD, #FAD, #HAD⟩, ⟨%lAS, #FAS, #HAS⟩, ⟨%lAu, #FAu, #HAu⟩, ⟨%lUA, #FUA, #HUA⟩,
    ⟨%lUD, #FUD, #HUD⟩, ⟨%lUG, #FUG, #HUG⟩, ⟨%lUC, #FUC, #HUC⟩, ⟨%lUGR, #FUGR, #HUGR⟩,
    ⟨%lURR, #FURR, #HURR⟩, ⟨%lUL, #FUL, #HUL⟩, ⟨%lRL, #FRL, #HRL⟩, ⟨%lRA, #FRA, #HRA⟩,
    ⟨%lRD, #FRD, #HRD⟩, ⟨%lRG, #FRG, #HRG⟩, ⟨%lRGP, #FRGP, #HRGP⟩, ⟨%lRRP, #FRRP, #HRRP⟩,
    ⟨%lCV, #FCV, #HCV⟩, ⟨%lCM, #FCM, #HCM⟩, ⟨%lDI, #FDI, #HDI⟩, ⟨%lDT, #FDT, #HDT⟩⟩
  ihave %nRa := apply.optReqIs_null _ _ _ (apply.rangeIs_nn lRa) $$ HRa
  ihave %nPu := apply.optReqIs_null _ _ _ (apply.putIs_nn lPu) $$ HPu
  ihave %nDe := apply.optReqIs_null _ _ _ (apply.deleteIs_nn lDe) $$ HDe
  ihave %nTx := apply.optReqIs_txnW_null lTx rq $$ HTx
  ihave %nCo := apply.optReqIs_null _ _ _ (apply.compactionIs_nn lCo) $$ HCo
  ihave %nLG := apply.optReqIs_null _ _ _ (apply.leaseGrantIs_nn lLG) $$ HLG
  ihave %nLR := apply.optReqIs_null _ _ _ (apply.leaseRevokeIs_nn lLR) $$ HLR
  ihave %nAl := apply.optReqIs_null _ _ _ (apply.alarmRequestIs_nn lAl) $$ HAl
  ihave %nLC := apply.optReqIs_null _ _ _ (apply.leaseCheckpointIs_nn lLC) $$ HLC
  ihave %nLP := apply.optReqIs_null _ _ _ (apply.leasePrimaryIs_nn lLP) $$ HLP
  ihave %nAu := apply.optReqIs_null _ _ _ (apply.authenticateIs_nn lAu) $$ HAu
  ihave %nUG := apply.optReqIs_null _ _ _ (apply.authUserGetIs_nn lUG) $$ HUG
  ihave %nRG := apply.optReqIs_null _ _ _ (apply.authRoleGetIs_nn lRG) $$ HRG
  ihave %nCV := apply.optReqIs_null _ _ _ (apply.clusterVersionSetIs_nn lCV) $$ HCV
  ihave %nCM := apply.optReqIs_null _ _ _ (apply.memberAttrSetIs_nn lCM) $$ HCM
  ihave %nDI := apply.optReqIs_null _ _ _ (apply.downgradeInfoSetIs_nn lDI) $$ HDI
  ihave %nAE := apply.presentIs_null _ _ $$ HAE
  ihave %nAD := apply.presentIs_null _ _ $$ HAD
  ihave %nAS := apply.presentIs_null _ _ $$ HAS
  ihave %nUA := apply.optReqIs_null _ _ _ (apply.authUserAddIs_nn lUA) $$ HUA
  ihave %nUD := apply.optReqIs_null _ _ _ (apply.authUserDeleteIs_nn lUD) $$ HUD
  ihave %nUC := apply.optReqIs_null _ _ _ (apply.authUserChangePasswordIs_nn lUC) $$ HUC
  ihave %nUGR := apply.optReqIs_null _ _ _ (apply.authUserGrantRoleIs_nn lUGR) $$ HUGR
  ihave %nURR := apply.optReqIs_null _ _ _ (apply.authUserRevokeRoleIs_nn lURR) $$ HURR
  ihave %nUL := apply.presentIs_null _ _ $$ HUL
  ihave %nRL := apply.presentIs_null _ _ $$ HRL
  ihave %nRA := apply.optReqIs_null _ _ _ (apply.authRoleAddIs_nn lRA) $$ HRA
  ihave %nRD := apply.optReqIs_null _ _ _ (apply.authRoleDeleteIs_nn lRD) $$ HRD
  ihave %nRGP := apply.optReqIs_null _ _ _ (apply.authRoleGrantPermissionIs_nn lRGP) $$ HRGP
  ihave %nRRP := apply.optReqIs_null _ _ _ (apply.authRoleRevokePermissionIs_nn lRRP) $$ HRRP
  ihave %nDT := apply.presentIs_null _ _ $$ HDT
  ihave #Hsp := Hs
  iunfold apply.applierSpec at Hsp
  icases Hsp with ⟨%ai, %Hai, #Ht⟩
  subst Hai
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨#HPut, #HDel, #HRange, #HTxn, #HRev, #HGrant, #HResp, #HResp0, #HStatus, #HCluster, -⟩
  ihave #Hmp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave Hinit : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hmp
  iclear Hinit
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  ihave #Hev' := Hev
  icases Hev' with ⟨-, -, -, -, -, #HCpl, -⟩
  iunfold errVarLeaf at HCpl
  icases HCpl with ⟨%ec, #Hcomp, %Hecl, -⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Ptxn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
  wp_if_destruct
  · -- ClusterVersionSet
    have hl : lCV ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCV.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HCV
    have hk : dispatchKind rq = .clusterVersionSet := by simp [dispatchKind, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zClusterVersionSet : rq.clusterVersionSet = none := nCV.1 (by simpa using Hif)
  wp_if_destruct
  · -- ClusterMemberAttrSet
    have hl : lCM ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCM.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HCM
    have hk : dispatchKind rq = .clusterMemberAttrSet := by simp [dispatchKind, zClusterVersionSet, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zClusterMemberAttrSet : rq.clusterMemberAttrSet = none := nCM.1 (by simpa using Hif)
  wp_if_destruct
  · -- DowngradeInfoSet (#102 item 5, 2026-12-22: admitted in the mode `on`)
    have hl : lDI ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDI.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HDI
    have hk : dispatchKind rq = .downgradeInfoSet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zDowngradeInfoSet : rq.downgradeInfoSet = none := nDI.1 (by simpa using Hif)
  wp_if_destruct
  · -- DowngradeVersionTest: nothing
    have hl : lDT ≠ null := by simpa using Hif
    have hs : rq.downgradeVersionTest = true := by
      cases h : rq.downgradeVersionTest
      · exact absurd (nDT.2 h) hl
      · rfl
    have hk : dispatchKind rq = .downgradeVersionTest := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zDowngradeVersionTest : rq.downgradeVersionTest = false := nDT.1 (by simpa using Hif)
  have hpre : apply.preV3Kind (dispatchKind rq) = false :=
    apply.preV3Kind_dispatchKind rq zClusterVersionSet zClusterMemberAttrSet zDowngradeInfoSet zDowngradeVersionTest
  cases v3
  · -- not `shouldApplyV3`: nil, the authority back
    (try wp_auto)
    ok_path_nil
    iapply HΦ
    isimp only [Bool.false_eq_true, ↓reduceIte] at Hkv
    icases Hkv with ⟨Hkv, Hc⟩
    ihave Hres := apply.chainResAny_of _ _ _ $$ Hres
    iframe Htt Hrt Hres Ha HW
    iexists (Outcome.applied log false), True
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [Hc]
    · simp only [apply.cPost, Bool.false_eq_true, ↓reduceIte]; iexact Hc
    isplitr
    · ipureintro; simp [apply.dispatchStep, hpre]
    isplitl []
    · iapply apply.resTrace_null
    isplitl []
    · simp only [apply.dispatchResult, hpre, Bool.false_eq_true, or_self, ↓reduceIte]; ipureintro; trivial
    simp only [apply.adminDone, Bool.false_eq_true, ↓reduceIte]
    iexact Hown
  (try wp_auto)
  isimp only [↓reduceIte] at Hkv
  iunfold apply.adminCall at Hkv
  icases Hkv with ⟨%ai', %Hai', Hat⟩
  injection Hai' with Hai'
  subst Hai'
  irename Hres => Hm
  ihave Hx : apply.adminExtra E γa rq hh Pre $$ [Hx]
  · simp only [↓reduceIte]; iexact Hx
  -- the second `switch`: each case computes `ar` and `op` and establishes the postcondition
  -- at `ar`; the `return` and the deferred metrics, after the join, are verified once (not
  -- once per request kind)
  wp_join iprop(|==> ∃ (resp : google_golang_org.protobuf.reflect.protoreflect.ProtoMessage)
      (err : GoError) (physc : GoChan) (trace : Loc) (opS : GoString),
      a_ptr ↦ p ∗ r_ptr ↦ r ∗ ar_ptr ↦ «$r0_ptr» ∗ op_ptr ↦ opS ∗ ⌜utf8Valid opS⌝ ∗
      «$r0_ptr» ↦□ Result.mk resp err physc trace ∗ applyErrIs err ∗
      (apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.chainResAny c (GoInterface.ok ai) ∗ structFieldRef uberApplier go!"applyV3" p ↦ GoInterface.ok ai ∗
        ∃ (o : apply.Outcome) (k : Prop), apply.kvOwn E (o.logAfter log) ∗ apply.cPost true Pre Post k ∗
          ⌜apply.dispatchStep c rq true log o⌝ ∗ apply.resTrace «$r0_ptr» ∗
          apply.dispatchResult rq true log skip «$r0_ptr» o ∗ W ∗
          apply.adminDone Own γa E.authMode hh rq true «$r0_ptr» k))
    with [a r ar op «$r0» Hat Hm Hrt Htt Ha Hown Hrc Hwb HW Hx]
  · -- Range
    have hl : lRa ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRa.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRa
    have hk : dispatchKind rq = .range := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zRange : rq.range = none := nRa.1 (by simpa using Hif)
  wp_if_destruct
  · -- Put
    have hl : lPu ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nPu.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HPu
    have hk : dispatchKind rq = .put := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zPut : rq.put = none := nPu.1 (by simpa using Hif)
  wp_if_destruct
  · -- DeleteRange
    have hl : lDe ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDe.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HDe
    have hk : dispatchKind rq = .deleteRange := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zDeleteRange : rq.deleteRange = none := nDe.1 (by simpa using Hif)
  wp_if_destruct
  · -- Txn
    have hl : lTx ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nTx.2 h))
    have hk : dispatchKind rq = .txn := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zTxn : rq.txn = none := nTx.1 (by simpa using Hif)
  wp_if_destruct
  · -- Compaction: not an admin request (`adminKindOk`)
    have hl : lCo ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCo.2 h))
    have hk : dispatchKind rq = .compaction := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zCompaction : rq.compaction = none := nCo.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseGrant
    have hl : lLG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLG
    have hk : dispatchKind rq = .leaseGrant := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zLeaseGrant : rq.leaseGrant = none := nLG.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseRevoke
    have hl : lLR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLR.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLR
    have hk : dispatchKind rq = .leaseRevoke := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zLeaseRevoke : rq.leaseRevoke = none := nLR.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeasePrimary (lease timing S5: not admitted, `rqOk`)
    have hl : lLP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLP.2 h))
    have hk : dispatchKind rq = .leasePrimary := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zLeasePrimary : rq.leasePrimary = none := nLP.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseCheckpoint
    have hl : lLC ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLC.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLC
    have hk : dispatchKind rq = .leaseCheckpoint := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zLeaseCheckpoint : rq.leaseCheckpoint = none := nLC.1 (by simpa using Hif)
  wp_if_destruct
  · -- Alarm: not admitted (`rqOk`; D22, 2026-10-23: its writer takes `AEnv.RW`)
    have hl : lAl ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nAl.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HAl
    have hk : dispatchKind rq = .alarm := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, hs]
    exact absurd Hadmk (by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, hk])
  have zAlarm : rq.alarm = none := nAl.1 (by simpa using Hif)
  wp_if_destruct
  · -- Authenticate (C1's A2: admitted in the mode `on`, at the right to its token)
    have hl : lAu ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nAu.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HAu
    have hk : dispatchKind rq = .authenticate := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, hs]
    have hnm : (apply.AdminReq.authenticate x.name x.simpleToken).nameOk := by
      have h := Hadmk.resolve_right (by simp [apply.authQueryOk, apply.authQueryOf, hk]); unfold apply.adminKindOk at h; rw [hk] at h; exact h.2 x hs
    ihave Hx : (apply.AdminReq.authenticate x.name x.simpleToken).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.authenticate x.name x.simpleToken) %lAu %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, trivial, trivial, by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      iexists x
      iframe HR
      ipureintro; exact ⟨rfl, rfl⟩
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.authenticate x.name x.simpleToken), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iexact Hdone
  have zAuthenticate : rq.authenticate = none := nAu.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthEnable (the auth plan's E2n: admitted in the mode `on`)
    have hl : lAE ≠ null := by simpa using Hif
    have hs : rq.authEnable = true := by
      cases h : rq.authEnable
      · exact absurd (nAE.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authEnable := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, hs]
    have hnm : apply.AdminReq.authEnable.nameOk := trivial
    ihave Hx : (apply.AdminReq.authEnable).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs] at *
      iexact Hx
    wp_apply Hat $$ %apply.AdminReq.authEnable %(null : Loc) %info [] [Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleAddReqIs)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨%en, Hv, Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, apply.AdminReq.authEnable, resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk], rfl⟩
    iunfold apply.AdminReq.result
    iexists en
    iframe Hv
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthEnable : rq.authEnable = false := nAE.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthDisable (nomode D3, 2026-11-28: admitted in the mode `on`)
    have hl : lAD ≠ null := by simpa using Hif
    have hs : rq.authDisable = true := by
      cases h : rq.authDisable
      · exact absurd (nAD.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authDisable := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, hs]
    have hnm : (apply.AdminReq.authDisable).nameOk := by
      trivial
    ihave Hx : (apply.AdminReq.authDisable).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.authDisable) %(null : Loc) %info [] [Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iframe HR HS)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨%en, Hv, Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.authDisable), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk], rfl⟩
    iunfold apply.AdminReq.result
    iexists en
    iframe Hv
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthDisable : rq.authDisable = false := nAD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthStatus (#102 item 5: admitted in the mode `on`)
    have hl : lAS ≠ null := by simpa using Hif
    have hs : rq.authStatus = true := by
      cases h : rq.authStatus
      · exact absurd (nAS.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authStatus := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, hs]
    have hqk : apply.authQueryOk rq := Hadmk.resolve_left (by simp [apply.adminKindOk, hk])
    ihave Hx : apply.AdminReq.authStatus.extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk] at *
      iexact Hx
    wp_apply Hat $$ %apply.AdminReq.authStatus %lAS %info [] [Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, trivial, trivial, trivial, by simp [apply.adminReqOf, hk], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleGetReqIs)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, #Hqr, #Hqo⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, apply.AdminReq.authStatus, resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk], rfl⟩
    simp only [apply.AdminReq.result]
    iframe Hdone Hqr Hqo
    ipureintro; exact Hrn
  have zAuthStatus : rq.authStatus = false := nAS.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserAdd (the auth plan's E2n: admitted in the mode `on`)
    have hl : lUA ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUA.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUA
    have hk : dispatchKind rq = .authUserAdd := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, hs]
    have hns : (apply.AdminReq.userAdd x.name x.noPassword).nameOk ∧ x.pwSure := by
      have h := Hadmk.resolve_right (by simp [apply.authQueryOk, apply.authQueryOf, hk]); simp only [apply.adminKindOk, hk] at h
      exact h x hs
    have hnm := hns.1
    ihave #HS := apply.authUserAddIs_sure _ _ hns.2 $$ HR
    ihave #HR := apply.authUserAddIs_req _ _ $$ HR
    ihave Hx : (apply.AdminReq.userAdd x.name x.noPassword).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.userAdd x.name x.noPassword) %lUA %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iframe HR HS)
      (try iunfold auth.roleAddReqIs)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.userAdd x.name x.noPassword), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthUserAdd : rq.authUserAdd = none := nUA.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserDelete (nomode D3, 2026-11-28: admitted in the mode `on`)
    have hl : lUD ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUD.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUD
    have hk : dispatchKind rq = .authUserDelete := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, hs]
    have hnm : (apply.AdminReq.userDelete x).nameOk := by
      trivial
    iunfold apply.authUserDeleteIs at HR
    ihave Hx : (apply.AdminReq.userDelete x).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.userDelete x) %lUD %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iframe HR HS)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨%en, Hv, Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.userDelete x), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    iexists en
    iframe Hv
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthUserDelete : rq.authUserDelete = none := nUD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserChangePassword (nomode D3, 2026-11-28: admitted in the mode `on`)
    have hl : lUC ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUC.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUC
    have hk : dispatchKind rq = .authUserChangePassword := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, hs]
    have hnm : (apply.AdminReq.userChangePassword x.name x.password x.hashed).nameOk := trivial
    ihave #HR := apply.authUserChangePasswordIs_req _ _ $$ HR
    ihave Hx : (apply.AdminReq.userChangePassword x.name x.password x.hashed).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.userChangePassword x.name x.password x.hashed) %lUC %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iframe HR HS)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.userChangePassword x.name x.password x.hashed), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthUserChangePassword : rq.authUserChangePassword = none := nUC.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserGrantRole (the auth plan's E2n: admitted in the mode `on`)
    have hl : lUGR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUGR.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUGR
    have hk : dispatchKind rq = .authUserGrantRole := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, hs]
    have hnm : (apply.AdminReq.userGrantRole x.1 x.2).nameOk := Hutf8 x hs
    iunfold apply.authUserGrantRoleIs at HR
    ihave Hx : (apply.AdminReq.userGrantRole x.1 x.2).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.userGrantRole x.1 x.2) %lUGR %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleAddReqIs)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.userGrantRole x.1 x.2), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthUserGrantRole : rq.authUserGrantRole = none := nUGR.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserGet (#102 item 5, 2026-12-22: admitted in the mode `on`)
    have hl : lUG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUG
    have hk : dispatchKind rq = .authUserGet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, hs]
    have hqk : apply.authQueryOk rq := Hadmk.resolve_left (by simp [apply.adminKindOk, hk])
    iunfold apply.authUserGetIs at HR
    ihave Hx : (apply.AdminReq.userGet (apply.principalOf rq).Username' x).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.userGet (apply.principalOf rq).Username' x) %lUG %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, trivial, trivial, trivial, by simp [apply.adminReqOf, hk, hs], Hinf hqk⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.userGetReqIs)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, #Hqr, #Hqo⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.userGet (apply.principalOf rq).Username' x), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    simp only [apply.AdminReq.result]
    iframe Hdone Hqr Hqo
    ipureintro; exact Hrn
  have zAuthUserGet : rq.authUserGet = none := nUG.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserRevokeRole (nomode D3, 2026-11-28: admitted in the mode `on`)
    have hl : lURR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nURR.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HURR
    have hk : dispatchKind rq = .authUserRevokeRole := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, hs]
    have hnm : (apply.AdminReq.userRevokeRole x.1 x.2).nameOk := trivial
    iunfold apply.authUserRevokeRoleIs at HR
    ihave Hx : (apply.AdminReq.userRevokeRole x.1 x.2).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.userRevokeRole x.1 x.2) %lURR %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iframe HR HS)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨%en, Hv, Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.userRevokeRole x.1 x.2), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    iexists en
    iframe Hv
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthUserRevokeRole : rq.authUserRevokeRole = none := nURR.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleAdd (the auth plan's E2n: admitted in the mode `on`)
    have hl : lRA ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRA.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRA
    have hk : dispatchKind rq = .authRoleAdd := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, hs]
    have hnm : (apply.AdminReq.roleAdd x).nameOk := by
      have h := Hadmk.resolve_right (by simp [apply.authQueryOk, apply.authQueryOf, hk]); simp only [apply.adminKindOk, hk] at h
      first | exact h x hs | exact h x.1 x.2 hs
    iunfold apply.authRoleAddIs at HR
    ihave Hx : (apply.AdminReq.roleAdd x).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.roleAdd x) %lRA %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleAddReqIs)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.roleAdd x), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthRoleAdd : rq.authRoleAdd = none := nRA.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleGrantPermission (the auth plan's E2n: admitted in the mode `on`)
    have hl : lRGP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRGP.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRGP
    have hk : dispatchKind rq = .authRoleGrantPermission := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, hs]
    have hnm : (apply.AdminReq.roleGrantPermission x.1 x.2).nameOk := trivial
    iunfold apply.authRoleGrantPermissionIs at HR
    ihave Hx : (apply.AdminReq.roleGrantPermission x.1 x.2).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.roleGrantPermission x.1 x.2) %lRGP %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleAddReqIs)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.roleGrantPermission x.1 x.2), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthRoleGrantPermission : rq.authRoleGrantPermission = none := nRGP.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleGet (#102 item 5, 2026-12-22: admitted in the mode `on`)
    have hl : lRG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRG
    have hk : dispatchKind rq = .authRoleGet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, hs]
    have hqk : apply.authQueryOk rq := Hadmk.resolve_left (by simp [apply.adminKindOk, hk])
    iunfold apply.authRoleGetIs at HR
    ihave Hx : (apply.AdminReq.roleGet (apply.principalOf rq).Username' x).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.roleGet (apply.principalOf rq).Username' x) %lRG %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, trivial, trivial, trivial, by simp [apply.adminReqOf, hk, hs], Hinf hqk⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleGetReqIs)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, #Hqr, #Hqo⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.roleGet (apply.principalOf rq).Username' x), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    simp only [apply.AdminReq.result]
    iframe Hdone Hqr Hqo
    ipureintro; exact Hrn
  have zAuthRoleGet : rq.authRoleGet = none := nRG.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleRevokePermission (nomode D3, 2026-11-28: admitted in the mode `on`)
    have hl : lRRP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRRP.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRRP
    have hk : dispatchKind rq = .authRoleRevokePermission := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, hs]
    have hnm : (apply.AdminReq.roleRevokePermission x.1 x.2.1 x.2.2).nameOk := trivial
    iunfold apply.authRoleRevokePermissionIs at HR
    ihave Hx : (apply.AdminReq.roleRevokePermission x.1 x.2.1 x.2.2).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.roleRevokePermission x.1 x.2.1 x.2.2) %lRRP %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iframe HR HS)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.roleRevokePermission x.1 x.2.1 x.2.2), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthRoleRevokePermission : rq.authRoleRevokePermission = none := nRRP.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleDelete (nomode D3, 2026-11-28: admitted in the mode `on`)
    have hl : lRD ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRD.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRD
    have hk : dispatchKind rq = .authRoleDelete := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, hs]
    have hnm : (apply.AdminReq.roleDelete x).nameOk := by
      trivial
    iunfold apply.authRoleDeleteIs at HR
    ihave Hx : (apply.AdminReq.roleDelete x).extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk, hs, Option.map_some] at *
      iexact Hx
    wp_apply Hat $$ %(apply.AdminReq.roleDelete x) %lRD %info [] [HR Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, hnm, Hag (by simp [apply.needAdminPermission, hs]),
        by simp [apply.AdminReq.gate, apply.needAdminPermission, hs], by simp [apply.adminReqOf, hk, hs], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iframe HR HS)
      (try iexact HR)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨%en, Hv, Hdone, %Hrn, %Hk⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, (apply.AdminReq.roleDelete x), resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk, hs], rfl⟩
    iunfold apply.AdminReq.result
    iexists en
    iframe Hv
    isplitl [Hdone]
    · iexact Hdone
    ipureintro; exact ⟨Hrn, Hk⟩
  have zAuthRoleDelete : rq.authRoleDelete = none := nRD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserList (#102 item 5, 2026-12-22: admitted in the mode `on`)
    have hl : lUL ≠ null := by simpa using Hif
    have hs : rq.authUserList = true := by
      cases h : rq.authUserList
      · exact absurd (nUL.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authUserList := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, hs]
    have hqk : apply.authQueryOk rq := Hadmk.resolve_left (by simp [apply.adminKindOk, hk])
    ihave Hx : apply.AdminReq.userList.extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk] at *
      iexact Hx
    wp_apply Hat $$ %apply.AdminReq.userList %lUL %info [] [Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, trivial, trivial, trivial, by simp [apply.adminReqOf, hk], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleGetReqIs)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, #Hqr, #Hqo⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, apply.AdminReq.userList, resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk], rfl⟩
    simp only [apply.AdminReq.result]
    iframe Hdone Hqr Hqo
    ipureintro; exact Hrn
  have zAuthUserList : rq.authUserList = false := nUL.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleList (#102 item 5, 2026-12-22: admitted in the mode `on`)
    have hl : lRL ≠ null := by simpa using Hif
    have hs : rq.authRoleList = true := by
      cases h : rq.authRoleList
      · exact absurd (nRL.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authRoleList := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, zAuthUserList, hs]
    have hqk : apply.authQueryOk rq := Hadmk.resolve_left (by simp [apply.adminKindOk, hk])
    ihave Hx : apply.AdminReq.roleList.extraPre E γa hh Pre $$ [Hx]
    · iunfold apply.adminExtra at Hx
      simp only [apply.adminReqOf, hk] at *
      iexact Hx
    wp_apply Hat $$ %apply.AdminReq.roleList %lRL %info [] [Hown Hrc Hwb HW Htt Hm Hx] as %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, Hdone⟩
    · ipureintro; exact ⟨Hmode, Hrb, trivial, trivial, trivial, by simp [apply.adminReqOf, hk], trivial⟩
    · iunfold apply.AdminReq.reqIs
      iframe
      (try dsimp only)
      (try iunfold auth.roleGetReqIs)
      (try itrivial)
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iunfold apply.AdminReq.result at Hdone
    icases Hdone with ⟨Hdone, %Hrn, #Hqr, #Hqo⟩
    join_ar
    iframe Hres Ha HW
    iexists (Outcome.applied log false), k
    simp only [apply.Outcome.logAfter]
    iframe Hkv
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]; iexact HPP
    isplitr
    · ipureintro; simp [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    isplitl []
    · simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      first | itrivial | (iexists _; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩)
    simp only [apply.adminDone, ↓reduceIte]
    iexists _, apply.AdminReq.roleList, resp
    iframe H0
    isplitr
    · ipureintro; exact ⟨by simp [apply.adminReqOf, hk], rfl⟩
    simp only [apply.AdminReq.result]
    iframe Hdone Hqr Hqo
    ipureintro; exact Hrn
  have zAuthRoleList : rq.authRoleList = false := nRL.1 (by simpa using Hif)
  -- `default`: `lg.Panic`: no field set, ruled out by the premise `dispatchOk`
  exfalso
  exact Hdok.1 (by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, zAuthUserList, zAuthRoleList])
  -- after the join: `return ar` and the deferred metrics
  iintro Hj
  imod Hj with ⟨%resp, %err, %physc, %trace, %opS, a, r, ar, op, %Hop, #H0, #HeI, Hpost⟩
  -- (#81 F1) the reply lent to the warnings (`apply.warnLend_admin`), and back
  icases Hpost with ⟨Hq1, Hq2, Hq3, Hq4, %o, %k, Hq5, Hq6, Hq7, Hq8, Hdr, Hq9, Had⟩
  icases apply.warnLend_admin hWL E Own γa E.authMode hh rq log skip «$r0_ptr» o k _ Hadmk
      $$ [$H0 $Hdr $Had] with ⟨%Pw, HPw, #Hdw, Hbw⟩
  ihave #H0' := H0
  iStructNamed H0'
  dtail
  all_goals
    ihave ⟨Hdr, Had⟩ := Hbw $$ HPw
    iapply HΦ
    iframe Hq1 Hq2 Hq3 Hq4
    iexists o, k
    iframe


/-- Feed the ordinary applier triples through the same dispatcher. -/
theorem apply.uberApplier.dispatch.wp_admin [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG)) :
    apply.uberApplier.dispatch.adminSpec (GF := GF) (hG := hG) := by
  intro AG E Ch p opts c a r rq skip v3 log Pre Q Post info W γa hh Own T BLf cl
  iintro %Φ ⟨Hpkg, Hu, Hw, Hres, Ha, Hs, Hadm, Hkv, Htt, %Hok, HcE, Hown, Hrc, Hwb, HW, Hx⟩ HΦ
  obtain ⟨Hmode, Hadmk, Hdok, Hrb, Hag, Hbl⟩ := Hok
  iapply (apply.uberApplier.dispatch.wp_proofCallAt hIs hASO hWER hWFR hWL
    AG E Ch p opts c a r rq skip v3 log Pre Post info W γa hh Own) $$ %Φ
    [$Hpkg $Hu $Hw $Ha $Hs $Htt $HcE $Hown $Hrc $Hwb $HW $Hx Hres Hkv Hadm] HΦ
  have hpure := And.intro Hmode (And.intro (Or.inl Hadmk : apply.adminKindOk rq ∨ apply.authQueryOk rq) (And.intro Hdok (And.intro Hrb (And.intro Hag
    (fun h : apply.authQueryOk rq => absurd Hadmk (apply.not_adminKindOk_of_query rq h) : apply.authQueryOk rq → info.Username' = (apply.principalOf rq).Username')))))
  iframe %hpure
  cases v3
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases apply.kvOwnPre_kvOwn false E _ _ _ log _ Pre Q Post $$ Hkv with ⟨Hkv, Hrt, Hc⟩
    iframe
  · simp only [↓reduceIte]
    icases apply.kvOwnPre_mPre E Ch c a info rq log T Pre Q Post
      (apply.closeOk_admin _ _ _ _ _ Hadmk)
      (fun hk => by unfold apply.adminKindOk at Hadmk; rw [hk] at Hadmk; exact Hadmk)
      (fun hk => by unfold apply.adminKindOk at Hadmk; rw [hk] at Hadmk; exact Hadmk)
      $$ [Hkv Hres] with ⟨Hm, Hrt⟩
    · iframe
    icases apply.mPre_split_chain E c a info log Pre Q Post $$ Hm with ⟨Hm, Hres⟩
    iframe Hrt Hres
    iunfold apply.applierAdmin at Hadm
    icases Hadm with ⟨%ai, %Hai, #Hat⟩
    iunfold apply.adminCall
    iexists ai
    isplitr
    · ipureintro; exact Hai
    iintro %ar %r' %info' %h
    obtain ⟨hm, hb, hn, hg, hneed, hsel, -⟩ := h
    have hst := apply.adminReqOf_isStep rq Hadmk ar hsel
    have hbok : ar.blOk BLf := by
      cases ar <;> first | exact absurd hst id | exact trivial | exact apply.AdminReq.blOk_of_noRd _ (Hbl hneed)
    iunfold apply.adminTriples at Hat
    iintro %Ψ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hchain, Hx⟩ HΨ
    iapply Hat $$ %ar %r' %γa %hh %log %Pre %Q %Post %info' %BLf %(And.intro hm (And.intro hb (And.intro hn (And.intro hg (And.intro hbok hst)))))
      %Ψ [$Hr $Ho $Hrc $Hwb $HW $Htt $Hx Hchain Hm] HΨ
    iapply apply.mPre_of_rest
    iframe

end proof

end EtcdGrove
end Perennial
