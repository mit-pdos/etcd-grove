/-
**A stream handler's weak context** (k8s 7f-4, T-f; `notes/k8s-7f4-draft.md` §2,
`notes/k8s-7f4-freeze.md` §2). Lean-first.

etcd's `newStreamInterceptor`, when the client requires a leader, hands the handler a
`*serverStreamWithCtx` whose `Context()` is a `*cancellableContext`: its `Err()` returns
`rpctypes.ErrGRPCNoLeader` once etcd's leader monitor cancels it, which is not a context error, so
the context is not an `isContext`. `srvCtxWeak c s` is what the handlers, and the trust-boundary
specs they pass the context to (`Tracer.Start`, `waitLeader`, `RenewHTTP`), take of it: `isContext`
with its two `Err` clauses weakened (`Err()` returns nil or some error at any time; once `Done` is
closed, a non-nil error that is a context error or etcd's no-leader error, `noLeaderErr`), its other
clauses (`Deadline`, `Done`, `Value(&cancelCtxKey)`, the parent-cancel facts) as `isContext`'s, which
the wrapper's promoted methods answer as its embedded `WithCancel` child does.
-/
module

public import Perennial.Proof.context
public import Perennial.Proof.context.Results
public import GeneratedProof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes
public import Proof.go_etcd_io.etcd.server.v3.auth.CtxDone
public import Proof.context.MadeCancelCtx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **The thread-token level a weak context's `Err()` is paid with** (k8s 7f-4, Freeze addendum
"T-f': Err pays a level token"; decided by etcd-grove-81, 2026-11-12): level 4. etcd's wrapper's
`Err` takes `c.lock.RLock()`, whose reader slot (Perennial's `ownRWMutex`, `2^30 - 1` per lock, the
bound of Go's reader counter) comes from a thread pool at this level (`init_RWMutex_threadPoolL`):
the caller lends `levelTok 4` for the call and gets it back. Level 4 is reserved for it: grpc's run
splits its thread token without the top level (`threadTokBelowTop`, F4) into levels 0-4 and the rest
(`threadTokBelowTop_levels01234`, `InvGrpcRun.lean`: 0 the handler's own, used by the lessor's and
leases' pools, `lessorLvl = leaseLvl = 0`; 1 `raftPoolN`; 2 the revoke pools; 3 `srvRunN`), and no
pool of the repository is at a level above 3. -/
abbrev v3rpc.ctxErrLvl : Nat := 4

/-- **etcd's no-leader error** (persistent): the value of `rpctypes.ErrGRPCNoLeader` (a status
error, `status.Error(codes.Unavailable, "etcdserver: no leader")`). -/
def noLeaderErr (err : GoInterface) : IProp GF :=
  iprop(∃ e : GoInterfaceOk,
    globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoLeader ↦□ GoInterface.ok e ∗
    ⌜err = GoInterface.ok e⌝)

instance noLeaderErr_persistent (err : GoInterface) : Persistent (noLeaderErr (GF := GF) err) := by
  unfold noLeaderErr; infer_instance

/-- **The errors of a context whose causes are its errors** (`CtxErrs`): `Canceled` and
`DeadlineExceeded`, stored as the error and as the cause: a context made by `WithCancel`, `WithTimeout`,
`WithDeadline` and `WithValue` over `Background()`, never by a cause variant. grpc's run context
(`grpcRunCtx`). -/
def v3rpc.ctxErrs : _root_.Perennial.context.CtxErrs GF where
  err e := context.isCtxErr e
  cause e := context.isCtxErr e
  err_persistent _ := inferInstance
  cause_persistent _ := inferInstance

/-- **The errors a context of etcd's server may store** (`CtxErrs`): `Canceled`, `DeadlineExceeded` or
etcd's no-leader error (`rpctypes.ErrGRPCNoLeader`, which a child made over the require-leader wrapper
once that is done gets from the wrapper's `Err()`); the cause is one of the first two (`propagateCancel`
stores `Cause(parent)`, which for the done wrapper is its embedded `*cancelCtx`'s cause). -/
def v3rpc.srvErrs : _root_.Perennial.context.CtxErrs GF where
  err e := iprop(context.isCtxErr e ∨ noLeaderErr e)
  cause e := context.isCtxErr e
  err_persistent _ := inferInstance
  cause_persistent _ := inferInstance

theorem v3rpc.ctxErrs_sub_std :
    ⊢ _root_.Perennial.context.CtxErrs.sub (v3rpc.ctxErrs (GF := GF))
      (_root_.Perennial.context.CtxErrs.std (fun _ => True)) := by
  unfold _root_.Perennial.context.CtxErrs.sub
  simp only [_root_.Perennial.context.CtxErrs.std_err, _root_.Perennial.context.CtxErrs.std_cause,
    v3rpc.ctxErrs]
  isplitl []
  · iintro !> %e #H
    isplitl []
    · iexact H
    · ipureintro; trivial
  · iintro !> %e -; itrivial

theorem v3rpc.ctxErrs_sub_srv :
    ⊢ _root_.Perennial.context.CtxErrs.sub (v3rpc.ctxErrs (GF := GF)) v3rpc.srvErrs := by
  unfold _root_.Perennial.context.CtxErrs.sub
  simp only [v3rpc.ctxErrs, v3rpc.srvErrs]
  isplitl []
  · iintro !> %e #H; ileft; iexact H
  · iintro !> %e #H; iexact H

theorem v3rpc.ctxErrs_hasCanceled :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      _root_.Perennial.context.CtxErrs.hasCanceled (v3rpc.ctxErrs (GF := GF)) := by
  iintro #Hpkg
  unfold _root_.Perennial.context.CtxErrs.hasCanceled
  simp only [v3rpc.ctxErrs]
  iintro !> %e #He
  ihave #H := _root_.Perennial.context.isCtxErr_of_Canceled e $$ Hpkg He
  iframe #

theorem v3rpc.srvErrs_hasCanceled :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      _root_.Perennial.context.CtxErrs.hasCanceled (v3rpc.srvErrs (GF := GF)) := by
  iintro #Hpkg
  unfold _root_.Perennial.context.CtxErrs.hasCanceled
  simp only [v3rpc.srvErrs]
  iintro !> %e #He
  ihave #H := _root_.Perennial.context.isCtxErr_of_Canceled e $$ Hpkg He
  isplitl []
  · ileft; iexact H
  · iexact H

theorem v3rpc.srvErrs_hasDeadline :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      _root_.Perennial.context.CtxErrs.hasDeadline (v3rpc.srvErrs (GF := GF)) GoInterface.nil := by
  iintro #Hpkg
  unfold _root_.Perennial.context.CtxErrs.hasDeadline
  simp only [v3rpc.srvErrs, _root_.Perennial.context.causeOf]
  iintro !> %e #He
  ihave #H := _root_.Perennial.context.isCtxErr_of_DeadlineExceeded e $$ Hpkg He
  isplitl []
  · ileft; iexact H
  · iexact H

/-- **`c` is a context whose errors and causes are context errors** (persistent): Perennial's
`isContextX` at `v3rpc.ctxErrs`, for some description. What grpc's run context is (`grpcRunCtx`). -/
def v3rpc.ctxStdCause (c : GoInterfaceOk) : IProp GF :=
  iprop(∃ s : context.ContextDesc (IProp GF), _root_.Perennial.context.isContextX v3rpc.ctxErrs c s)

instance v3rpc.ctxStdCause_persistent (c : GoInterfaceOk) :
    Persistent (v3rpc.ctxStdCause (GF := GF) c) := by
  unfold v3rpc.ctxStdCause; infer_instance

/-- **The errors of the context `c` are context errors or etcd's no-leader error, and its causes context
errors** (persistent; k8s 7f-4, Addendum T-k; an opaque until 2026-12-28): `c` may be a parent with the
errors `v3rpc.srvErrs` (Perennial's `isParentX`: its innermost `*cancelCtx`, which `parentCancelCtx(c)`
and `Cause(c)` find, stores no others), and its `Err()` returns, at any time, `nil` or one of them
(`errSpecX`), the caller lending `levelTok v3rpc.ctxErrLvl`. So every call of `context.Cause(c)` returns
`nil`, a context error or etcd's no-leader error (`_root_.Perennial.context.wp_CauseX`; the last only
while etcd's wrapper has its reason but is not cancelled yet), and so does every cause a context made over
`c` with a nil cause stores (`wp_WithCancelX`, `wp_WithTimeoutX`).

What it excludes: a context made by `WithCancelCause`, `WithDeadlineCause` or `WithTimeoutCause` with
another cause, or a context of the program's own whose `Err()` returns another error: `net/http`'s
transport returns `context.Cause` of its child of the request's context (go1.27.3
`net/http/transport.go:675, 698`), so over such a context `RenewHTTP` returned an error whose `Is` method
panics (`notes/renewhttp-cause-refuted.md`, `TestRenewHTTPCausePanics`,
`TestLeaseTimeToLiveFollowerCausePanics`).

Given by: `v3rpc.ctxCauseOk_of_ctxX` (a context with such errors: grpc's run context, a `WithTimeout`
child), `v3rpc.ctxCauseOk_cc` (etcd's `*cancellableContext`), and `traceutil.Tracer.Start.spec`'s post (a
`WithValue` link over `c`, or `c`). Taken by `leasehttp.RenewHTTP.spec` and
`EtcdServer.leaseTimeToLive.spec`. -/
def v3rpc.ctxCauseOk (c : GoInterfaceOk) : IProp GF :=
  iprop(∃ s : context.ContextDesc (IProp GF),
    _root_.Perennial.context.isParentX v3rpc.srvErrs (levelTok v3rpc.ctxErrLvl) c s ∗
    _root_.Perennial.context.errSpecX v3rpc.srvErrs (levelTok v3rpc.ctxErrLvl) c)

instance v3rpc.ctxCauseOk_persistent (c : GoInterfaceOk) :
    Persistent (v3rpc.ctxCauseOk (GF := GF) c) := by
  unfold v3rpc.ctxCauseOk; infer_instance

theorem v3rpc.ctxCauseOk_of_ctxX (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    _root_.Perennial.context.isContextX v3rpc.srvErrs c s ⊢ v3rpc.ctxCauseOk (GF := GF) c := by
  iintro #H
  unfold v3rpc.ctxCauseOk
  iexists s
  isplitl []
  · iapply _root_.Perennial.context.isContextX_isParentX $$ H
  · iapply _root_.Perennial.context.isContextX_errSpecX $$ H

theorem v3rpc.ctxCauseOk_of_std (c : GoInterfaceOk) :
    v3rpc.ctxStdCause c ⊢ v3rpc.ctxCauseOk (GF := GF) c := by
  unfold v3rpc.ctxStdCause
  iintro ⟨%s, #H⟩
  iapply v3rpc.ctxCauseOk_of_ctxX c { s with PDone := s.PDone }
  iapply _root_.Perennial.context.isContextX_mono $$ [] [] H
  · iapply v3rpc.ctxErrs_sub_srv
  · iintro !> H; iexact H

/-- **A stream handler's context** `c` described by `s` (persistent; k8s 7f-4, T-f): `isContext c s`
(`Perennial/Proof/context/Base.lean`, `isContextDef`) with its `Err()` clauses weakened:
* `"#HErr"`: `Err()` returns some error, nil or not, at any time (the Err-before-Done window:
  `issues/etcd-stream-interceptor-err-before-done.md`), the caller lending a level token
  (`levelTok v3rpc.ctxErrLvl`, returned: the wrapper's `Err` read-locks an `RWMutex`, whose reader
  slot a live thread pays for; Freeze addendum T-f');
* `"#HErrDone"`: once `Done` is closed (`ContextClosed s.Done_gn`), a non-nil error that is
  `Canceled`'s or `DeadlineExceeded`'s value (`isCtxErr`) or etcd's no-leader error
  (`noLeaderErr`), with the same level token lent and returned;
* the other clauses as `isContext`'s: `Deadline()` returns the descriptor's deadline (some time and `false` if there is none), `Done()` the
  context's Done channel (`isContextDone`), `Value(&cancelCtxKey)` nothing or a valid `*cancelCtx`,
  the Done channel fresh (`"#HDoneFresh"`), `parentCancelCtx(c)` a valid `*cancelCtx`
  (`"#HParentCC"`), and `context`'s `isClosedchanInit`. -/
def srvCtxWeak (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(
  "#HDeadline" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ t : _root_.Perennial.time.Time, ⌜_root_.Perennial.context.deadlineTime s.Deadline t⌝ -∗
          Φ (PairV #t #(match s.Deadline with | none => false | some _ => true))) -∗
      WP (App (Val #(methods c.ty go!"Deadline" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDone" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ (ch : GoChan) (γch : ChanNames), context.isContextDone s ch γch -∗ Φ #ch) -∗
      WP (App (Val #(methods c.ty go!"Done" c.v)) (Val #())) {{ Φ }}) ∗
  "#HErr" ∷
    □ (∀ Φ : val → IProp GF, levelTok v3rpc.ctxErrLvl -∗
      ▷ (∀ err : GoInterface, levelTok v3rpc.ctxErrLvl -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
  "#HValue" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ v : GoInterface, context.isCancelCtxAny v -∗ Φ #v) -∗
      WP (App (Val #(methods c.ty go!"Value" c.v)) (Val #context.cancelCtxKeyAny)) {{ Φ }}) ∗
  "#HErrDone" ∷
    □ (∀ Φ : val → IProp GF, context.ContextClosed s.Done_gn -∗ levelTok v3rpc.ctxErrLvl -∗
      ▷ (∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ (context.isCtxErr err ∨ noLeaderErr err) -∗
        levelTok v3rpc.ctxErrLvl -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDoneFresh" ∷
    □ (∀ ch : GoChan, dghostVar s.Done_gn.doneGn .discard (some ch) ={⊤}=∗
      context.doneFreshT s.Done_gn ch) ∗
  "#HParentCC" ∷ (⌜c.ty ≠ _root_.Perennial.context.stopCtx.ty⌝ ∗
    □ (∀ (ch cch : GoChan) (Φ : val → IProp GF),
      dghostVar s.Done_gn.doneGn .discard (some ch) -∗
      globalAddr _root_.Perennial.context.closedchan ↦□ cch -∗ ⌜ch ≠ cch⌝ -∗
      ▷ (∀ p : Loc, context.isCancelCtx p -∗ Φ (PairV #p #true)) -∗
      WP (App (Val (@! _root_.Perennial.context.parentCancelCtx)) (Val #(interface.ok c))) {{ Φ }})) ∗
  "#HClosedchan" ∷ context.isClosedchanInit)

instance srvCtxWeak_persistent (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    Persistent (srvCtxWeak c s) := by
  unfold srvCtxWeak; infer_instance

/-- **A context whose `Done()` callers may take its `Err()`, and that `context` may use as a parent**
(persistent; k8s 7f-4, Addendum T-j; T-h2 with T-h5's option (A), decided by etcd-grove-81): what
`waitLeader` and `RenewHTTP` take of their context (`srvCtxWeak` and the child
`v3rpc.wp_WithTimeout_srv` makes both are one: `ctxDoneErr_of_srvCtxWeak`, `ctxDoneErr_of_child`).
`srvCtxWeak` with the two clauses that name Perennial's `isCancelCtx` stated over
`context.madeCancelCtx` instead (a `*cancelCtx` `context` made, of whatever stored error, where
`isCancelCtx`'s invariant has a context error, false of a child made over a done wrapper: T-h1):
* `"#HValue"`: `Value(&cancelCtxKey)` returns `nil`, a value of another dynamic type, or a
  `*cancelCtx` `context` made (`context.madeCancelCtxAny`); not any value (T-h2's `"#HValueAny"`,
  refuted: a nil `*cancelCtx` makes `RenewHTTP` panic, `TestRenewHTTPNilCancelCtxPanics`);
* `"#HParentCC"`: `c` is not a `stopCtx`, and `parentCancelCtx(c)` finds a `*cancelCtx` `context` made
  once the Done channel is known and is not `closedchan` (kept, unlike T-h2's text, which dropped it:
  without it, `propagateCancel` reaches its `afterFuncer` arm and calls the context's own `AfterFunc`,
  which may panic, `TestRenewHTTPAfterFuncPanics`, or its goroutine arm);
* the others as `srvCtxWeak`'s: `Deadline`, `Done`, `Err` (any error, the caller lending
  `levelTok v3rpc.ctxErrLvl`), `Err` after `Done` (non-nil, `isCtxErr ∨ noLeaderErr`, the token lent),
  the Done channel fresh, `isClosedchanInit`. -/
def v3rpc.ctxDoneErr (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(
  "#HDeadline" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ t : _root_.Perennial.time.Time, ⌜_root_.Perennial.context.deadlineTime s.Deadline t⌝ -∗
          Φ (PairV #t #(match s.Deadline with | none => false | some _ => true))) -∗
      WP (App (Val #(methods c.ty go!"Deadline" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDone" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ (ch : GoChan) (γch : ChanNames), context.isContextDone s ch γch -∗ Φ #ch) -∗
      WP (App (Val #(methods c.ty go!"Done" c.v)) (Val #())) {{ Φ }}) ∗
  "#HErr" ∷
    □ (∀ Φ : val → IProp GF, levelTok v3rpc.ctxErrLvl -∗
      ▷ (∀ err : GoInterface, levelTok v3rpc.ctxErrLvl -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
  "#HValue" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ v : GoInterface, context.madeCancelCtxAny v -∗ Φ #v) -∗
      WP (App (Val #(methods c.ty go!"Value" c.v)) (Val #context.cancelCtxKeyAny)) {{ Φ }}) ∗
  "#HErrDone" ∷
    □ (∀ Φ : val → IProp GF, context.ContextClosed s.Done_gn -∗ levelTok v3rpc.ctxErrLvl -∗
      ▷ (∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ (context.isCtxErr err ∨ noLeaderErr err) -∗
        levelTok v3rpc.ctxErrLvl -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDoneFresh" ∷
    □ (∀ ch : GoChan, dghostVar s.Done_gn.doneGn .discard (some ch) ={⊤}=∗
      context.doneFreshT s.Done_gn ch) ∗
  "#HParentCC" ∷ (⌜c.ty ≠ _root_.Perennial.context.stopCtx.ty⌝ ∗
    □ (∀ (ch cch : GoChan) (Φ : val → IProp GF),
      dghostVar s.Done_gn.doneGn .discard (some ch) -∗
      globalAddr _root_.Perennial.context.closedchan ↦□ cch -∗ ⌜ch ≠ cch⌝ -∗
      ▷ (∀ p : Loc, context.madeCancelCtx p -∗ Φ (PairV #p #true)) -∗
      WP (App (Val (@! _root_.Perennial.context.parentCancelCtx)) (Val #(interface.ok c))) {{ Φ }})) ∗
  "#HClosedchan" ∷ context.isClosedchanInit)

instance v3rpc.ctxDoneErr_persistent (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    Persistent (v3rpc.ctxDoneErr c s) := by
  unfold v3rpc.ctxDoneErr; infer_instance

/-- **The context `v3rpc.wp_WithTimeout_srv` makes** (persistent; k8s 7f-4, Addendum T-j; T-h2):
`ctxDoneErr`'s clauses with a `*timerCtx`'s `Err()`, which takes no `RWMutex` reader slot, so no level
token (an atomic load of its `err` cell, then `<-c.Done()`, which may briefly take its `mu`, a
`sync.Mutex`, or wait for the concurrent `cancel` to close `done`): `"#HErr"`, at any time `nil` or a context error or etcd's no-leader error (the
error its `cancel` stored: `Canceled` from its own cancel or its parent's inner `*cancelCtx`,
`DeadlineExceeded` from its timer, or the parent's `Err()` when the parent was already done,
`propagateCancel`'s first arm, T-h1); `"#HErrDone"`, after `Done` non-nil, one of those. -/
def v3rpc.ctxChildErr (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(
  "#HDeadline" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ t : _root_.Perennial.time.Time, ⌜_root_.Perennial.context.deadlineTime s.Deadline t⌝ -∗
          Φ (PairV #t #(match s.Deadline with | none => false | some _ => true))) -∗
      WP (App (Val #(methods c.ty go!"Deadline" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDone" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ (ch : GoChan) (γch : ChanNames), context.isContextDone s ch γch -∗ Φ #ch) -∗
      WP (App (Val #(methods c.ty go!"Done" c.v)) (Val #())) {{ Φ }}) ∗
  "#HErr" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ err : GoInterface,
        (⌜err = GoInterface.nil⌝ ∨ context.isCtxErr err ∨ noLeaderErr err) -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
  "#HValue" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ v : GoInterface, context.madeCancelCtxAny v -∗ Φ #v) -∗
      WP (App (Val #(methods c.ty go!"Value" c.v)) (Val #context.cancelCtxKeyAny)) {{ Φ }}) ∗
  "#HErrDone" ∷
    □ (∀ Φ : val → IProp GF, context.ContextClosed s.Done_gn -∗
      ▷ (∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ (context.isCtxErr err ∨ noLeaderErr err) -∗
        Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDoneFresh" ∷
    □ (∀ ch : GoChan, dghostVar s.Done_gn.doneGn .discard (some ch) ={⊤}=∗
      context.doneFreshT s.Done_gn ch) ∗
  "#HParentCC" ∷ (⌜c.ty ≠ _root_.Perennial.context.stopCtx.ty⌝ ∗
    □ (∀ (ch cch : GoChan) (Φ : val → IProp GF),
      dghostVar s.Done_gn.doneGn .discard (some ch) -∗
      globalAddr _root_.Perennial.context.closedchan ↦□ cch -∗ ⌜ch ≠ cch⌝ -∗
      ▷ (∀ p : Loc, context.madeCancelCtx p -∗ Φ (PairV #p #true)) -∗
      WP (App (Val (@! _root_.Perennial.context.parentCancelCtx)) (Val #(interface.ok c))) {{ Φ }})) ∗
  "#HClosedchan" ∷ context.isClosedchanInit)

instance v3rpc.ctxChildErr_persistent (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    Persistent (v3rpc.ctxChildErr c s) := by
  unfold v3rpc.ctxChildErr; infer_instance

/-- **A context is a weak one** (the contract's first law). -/
theorem srvCtxWeak_of_isContext (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    context.isContext c s ⊢ srvCtxWeak c s := by
  iintro #H
  unfold context.isContext context.isContextDef
  icases H with ⟨#HDeadline, #HDone, #HErr, #HValue, #HErrDone, #HDoneFresh, #HParentCC, #Hcci, -⟩
  ihave #HErrU := HErr $$ %Broadcast.Unknown
  unfold srvCtxWeak
  iframe #
  isplitl []
  · iintro !> %Φ Ht HΦ
    iapply HErrU $$ []
    · itrivial
    iintro !> %err - -
    iapply HΦ $$ Ht
  isplitl []
  · iintro !> %Φ #Hcl Ht HΦ
    iapply HErrDone $$ Hcl
    iintro !> %err %Hty #He -
    iapply HΦ $$ [] [] Ht
    · ipureintro; exact context.isTypedErr_ne_nil Hty
    ileft; iexact He
  icases HParentCC with ⟨%Hty, #HPC⟩
  isplitr
  · ipureintro; exact Hty
  iintro !> %ch %cch %Φ Hd Hcc %Hne HΦ
  iapply HPC $$ Hd Hcc %Hne
  iintro !> %p %γp %Pp #Hp -
  iapply HΦ
  unfold context.isCancelCtx; iexists γp, Pp; iexact Hp

/-- **A weak context is a `ctxDoneErr`** (by `context.madeCancelCtx_of_isCancelCtx`). -/
theorem v3rpc.ctxDoneErr_of_srvCtxWeak (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    srvCtxWeak c s ⊢ v3rpc.ctxDoneErr c s := by
  iintro #H
  unfold srvCtxWeak
  icases H with ⟨#HDeadline, #HDone, #HErr, #HValue, #HErrDone, #HDoneFresh, ⟨%Hty, #HParentCC⟩, #Hcci⟩
  unfold v3rpc.ctxDoneErr
  iframe #
  isplitl []
  · iintro !> %Φ - HΦ
    iapply HValue $$ []
    · itrivial
    iintro !> %v #Hv
    iapply HΦ
    iapply context.madeCancelCtxAny_of_isCancelCtxAny
    iexact Hv
  isplitr
  · ipureintro; exact Hty
  iintro !> %ch %cch %Φ Hd Hcc %Hne HΦ
  iapply HParentCC $$ Hd Hcc
  · ipureintro; exact Hne
  iintro !> %p #Hp
  iapply HΦ
  iapply context.madeCancelCtx_of_isCancelCtx $$ Hp

/-- **A context is a `ctxDoneErr`.** -/
theorem v3rpc.ctxDoneErr_of_isContext (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    context.isContext c s ⊢ v3rpc.ctxDoneErr c s := by
  iintro #H
  iapply v3rpc.ctxDoneErr_of_srvCtxWeak
  iapply srvCtxWeak_of_isContext
  iexact H

/-- **A context with the errors `srvErrs` is a `ctxChildErr`**: its clauses over the innermost
`*cancelCtx` in WP form. -/
theorem v3rpc.ctxChildErr_of_ctxX (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.isContextX v3rpc.srvErrs c s ⊢ v3rpc.ctxChildErr (GF := GF) c s := by
  iintro ⟨#Hpkg, #H⟩
  iunfold _root_.Perennial.context.isContextX at H
  icases H with ⟨#HErr, #HPar⟩
  iunfold _root_.Perennial.context.isParentX at HPar
  icases HPar with ⟨#HDeadline, #HDone, #HErrDone, %Hstop, #HInner⟩
  ihave #HI := HInner
  iunfold _root_.Perennial.context.innerCancelCtxX at HI
  icases HI with ⟨%pc, %Pp, %Xp, #Hpv, #Hc, -, -⟩
  unfold v3rpc.ctxChildErr
  isplitl []
  · iunfold _root_.Perennial.context.deadlineSpec at HDeadline; iexact HDeadline
  isplitl []
  · iunfold _root_.Perennial.context.doneSpec at HDone; iexact HDone
  isplitl []
  · iintro !> %Φ - HΦ
    iapply HErr
    · itrivial
    iintro !> %err He
    iapply HΦ
    by_cases he : err = GoInterface.nil
    · ileft; ipureintro; exact he
    · simp only [he, ↓reduceIte, v3rpc.srvErrs]
      icases He with ⟨-, #He, -⟩
      iright; iexact He
  isplitl []
  · iintro !> %Φ - HΦ
    iapply _root_.Perennial.context.ctxValue_Value _ _ _ $$ [$Hpkg $Hpv]
    iintro !> %w %hw
    subst hw
    iapply HΦ
    simp only [context.madeCancelCtxAny, ↓reduceIte]
    iexists pc
    isplitl []
    · ipureintro; rfl
    · iapply context.madeCancelCtx_of_X $$ Hc
  isplitl []
  · iintro !> %Φ #Hcl HΦ
    iapply HErrDone $$ Hcl []
    · itrivial
    iintro !> %err %ht #He -
    simp only [v3rpc.srvErrs]
    iapply HΦ $$ [] He
    ipureintro; exact context.isTypedErr_ne_nil ht
  isplitl []
  · iintro !> %ch #Hd
    iapply _root_.Perennial.context.cancelCtx_doneFresh $$ Hc Hd
  isplitl []
  · isplitl []
    · ipureintro; exact Hstop
    · iintro !> %ch %cch %Φ #Hd #Hcch %hne HΦ
      iapply _root_.Perennial.context.wp_parentCancelCtx_innerX_of
        _root_.Perennial.sync.atomic.Value.wp_Load v3rpc.srvErrs c s ch cch hne $$ []
      · iframe #
      iintro !> %p %Pp' %Xp' #Hp - -
      iapply HΦ
      iapply context.madeCancelCtx_of_X $$ Hp
  · iapply _root_.Perennial.context.isClosedchanInit_of_init $$ Hpkg

/-- **The child `v3rpc.wp_WithTimeout_srv` makes is a `ctxDoneErr`** (its `Err` needs no token: the
caller's is passed through). -/
theorem v3rpc.ctxDoneErr_of_child (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    v3rpc.ctxChildErr c s ⊢ v3rpc.ctxDoneErr c s := by
  iintro #H
  unfold v3rpc.ctxChildErr
  icases H with ⟨#HDeadline, #HDone, #HErr, #HValue, #HErrDone, #HDoneFresh, #HParentCC, #Hcci⟩
  unfold v3rpc.ctxDoneErr
  iframe #
  isplitl []
  · iintro !> %Φ Ht HΦ
    iapply HErr $$ []
    · itrivial
    iintro !> %err -
    iapply HΦ $$ Ht
  iintro !> %Φ #Hcl Ht HΦ
  iapply HErrDone $$ Hcl
  iintro !> %err %Hne #He
  iapply HΦ $$ [] He Ht
  ipureintro; exact Hne

/-- **A weak context's `Done()` is one the auth store may select on** (T-e'). -/
theorem auth.ctxDoneAny_of_srvCtxWeak (c : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) :
    srvCtxWeak c s ⊢ auth.ctxDoneAny c := by
  iintro #H
  unfold auth.ctxDoneAny
  iintro !> %Φ !> - HΦ
  unfold srvCtxWeak
  icases H with ⟨-, #HDone, -⟩
  iapply HDone $$ []
  · itrivial
  iintro !> %ch %γch Hd
  iapply HΦ
  iright
  iexists s, γch
  iexact Hd

end defs

end EtcdGrove
end Perennial
