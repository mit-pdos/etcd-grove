/-
The applier chain (`server/v3/etcdserver/apply`): its shape, what a request's run through it
can come to, and the predicate of an `applierV3` value. Lean-first (no Rocq counterpart); plan:
`notes/decisions.md`, "The server's apply". Unit 0's skeleton, finished in unit 1.

**The chain** (`Chain`): `newApplierV3` builds `auth (quota backend)` (`baseChain`);
`uberApplier.restoreAlarms` wraps it in `capped` (a `NOSPACE` alarm) and then `corrupt` (a
`CORRUPT` alarm) (`alarmChain`). Each wrapper embeds the next `applierV3` (an interface: its
methods are promoted), overriding some methods.

**The outcome** (`Outcome`, `chainStep B c rq log o`): what a request `rq` dispatched through `c`
at the log `log` comes to, by recursion on `c`, over the backend's relation `B`
(`backendStep`: the txn package's results for a KV request): `corrupt` rejects the KV requests,
compactions and lease grants and revocations (`ErrCorrupt`); `capped` rejects puts and lease
grants, and transactions that cost (`ErrNoSpace`; the cost is the quota's, opaque: either);
`auth` may reject what it checks (an auth error, before any write); `quota` passes and may turn
the backend's success into `ErrNoSpace` after the write (the write committed: `quotaApplierV3.Put`
applies first, then reports). Compaction is out of the model (`notes/decisions.md`): `B` is
`False` of it, and no triple of `applierSpec` is about it.

**The environment** (`AEnv`): the store `s` with ghost names `γ` the backend's KV is, and the
backend's batch lock: its invariant `P` and post-lock hook `f` (mvcc's `hookIs γ P f`). The apply
thread owns the store's reader slots and its sole writer at the committed log `log`, with every
lease of the state known (`kvOwn E log`); every method takes and returns it, at the log its
outcome commits (`Outcome.logAfter`). The environment's reader resource `RD` (2026-10-14, unit
A2) is the auth store's request side's (`isAuthStore st P f RD`; of the real store, a reader slot
of each of its `RWMutex`es and of the backend's read transaction, `auth.authRd st R`): the apply
thread holds one in `kvOwn` (the auth layer's KV methods' checks), the auth layer's mutex another
(its `Apply`'s admin check, which runs before the `applyFunc` gets the thread's resources).

**An applier value** (`applierSpec E c a`): the triples of the `applierV3` interface value `a`'s
methods, as the chain `c` runs them (persistent; every method but `Compaction`, which is out of
the model). The thread-owned resources a chain's methods need (`chainRes c a info`): the auth
layer's `authInfo`, holding the principal `info` (its `Apply` takes the field from its mutex,
where it holds the zero `AuthInfo` between `Apply`s, sets it to the request's principal
`principalOf rq` and hands it to the `applyFunc`, which hands it to the methods; the other layers
own nothing). The KV methods' posts state the request's class for that principal (`chainClass`,
A3 of the auth plan, 2026-10-23): if the auth layer did not reject, the permissions the request
needs were granted to it (`reqClass`, `AuthClass.lean`). Each layer's methods are `Spec/`+`Proof/`
files stated over `applierSpec E c inner` (the inner applier is a dynamic interface call); the
constructors' specs package them (`newQuotaApplierV3`: `{applierSpec E c app} … {a; applierSpec E
(.quota c) a}`).

**The errors** (2026-10-12, the merge of unit 2): every error a method returns is one `errors.Is`
can take (`applyErrIs`): the methods that leave the log say it in their triples; the KV methods'
answers name their errors (`ErrCorrupt`, `ErrNoSpace`, the txn checks' and mvcc's error
variables, `errors.New` errors by the apply package's facts `applyErrVars`; the auth store's and
the lessor's by their contracts), from which `outcomeErrIs` (`UberLemmas.lean`) derives it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.TagGate
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClaimNum
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthQueryKind
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiVocab
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ReplyRt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnReplyRt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvTxn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvCompact
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse
-- (#89 step 3) `apply.txnHasPut`, `storage.txnCostFits`: the capped applier's transaction test
public import Proof.go_etcd_io.etcd.server.v3.storage.QuotaCost
public import Proof.go_etcd_io.etcd.server.v3.storage.QuotaReqOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3
open mvcc.api (MvccName MvccState MvccReachable mvccLeases isMvcc mvccBackend hookIs
  mvccDeleter mvccOpen compactChanOk)
open srvApi (KVSNames wSt wStQ crOwn kvLogLb csContractA stAt auBegin auRead auEnd auCompact)

/-! ## The chain, purely -/

/-- The layers of an applier chain, outermost first. -/
inductive Chain where
  | backend
  /-- The auth layer; `on`: whether the auth store is enabled (2026-10-14, unit T1: a disabled
  store's checks pass, `isAuthStore … on`, so the layer rejects only when `on`, or for the
  requests whose rejection does not depend on the store, `authMayReject`). -/
  | auth (on : Bool) (c : Chain)
  | quota (c : Chain)
  | capped (c : Chain)
  | corrupt (c : Chain)
  deriving DecidableEq

/-- `newApplierV3`'s chain: `authApplierV3` over `quotaApplierV3` over `applierV3backend`. -/
def baseChain (on : Bool) : Chain := .auth on (.quota .backend)

/-- `restoreAlarms`' chain: the base chain, `capped` if a `NOSPACE` alarm is set, then `corrupt`
if a `CORRUPT` alarm is. -/
def alarmChain (on noSpace corrupt : Bool) : Chain :=
  let c := if noSpace then Chain.capped (baseChain on) else baseChain on
  if corrupt then .corrupt c else c

/-- The auth layer's mode of a chain (`false` if it has none; 2026-10-14, unit T1). -/
def Chain.authOn : Chain → Bool
  | .backend => false
  | .auth on c => on || c.authOn
  | .quota c => c.authOn
  | .capped c => c.authOn
  | .corrupt c => c.authOn

@[simp] theorem alarmChain_authOn (on ns cr : Bool) : (alarmChain on ns cr).authOn = on := by
  unfold alarmChain baseChain; cases on <;> cases ns <;> cases cr <;> rfl

/-- An error a layer rejects a request with, before any write. -/
inductive RejectKind where
  /-- `ErrCorrupt` (the corrupt applier). -/
  | corrupt
  /-- `ErrNoSpace` (the capped applier). -/
  | noSpace
  /-- the auth store's error (a permission check failed). -/
  | auth
  /-- the backend's own error before a write (the txn package's checks, the lessor's, ...). -/
  | backend
  /-- (Lease timing S5 stage B, ledger 2026-12-07) `lease.ErrNotPrimary`: `dispatch`'s claim check, ahead of
  the chain (`uber_applier.go`: a `LeaseRevoke` whose `LeaseRevokeClaim` is neither `0` nor the latest claim;
  `dispatchStepCl`). No layer of the chain gives it. -/
  | notPrimary
  deriving DecidableEq

/-- **What a request dispatched through a chain comes to** at the log `log`. -/
inductive Outcome where
  /-- An error before any write to the KV: the log unchanged. -/
  | rejected (e : RejectKind)
  /-- The backend ran: the log after it (`log'`, the txn package's commit); `noSpace`: the quota
  reports `ErrNoSpace` after the write. -/
  | applied (log' : mvcc.Log) (noSpace : Bool)

/-- The committed log after the outcome `o` at `log`. -/
def Outcome.logAfter (o : Outcome) (log : mvcc.Log) : mvcc.Log :=
  match o with
  | .rejected _ => log
  | .applied log' _ => log'

/-- The requests the corrupt applier rejects (`corrupt.go`). -/
def corruptRejects : ReqKind → Bool
  | .range | .put | .deleteRange | .txn | .compaction | .leaseGrant | .leaseRevoke => true
  | _ => false

/-- The requests the capped applier always rejects (`capped.go`; a transaction only if it
costs). -/
def cappedRejects : ReqKind → Bool
  | .put | .leaseGrant => true
  | _ => false

/-- **What the capped applier refuses** (`capped.go:30-45`; #89 step 3, coordinator-E's ruling on #89
7594403037): a put, a grant (`cappedRejects`), and a transaction with a put anywhere (`Cost(r) > 0`,
`storage.txnCost_pos_iff`, when the transaction fits: `rqTxnFits`). SpecPlan's `IrrOp.cappedRefused`. -/
def cappedRejectsRq (rq : IRRModel) : Bool :=
  cappedRejects (dispatchKind rq) ||
    (decide (dispatchKind rq = .txn) && (rq.txn.map txnHasPut).getD false)

theorem cappedRejectsRq_of_kind {rq : IRRModel} (h : cappedRejects (dispatchKind rq) = true) :
    cappedRejectsRq rq = true := by
  unfold cappedRejectsRq; rw [h]

/-- **The request's wire transaction fits the quota's `int`** (`storage.txnCostFits`: its cost below
`2 ^ 63`, so `Cost` computes it exactly; #89 step 3, `rqOk .txn`'s clause). -/
def rqTxnFits (rq : IRRModel) : Prop := ∀ tw, rq.txnW = some tw → storage.txnCostFits tw

/-- `rqTxnFits`, decided (`chainLog`'s capped arm). -/
def rqTxnFitsB (rq : IRRModel) : Bool :=
  match rq.txnW with
  | some tw => decide (storage.txnCost tw < 2 ^ 63)
  | none => true

theorem rqTxnFitsB_iff (rq : IRRModel) : rqTxnFitsB rq = true ↔ rqTxnFits rq := by
  unfold rqTxnFitsB rqTxnFits storage.txnCostFits
  cases rq.txnW <;> simp

/-- **What the capped applier refuses, as a function** (`chainLog`/`chainTable`'s capped arm, #89 step 3): a request
`cappedRejectsRq` refuses whose `Cost` is exact (`rqTxnFitsB`; every committed transaction's, `rqOk .txn`). A
transaction that does not fit is the inner chain's in the function and either in the relation (`chainStep`). -/
def cappedRefuses (rq : IRRModel) : Bool := cappedRejects (dispatchKind rq) || (cappedRejectsRq rq && rqTxnFitsB rq)

theorem cappedRejectsRq_of_refuses {rq : IRRModel} (h : cappedRefuses rq = true) : cappedRejectsRq rq = true := by
  unfold cappedRefuses at h
  cases hk : cappedRejects (dispatchKind rq)
  · rw [hk] at h; simp at h; exact h.1
  · exact cappedRejectsRq_of_kind hk

/-- A request other than a transaction is refused by the capped applier iff its kind is (`cappedRejects`). -/
theorem cappedRejectsRq_of_ne_txn {rq : IRRModel} (hk : cappedRejects (dispatchKind rq) = false)
    (ht : dispatchKind rq ≠ .txn) : cappedRejectsRq rq = false := by
  unfold cappedRejectsRq; rw [hk]; simp [ht]

/-- The requests the auth applier checks in its methods (`auth.go`; the admin ones are checked
in its `Apply`, `needAdminPermission`). -/
def authChecks : ReqKind → Bool
  | .range | .put | .deleteRange | .txn | .leaseRevoke | .authUserGet | .authRoleGet => true
  | _ => false

/-- The requests the quota applier checks (`quota.go`). -/
def quotaChecks : ReqKind → Bool
  | .put | .txn | .leaseGrant => true
  | _ => false

/-- **The quota applier may answer `rq` `ErrNoSpace`** (`quota.go` of `apply/` and of `storage/`): a request it checks
whose cost is not zero. `Available` returns `true` at cost zero before it reads the backend's size
(`storage/quota.go`: "if there are no mutating requests, it's safe to pass through"), so a transaction with no put
never is. The cost is positive exactly when the capped applier refuses (`cappedRejectsRq`), when the transaction fits
the quota's `int` (`rqTxnFitsB`; every request in the log does, `rqOk`). -/
def quotaMay (rq : IRRModel) : Bool :=
  quotaChecks (dispatchKind rq) && (cappedRejectsRq rq || !rqTxnFitsB rq)

theorem quotaMay_of_free {rq : IRRModel} (h : quotaChecks (dispatchKind rq) = false) : quotaMay rq = false := by
  unfold quotaMay; rw [h, Bool.false_and]

/-- A put or a grant costs. -/
theorem quotaMay_of_kind {rq : IRRModel} (h : cappedRejects (dispatchKind rq) = true) : quotaMay rq = true := by
  unfold quotaMay
  rw [cappedRejectsRq_of_kind h]
  revert h; cases dispatchKind rq <;> simp [cappedRejects, quotaChecks]

/-- A transaction, by its cost. -/
theorem quotaMay_of_txn {rq : IRRModel} (hk : dispatchKind rq = .txn)
    (h : rqTxnFits rq → cappedRejectsRq rq = true) : quotaMay rq = true := by
  unfold quotaMay
  rw [hk]
  cases hf : rqTxnFitsB rq
  · simp [quotaChecks]
  · simp [quotaChecks, h ((rqTxnFitsB_iff rq).1 hf)]

/-- What `quotaMay` says of a request that fits: the capped applier refuses it. -/
theorem cappedRefuses_of_quotaMay {rq : IRRModel} (hf : rqTxnFits rq) (h : quotaMay rq = true) :
    cappedRefuses rq = true := by
  unfold quotaMay at h
  have hb := (rqTxnFitsB_iff rq).2 hf
  rw [hb] at h
  simp only [Bool.not_true, Bool.or_false, Bool.and_eq_true] at h
  unfold cappedRefuses
  rw [h.2, hb]; simp

/-- **Whether the auth layer may reject `rq`** (2026-10-14, unit T1): always if auth is enabled
(`on`); with auth disabled the store's checks pass (`IsPutPermitted`, `IsRangePermitted`,
`IsDeleteRangePermitted`, `IsAdminPermitted` return `nil`: `isAuthStore … false`), so a put, a
range, a delete or (2026-10-15, unit T2: `CheckTxnAuth` is made of those checks) a transaction is
not rejected unless it needs admin permission; the other requests' checks (a lease revocation's,
the user and role gets') are not followed. -/
def authMayReject (on : Bool) (rq : IRRModel) : Prop :=
  on = true ∨ needAdminPermission rq = true ∨
    (dispatchKind rq ≠ .put ∧ dispatchKind rq ≠ .range ∧ dispatchKind rq ≠ .deleteRange ∧
      dispatchKind rq ≠ .txn ∧ dispatchKind rq ≠ .leaseRevoke)

/-- **The outcome relation** of the chain `c` on `rq` at `log`, over the backend's `B`. -/
def chainStep (B : IRRModel → mvcc.Log → Outcome → Prop) :
    Chain → IRRModel → mvcc.Log → Outcome → Prop
  | .backend, rq, log, o => B rq log o
  | .corrupt c, rq, log, o =>
      if corruptRejects (dispatchKind rq) then o = .rejected .corrupt
      else chainStep B c rq log o
  | .capped c, rq, log, o =>
      if cappedRejects (dispatchKind rq) then o = .rejected .noSpace
      -- (#89 step 3) a transaction: refused or the inner's, and, when it fits (`Cost` exact), refused
      -- exactly when it has a put (`cappedRejectsRq`)
      else if dispatchKind rq = .txn then (o = .rejected .noSpace ∨ chainStep B c rq log o) ∧
        (rqTxnFits rq → if cappedRejectsRq rq then o = .rejected .noSpace else chainStep B c rq log o)
      else chainStep B c rq log o
  | .auth on c, rq, log, o =>
      if authChecks (dispatchKind rq) ∨ needAdminPermission rq = true then
        (authMayReject on rq ∧ o = .rejected .auth) ∨ chainStep B c rq log o
      else chainStep B c rq log o
  -- the quota layer (`quota.go`): the inner outcome, or, for a put, a transaction with a put or a grant (`quotaMay`) that
  -- the inner layer applied without error, the same outcome answered `ErrNoSpace`: the quota is read before the write
  -- and the error set after it, so the write is applied (#89 piece F, 2026-12-24; until then the inner outcome only,
  -- the backend never at its quota). Which of the two is this member's: its quota reads its own backend's size.
  | .quota c, rq, log, o => chainStep B c rq log o ∨
      (quotaMay rq = true ∧ ∃ l, chainStep B c rq log (.applied l false) ∧ o = .applied l true)

/-- A request the quota layer does not check passes it unchanged. -/
theorem chainStep_quota_free (B : IRRModel → mvcc.Log → Outcome → Prop) (c : Chain) {rq : IRRModel} {log : mvcc.Log}
    {o : Outcome} (hq : quotaChecks (dispatchKind rq) = false) (h : chainStep B (.quota c) rq log o) :
    chainStep B c rq log o := by
  rcases h with h | ⟨h, -⟩
  · exact h
  · rw [quotaMay_of_free hq] at h; cases h

/-- **A fact of every inner outcome that an applied outcome has whatever its `ErrNoSpace` holds past the quota layer.** -/
theorem chainStep_quota_ind (B : IRRModel → mvcc.Log → Outcome → Prop) (c : Chain) {rq : IRRModel} {log : mvcc.Log}
    {P : Outcome → Prop} (hP : ∀ l, P (.applied l false) → P (.applied l true))
    (h : ∀ o, chainStep B c rq log o → P o) {o : Outcome} (hs : chainStep B (.quota c) rq log o) : P o := by
  rcases hs with hs | ⟨-, l, hs, rfl⟩
  · exact h o hs
  · exact hP l (h _ hs)

/-! ## The backend's relation -/

/-- **What the backend applier does with `rq` at the sole writer's log `log`** (the txn package's
results, `backend.go`): a put is the txn package's `Put` (the lease not found or, with an ignore
flag, the key missing: rejected; else, the key found if an ignore flag needs it, the one change
`putChangeOf` committed); a delete the filter (`delChanges` committed: the apply thread's context
is never done, so the `PrevKv` range read does not fail); a range reads `log`; a transaction is
`checkTxn`'s error (for a plain transaction, `txn.txnPlain`, only when a put of its path does not
find the previous key-value it needs) or, every such put finding it (`PathsIgnOk`), the server's
run `srvRunTxn` committed (nothing for a read-only one); a revocation commits the lessor's
deletions of the lease's keys; the other requests do not touch the KV (applied, or the
component's error). A compaction leaves the log as it is (M2's apply side, 2026-10-31: until then
out of the model, `False`; the store compacts its index, changing no value at a revision it
keeps); a request with no field set is out of the model (`dispatch` panics). 2026-10-15 (unit T2): the put's, the delete's and the transaction's cases
made exact, so that the KV model is a function of the state (`KVModelDefs.lean`). -/
def backendStep (rq : IRRModel) (log : mvcc.Log) (o : Outcome) : Prop :=
  match dispatchKind rq with
  | .put => ∃ op, rq.put = some op ∧
      ((op.leaseID ≠ W64 0 ∧ o = .rejected .backend) ∨
       (txn.needsPrev op = true ∧ mvcc.findKey op.key (mvcc.stateAfter log) = none ∧
         o = .rejected .backend) ∨
       ((txn.needsPrev op = true → (mvcc.findKey op.key (mvcc.stateAfter log)).isSome) ∧
        o = .applied (log ++ [[txn.putChangeOf op (mvcc.findKey op.key (mvcc.stateAfter log))]])
         false))
  | .deleteRange => ∃ op, rq.deleteRange = some op ∧
      o = .applied (mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) op)) false
  | .range => o = .applied log false
  | .txn => ∃ t, rq.txn = some t ∧
      ((o = .rejected .backend ∧
          (txn.txnPlainK t → ¬ txn.PathsIgnOk (mvcc.stateAfter log)
            (t.branch (txn.txnOk (mvcc.stateAfter log) t)))) ∨
       (o = .applied (mvcc.commitLog log
           (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.1) false ∧
        (txn.txnReadonly t = true →
          (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.1 = []) ∧
        txn.PathsIgnOk (mvcc.stateAfter log) (t.branch (txn.txnOk (mvcc.stateAfter log) t))))
  | .leaseRevoke => ∃ id, rq.leaseRevoke = some id ∧ o = .applied (revokeLog log id) false
  | .compaction => o = .applied log false
  | .none => False
  | _ => o = .applied log false ∨ o = .rejected .backend

/-- **The lease exactness of a put's or a transaction's outcome at the live set `ids`** (auth-lease
S3a, Draft rev 5 §3a, F1 (ii)): `backendStep` lets a put with a lease be rejected whatever the lease
and a transaction be applied without `PathsLeaseOk`; against the lessor's live set before the request,
a put of a dead lease commits nothing and a put is rejected by the backend only for a dead lease or a
missing previous key-value; an applied transaction's path names live leases only, and a leased
transaction rejected by the backend fails `checkTxn`'s checks. -/
def leaseExactL (ids : List w64) (rq : IRRModel) (log : mvcc.Log) (oc : Outcome) : Prop :=
  match dispatchKind rq with
  | .put => ∀ op, rq.put = some op →
      ((op.leaseID ≠ W64 0 ∧ op.leaseID ∉ ids) → oc.logAfter log = log) ∧
      (oc = .rejected .backend → (op.leaseID ≠ W64 0 ∧ op.leaseID ∉ ids) ∨
        (txn.needsPrev op = true ∧ mvcc.findKey op.key (mvcc.stateAfter log) = none))
  | .txn => ∀ t, rq.txn = some t →
      (oc.logAfter log ≠ log → txn.PathsLeaseOk (mvcc.stateAfter log) ids
        (t.branch (txn.txnOk (mvcc.stateAfter log) t))) ∧
      (txn.txnLeased t → oc = .rejected .backend → ¬ (txn.PathsIgnOk (mvcc.stateAfter log)
        (t.branch (txn.txnOk (mvcc.stateAfter log) t)) ∧
        txn.PathsLeaseOk (mvcc.stateAfter log) ids (t.branch (txn.txnOk (mvcc.stateAfter log) t))))
  | _ => True

/-- `leaseExactL` does not read an applied outcome's `ErrNoSpace`. -/
theorem leaseExactL_applied (L : List w64) (rq : IRRModel) (log l : mvcc.Log) (b b' : Bool)
    (h : leaseExactL L rq log (.applied l b)) : leaseExactL L rq log (.applied l b') := by
  unfold leaseExactL at h ⊢
  split at h
  · intro op hop
    exact ⟨(h op hop).1, nofun⟩
  · intro t ht
    exact ⟨(h t ht).1, fun _ => nofun⟩
  · trivial

/-- A rejection by a layer above the backend is lease-exact (the log kept). -/
theorem leaseExactL_rejected (ids : List w64) (rq : IRRModel) (log : mvcc.Log) (r : RejectKind)
    (hr : r ≠ .backend) : leaseExactL ids rq log (.rejected r) := by
  unfold leaseExactL
  split
  · intro op _
    refine ⟨fun _ => rfl, fun h => ?_⟩
    cases h; exact absurd rfl hr
  · intro t _
    refine ⟨fun h => absurd rfl h, fun _ h => ?_⟩
    cases h; exact absurd rfl hr
  · trivial

/-- A request other than a put and a transaction is lease-exact. -/
theorem leaseExactL_other (ids : List w64) (rq : IRRModel) (log : mvcc.Log) (oc : Outcome)
    (hp : dispatchKind rq ≠ .put) (ht : dispatchKind rq ≠ .txn) : leaseExactL ids rq log oc := by
  unfold leaseExactL
  split
  · rename_i h; exact absurd h hp
  · rename_i h; exact absurd h ht
  · trivial

/-- **With auth off, the auth layer rejects no KV request** (#84 (ii) S2, 2026-12-05): through a
chain whose auth layer is disabled (`c.authOn = false`), a put, a range, a delete or a transaction
that needs no admin permission never comes to the auth store's rejection (`authMayReject` is false,
and the backend's relation rejects only with its own errors). -/
theorem chainStep_noAuthRej (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (hc : c.authOn = false) (hk : isKVKind (dispatchKind rq) = true)
    (hna : needAdminPermission rq = false) :
    ¬ chainStep backendStep c rq log (.rejected .auth) := by
  have hkv : dispatchKind rq = .put ∨ dispatchKind rq = .range ∨ dispatchKind rq = .deleteRange ∨
      dispatchKind rq = .txn := by
    revert hk; cases dispatchKind rq <;> simp [isKVKind]
  induction c with
  | backend =>
    simp only [chainStep, backendStep]
    rcases hkv with h | h | h | h <;> simp [h]
  | corrupt c ih =>
    simp only [Chain.authOn] at hc
    simp only [chainStep]; split
    · intro h; cases h
    · exact ih hc
  | capped c ih =>
    simp only [Chain.authOn] at hc
    simp only [chainStep]; split
    · intro h; cases h
    · split
      · rintro (h | h)
        · cases h
        · exact ih hc h
      · exact ih hc
  | auth on c ih =>
    simp only [Chain.authOn, Bool.or_eq_false_iff] at hc
    obtain ⟨hon, hc⟩ := hc
    simp only [chainStep]; split
    · rintro (⟨hm, -⟩ | h)
      · unfold authMayReject at hm
        rcases hm with h | h | ⟨h1, h2, h3, h4, -⟩
        · rw [hon] at h; cases h
        · rw [hna] at h; cases h
        · rcases hkv with h | h | h | h <;> simp_all
      · exact ih hc h
    · exact ih hc
  | quota c ih =>
    simp only [Chain.authOn] at hc
    rintro (h | ⟨-, l, -, h⟩)
    · exact ih hc h
    · cases h

/-! ## The per-request premises -/

/-- A put's premise at the sole writer's log: room for one more revision. -/
def putOk (log : mvcc.Log) : Prop := log.length + 4 ≤ 2 ^ 63

/-- A delete's premise: room for one more revision. (Until D19c's move, 2026-10-18, also fewer
than `2 ^ 56` keys in the request's range, the real backend's bound on a session's puts: the
store's write transaction now has it by its time receipts, `mvcc.storeTxnWriteIs_small`.) -/
def delOk (log : mvcc.Log) (_o : OpFull) : Prop :=
  log.length + 4 ≤ 2 ^ 63

/-- A range's premises: room for the read, a valid sort target (strict M1, 2026-11-05: the sort's
premise is `Txn.Range`'s `stateOk`, txn's restated specs). -/
def rangeOk (log : mvcc.Log) (o : OpFull) : Prop :=
  log.length + 3 ≤ 2 ^ 63 ∧ txn.validSortTarget o

/-- **A lease grant the apply thread admits** (the lease-grant plan's D3, 2026-11-02; since its B1/B2
commit 2 `rqOk`'s grant arm in a cluster that grants leases): a request dispatched to `LeaseGrant`,
with no admin and no side-effect-free field set (the server proposes `{LeaseGrant: r}` alone), its
id not `0` (`EtcdServer.LeaseGrant` writes a fresh id while `r.ID` is `0`,
`v3_server.go:436-439`). Nothing about the TTL or the live set: `lessor.Grant` answers an error
for a TTL above `MaxLeaseTTL` or a live id, which the response carries (with the lessor tied to
the KV model's lease table, the outcome is a function of the applied log). -/
def grantKindOk (rq : IRRModel) : Prop :=
  dispatchKind rq = .leaseGrant ∧ needAdminPermission rq = false ∧ noSideEffect rq = false ∧
    ∀ g, rq.leaseGrant = some g → g.id ≠ W64 0

/-- **A lease revocation the apply thread admits** (the lease-expiry plan's X7, 2026-11-04): a
request dispatched to `LeaseRevoke`, with no admin and no side-effect-free field set (the server
proposes `{LeaseRevoke: r}` alone, `v3_server.go`'s `LeaseRevoke`). Any `LeaseRevokeClaim` (lease timing S5
stage B, ledger 2026-12-07; from 2026-12-06 to then, `0` only): a client's carries none, a primary's expiry
revocation (`revokeExpiredLease`) its claim, which `dispatch` skips unless it is the latest (the KV fold's
`claimMask`). -/
def revokeKindOk (rq : IRRModel) : Prop :=
  dispatchKind rq = .leaseRevoke ∧ needAdminPermission rq = false ∧ noSideEffect rq = false

/-- **A lease-primary claim the apply thread admits** (lease timing S5 stage B, ledger 2026-12-07): a request
dispatched to `LeasePrimary`, with no admin and no side-effect-free field set (`claimLeasePrimary` proposes
`{LeasePrimary: …}` alone). It changes no KV state (`kvEntryOn`); it makes its index the latest claim
(`claimStep`). -/
def leasePrimaryKindOk (rq : IRRModel) : Prop :=
  dispatchKind rq = .leasePrimary ∧ needAdminPermission rq = false ∧ noSideEffect rq = false

/-- `pb.AlarmRequest_GET` (`rpc.pb.go`: `AlarmRequest_GET AlarmRequest_AlarmAction = 0`). -/
def alarmActGet : w32 := W32 0

/-- **The alarm requests the applier's `Alarm` is proved for** (#89 piece E): a `GET`, an `ACTIVATE` of `NOSPACE` (what
the server's proposers send, `server.go:2058-2063` and `v3rpc/quota.go:43-49`), or a `DEACTIVATE` of any type (it only
shrinks the set). So the set never holds another type (`alarmReqApply_noSpace`). An `ACTIVATE` of `CORRUPT` is the
corruption checker's; an unknown action answers a nil reply with no error
(`issues/etcd-alarm-unknown-action-nil-response-panic.md`). -/
def alarmActOk (a : AlarmModel) : Prop :=
  a.action = alarmActGet ∨ (a.action = alarmActActivate ∧ a.alarm = alarmTyNoSpace) ∨ a.action = alarmActDeactivate

/-- **An alarm request the apply thread admits** (#89 piece E, 2026-12-24; until then a `GET` only, #98): a request
dispatched to `Alarm`, with no admin and no side-effect-free field set (`EtcdServer.Alarm` proposes `{Alarm: r}` alone,
as the quota's alarmers do, `server.go:2058-2063`, `v3rpc/quota.go:43-49`), its action one of `alarmActOk`: a `GET` of
any type, an `ACTIVATE` of `NOSPACE`, or a `DEACTIVATE` of any type.

**Whose requests**: this bounds what the log holds, and is an obligation of every proposer of the deployment verified,
not a fact about etcd's clients. `Maintenance.Alarm` is a public gRPC method (`v3rpc/maintenance.go:268`,
`v3_server.go:832`) which proposes any `AlarmRequest` it is given: a client that sends an `ACTIVATE` of `CORRUPT` (with
auth on only `GET` is unrestricted) puts a request in the log that no proof here covers. -/
def alarmKindOk (rq : IRRModel) : Prop :=
  dispatchKind rq = .alarm ∧ needAdminPermission rq = false ∧ noSideEffect rq = false ∧
    ∃ a, rq.alarm = some a ∧ alarmActOk a

theorem alarmActOk_get {a : AlarmModel} (h : a.action = alarmActGet) : alarmActOk a := Or.inl h

/-- **Only `NOSPACE` is ever raised**: every admitted alarm request keeps a set whose alarms are all `NOSPACE`. -/
theorem alarmReqApply_noSpace {S : AlarmSet} {a : AlarmModel} (ha : alarmActOk a) (h : ∀ p ∈ S, p.2 = alarmTyNoSpace) :
    ∀ p ∈ alarmReqApply S a, p.2 = alarmTyNoSpace := by
  intro p hp
  rcases ha with h1 | ⟨h1, h2⟩ | h1
  · rw [alarmReqApply_other S a (by rw [h1]; decide) (by rw [h1]; decide)] at hp; exact h p hp
  · rw [alarmReqApply_act S a h1 (by rw [h2]; decide)] at hp
    rcases (mem_alarmRaise _ _ _).1 hp with hp | rfl
    · exact h p hp
    · exact h2
  · rw [alarmReqApply_deact S a h1] at hp
    exact h p ((mem_alarmClear _ _ _).1 hp).1

/-- **The alarms an admitted alarm request answers**, at the set `S` before it (`apply/backend.go:109-136`): a `GET` the
alarms of the type asked; an `ACTIVATE` its pair (raised now or before: `AlarmStore.Activate` returns it either way); a
`DEACTIVATE` its pair if it was raised. -/
def alarmReplyOf (a : AlarmModel) (S : AlarmSet) : AlarmSet :=
  if a.action = alarmActGet then alarmGetOf S a.alarm
  else if a.action = alarmActActivate then [(a.memberID, a.alarm)]
  else if (a.memberID, a.alarm) ∈ S then [(a.memberID, a.alarm)] else []

/-- **The per-request premise** of `rq` at the sole writer's log `log`, by what `dispatch` does
with it: the txn package's for a KV request (`TxnPre` for a transaction); a lease checkpoint
request with at most one checkpoint (each checkpoint is its own critical section of the batch
lock: `nonissues/etcd-apply-lease-checkpoint-sections.md`; until 2026-10-17); a cluster version that
parses and is not above the server's (`semverAtMostServer`, the cluster-rows stage, 2026-11-02:
`isCluster`'s `SetVersion` row panics above it). **No lease request** (D14h, 2026-10-17, the user's decision): the workload has no
`LeaseGrant`, `LeaseRevoke` or `LeaseCheckpoint` (with no lease granted none expires, so the
lessor proposes no revocation and no checkpoint); `lessor.Revoke` is not specified (unit T3).
**No auth or downgrade request** (D22, 2026-10-23: the backend over every bucket): their
writers take the environment's write right `AEnv.RW` (the server's is `False`: the apply thread
holds the rest buckets at their model, `RestModel.lean`), so `dispatch` does not call them; no
workload admits one (the server's `plainCover`). Until then their premise was `True` (the user's
and role's name within the key bound for `UserAdd`/`RoleAdd`). (The lease-grant stage, B1,
2026-11-02, the user's decision: in place, gated) In a cluster that grants leases (`lg`,
`KVNames.lg`), a grant the apply thread admits (`grantKindOk`); in one that grants none, no grant,
as before (`rqOk_false_leaseGrant`), so `rqOk .none` means what `rqOk` meant until then. (X7 option
(iii), 2026-11-04) Indexed by the cluster's lease mode `lm` (`KVNames.lm`), the grant arm at
`lm ≠ .none`. (The mvcc merge, 2026-11-06) The revocation arm also bounds the state's size
(`(stateAfter log).length ≤ 2 ^ 62`, the lessor's sort premise, `lease.lessor.Revoke.spec`), as the
transaction arm's `TxnPreA` bounds the log's changes: `dispatch` cannot derive it (the writer's
receipt `⧖ (logCh log)` bounds it only under a bound on `receiptBound GF`, which no premise of
`dispatch` or `Apply` states); the server derives it at its small log (`srvApplyKV_small`). (Auth-lease S4 item 7b step 6) The transaction
arm also has the transaction's keys distinct (`txn.txnKeysNodup`, the gRPC layer's checks: `txnPermit`), which the
applier turns into the lessor window's premise (`txn.winOps_txn_of_nodup`). (kvscw P5, #84, 2026-12-06) And its puts
name the lease `0` under `IgnoreLease` (`txn.TxnModelW.wireOk` of the wire transaction: `checkPutRequest`'s, which the
gRPC layer ran on every proposed request; the bytes of the entry do not say it, so the proposers' obligation carries
it here), so the applied request denotes its model (`optReqIs_txnW`) and `checkTxn` skips a kept lease's lookup.
(#89 piece E, 2026-12-24)
An alarm request is admitted when it is a `GET`, an `ACTIVATE` of `NOSPACE` or a `DEACTIVATE` (`alarmKindOk`, which says
whose requests that covers); until then a `GET` only. -/
def rqOk [GooseExts] (lm : lease.Mode) (log : mvcc.Log) (rq : IRRModel) : Prop :=
  match dispatchKind rq with
  | .put => putOk log ∧ ∀ o, rq.put = some o → o.key.length ≤ etcdKeyMax ∧ o.val.length ≤ etcdKeyMax
  | .deleteRange => ∀ o, rq.deleteRange = some o → delOk log o
  | .range => ∀ o, rq.range = some o → rangeOk log o
  | .txn => (∀ t, rq.txn = some t → txn.TxnPreA log t ∧ putOk log ∧ txn.txnKeysNodup t ∧ t.putsLe etcdKeyMax) ∧
      ∀ tw, rq.txnW = some tw → tw.wireOk ∧ storage.txnCostFits tw
  | .leaseGrant => match lm with
    | .none => False
    | _ => grantKindOk rq
  | .leaseRevoke => match lm with
    | .revocable => revokeKindOk rq ∧ putOk log ∧ (mvcc.stateAfter log).length ≤ 2 ^ 62
    | _ => False
  | .leasePrimary => leasePrimaryKindOk rq
  | .leaseCheckpoint => False
  | .clusterVersionSet => ∀ v, rq.clusterVersionSet = some v → semverValid v ∧ semverAtMostServer v
  | .downgradeInfoSet => False
  | .alarm => alarmKindOk rq
  | .authenticate => False
  | .authEnable => False
  | .authDisable => False
  | .authUserAdd => False
  | .authUserDelete => False
  | .authUserChangePassword => False
  | .authUserGrantRole => False
  | .authUserGet => False
  | .authUserRevokeRole => False
  | .authRoleAdd => False
  | .authRoleGrantPermission => False
  | .authRoleGet => False
  | .authRoleRevokePermission => False
  | .authRoleDelete => False
  | .authUserList => False
  | .authRoleList => False
  | _ => True

/-- **The rest state's premise of `dispatch(rq)`** (the cluster-rows stage, 2026-11-02): a member
attributes request's member is a member of the in-memory members (`UpdateAttributes` panics on an
id that is neither a member nor removed, and the server removes no member). Of the request's model
and the rest state the entry meets: the apply thread's `restModel`, which the server's proof
relates to the committed log's workload facts (`attrLogOk`). (#102 item 11, 2026-12-22) And a cluster version
applied without `v3`, so not saved, is of a backend that holds one (`clusterVerIn`): the entry is in the log the
backend is at. -/
def restReqOk [GooseExts] (v3 : Bool) (rq : IRRModel) (rs : RestM) : Prop :=
  (dispatchKind rq = .clusterMemberAttrSet →
    ∀ a, rq.clusterMemberAttrSet = some a → (rs.mem.lookup a.memberID).isSome = true) ∧
  (v3 = false → dispatchKind rq = .clusterVersionSet → clusterVerIn rs.bk)

/-- The lease records matter to no request's premise. -/
theorem restReqOk_leases [GooseExts] (v3 : Bool) (rq : IRRModel) (f : w64 → w64) (ids : List w64) (rs : RestM)
    (h : restReqOk v3 rq rs) : restReqOk v3 rq (restLeasesWith f ids rs) := by
  unfold restReqOk
  rw [restLeasesWith_mem]
  exact ⟨h.1, fun hv hk => (clusterVerIn_restLeasesWith f ids rs).2 (h.2 hv hk)⟩

/-- **What `dispatch`'s alarm arm needs of the rest state** (#89 step 3 P2): an alarm request dispatched with
`v3` finds the alarm bucket the image of some set (`alarmBk S`; the server's rest resource ties it to the
store's set, `srvRestOwnH`), of which the store answers (`isAlarmStore`). -/
def restAlarmOk (rq : IRRModel) (v3 : Bool) (rs : RestM) : Prop :=
  v3 = true → dispatchKind rq = .alarm → ∃ S : AlarmSet, S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S)

theorem restAlarmOk_other (rq : IRRModel) (v3 : Bool) (rs : RestM) (h : dispatchKind rq ≠ .alarm) :
    restAlarmOk rq v3 rs := fun _ hk => absurd hk h

theorem restAlarmOk_noV3 (rq : IRRModel) (rs : RestM) : restAlarmOk rq false rs := fun h => by cases h

theorem restAlarmOk_of (rq : IRRModel) (v3 : Bool) (rs : RestM) (S : AlarmSet)
    (hN : S.Nodup) (h : rs.bk.lookup go!"alarm" = some (alarmBk S)) : restAlarmOk rq v3 rs := fun _ _ => ⟨S, hN, h⟩

/-- **`dispatch`'s `ClusterMemberAttrSet` call site**. -/
theorem restReqOk_attr [GooseExts] (rq : IRRModel) (rs : RestM) (a : MemberAttrModel) {v3 : Bool} (h : restReqOk v3 rq rs)
    (hk : dispatchKind rq = .clusterMemberAttrSet) (ha : rq.clusterMemberAttrSet = some a) :
    (rs.mem.lookup a.memberID).isSome = true := h.1 hk a ha

/-- **The admin requests admitted in the mode `on`** (the auth plan's E2m, continued): their shape
only; `UserAdd`'s and `RoleAdd`'s names within bbolt's key bound (the step specs' premise; the rewrite
kinds instead take `userKeysOk`/`roleKeysOk`, from the fuel's `authSmall`; the fuel bounds the rest,
`AuthFuel.lean`). The ones that change the auth state (`SetUp`'s five, `UserAdd`, `RoleAdd`,
`UserGrantRole`, `RoleGrantPermission`, `AuthEnable`, and since nomode D3, 2026-11-28,
`AuthDisable`, `UserDelete`, `UserChangePassword`, `UserRevokeRole`, `RoleDelete`,
`RoleRevokePermission`); not the lists. A `UserAdd`'s password choice cannot fail
(`UserAddModel.pwSure`: the form `EtcdServer.UserAdd` always proposes: E2x), so its outcome is the
step's alone (E3a). `UserChangePassword` takes any request: its step is a function of the state and
the request (`auth.userChangePasswordF`, with `auth.selectPwOk` of its passwords and the user's
`NoPassword`; nomode D3 follow-up (a), 2026-11-28, which removed the interim premise
`ChangePasswordModel.pwSure`). (C1's A2,
2026-10-28) And `Authenticate`, which writes nothing (`GetUser` only reads its name: no key bound),
in a request needing no admin permission (`needAdminPermission` reads the request's fields, the
dispatch its first: a request with an admin field beside it would pass the admin check and still
dispatch `Authenticate`; the server proposes it alone), its token prefix one the provider makes
(`auth.tokPrefixOk`, 2026-10-30: no space, so a token's `"Bearer "` trim leaves it as issued). -/
def adminKindOk (rq : IRRModel) : Prop :=
  match dispatchKind rq with
  | .authUserAdd => ∀ m, rq.authUserAdd = some m → m.name.length ≤ backend.maxKeySize ∧ m.pwSure
  | .authRoleAdd => ∀ n, rq.authRoleAdd = some n → n.length ≤ backend.maxKeySize
  | .authUserGrantRole => True
  | .authRoleGrantPermission => True
  | .authEnable => True
  | .authenticate => needAdminPermission rq = false ∧
      ∀ am, rq.authenticate = some am → auth.tokPrefixOk am.simpleToken
  | .authDisable => True
  | .authUserDelete => True
  | .authUserChangePassword => True
  | .authUserRevokeRole => True
  | .authRoleDelete => True
  | .authRoleRevokePermission => True
  | _ => False

/-- **The per-request premise in the auth mode `M`** (E2m, continued): `rqOk`, or, in the mode `on`
only, an admitted admin request (`adminKindOk`) or auth query (`authQueryOk`, #102 item 5). A second clause rather than a mode-indexed
`rqOk`: `rqOk` and every statement written with it (the entries' claims, the examples' workloads)
keep their text, and in the mode `off` the two agree (`rqOkM_off`). -/
def rqOkM [GooseExts] (M : auth.AuthMode) (log : mvcc.Log) (rq : IRRModel) : Prop :=
  rqOk .none log rq ∨ (M.isOn = true ∧ (adminKindOk rq ∨ authQueryOk rq))

theorem rqOkM_off [GooseExts] (log : mvcc.Log) (rq : IRRModel) : rqOkM .off log rq ↔ rqOk .none log rq := by
  simp [rqOkM, auth.AuthMode.isOn]

theorem rqOkM_of_rqOk [GooseExts] (M : auth.AuthMode) (log : mvcc.Log) (rq : IRRModel)
    (h : rqOk .none log rq) : rqOkM M log rq := Or.inl h

/-- **A cluster that grants none admits no grant** (the lease-grant plan's B1/B2 commit 2): `rqOk
false`'s grant arm is `False`, every other arm `rqOk lg`'s whatever `lg`. -/
theorem rqOk_false_leaseGrant [GooseExts] (log : mvcc.Log) (rq : IRRModel)
    (hk : dispatchKind rq = .leaseGrant) : ¬ rqOk .none log rq := by
  simp [rqOk, hk]

/-- **What a cluster that grants none admits, one that grants does** (`rqOk` is monotone in `lg`). -/
theorem rqOk_of_false [GooseExts] (lm : lease.Mode) (log : mvcc.Log) (rq : IRRModel) (h : rqOk .none log rq) :
    rqOk lm log rq := by
  unfold rqOk at h ⊢
  split <;> simp_all

/-- **A grant is admitted only where the cluster grants** (`rqOk`'s grant arm). -/
theorem rqOk_leaseGrant [GooseExts] (lm : lease.Mode) (log : mvcc.Log) (rq : IRRModel)
    (hk : dispatchKind rq = .leaseGrant) : rqOk lm log rq ↔ lm ≠ .none ∧ grantKindOk rq := by
  cases lm <;> simp [rqOk, hk]

/-- **A revocation is admitted only at the revocable mode** (`rqOk`'s revocation arm; the lease-expiry
plan's X7; the mvcc merge, 2026-11-06: with the state's size, the lessor's sort premise). -/
theorem rqOk_leaseRevoke [GooseExts] (lm : lease.Mode) (log : mvcc.Log) (rq : IRRModel)
    (hk : dispatchKind rq = .leaseRevoke) :
    rqOk lm log rq ↔ lm = .revocable ∧ revokeKindOk rq ∧ putOk log ∧
      (mvcc.stateAfter log).length ≤ 2 ^ 62 := by
  cases lm <;> simp [rqOk, hk]

/-! ## The compaction arm, pure (M2, the apply side, 2026-10-31) -/

/-- **The chains whose `Compaction` reaches the backend**: the auth, quota and capped wrappers pass
it on (they do not override it), the corrupt applier answers `ErrCorrupt` (`corrupt.go`). -/
def chainCompacts : Chain → Bool
  | .backend => true
  | .auth _ c => chainCompacts c
  | .quota c => chainCompacts c
  | .capped c => chainCompacts c
  | .corrupt _ => false

/-- **The compaction revision after `Compact(rev)`** at `crev` (`updateCompactRev`): `rev` when
above, else unchanged (`ErrCompacted`). -/
def cmpRevAfter (crev : Int) (rev : w64) : Int :=
  if crev < sint.Z rev then sint.Z rev else crev

theorem cmpRevAfter_ge (crev : Int) (rev : w64) : crev ≤ cmpRevAfter crev rev := by
  unfold cmpRevAfter; split <;> omega

/-- **What a compaction at `rev` needs at the log `log`** (pure; strict M1, 2026-11-05): a
revision of at least `1` (`KV.Compact.contract`'s premise and `EtcdServer.Compact.spec`'s, decided
by the coordinator; on `lean` the same conjunct came with F2, stage 2, the user's Q7, approved
2026-11-03: `nonissues/etcd-restore-scheduled-compact-zero.md`) and one of the log's (the committed
log's claim, `cmpLogOk`). The compaction mode's conjunct is gone: the API has no compaction mode. -/
def cmpAdmitRev (log : mvcc.Log) (rev : w64) : Prop :=
  1 ≤ sint.Z rev ∧ sint.Z rev < log.length

theorem chainCompacts_auth (on : Bool) (c : Chain) : chainCompacts (.auth on c) = chainCompacts c := rfl
theorem chainCompacts_quota (c : Chain) : chainCompacts (.quota c) = chainCompacts c := rfl
theorem chainCompacts_capped (c : Chain) : chainCompacts (.capped c) = chainCompacts c := rfl


/-! ## A grant's outcome (the lease-grant stage, 2.0; from `GrantRest.lean`) -/

/-- **The chain lets a grant through to the backend**: no capped and no corrupt layer (each
rejects a grant: `cappedRejects`, `corruptRejects`). -/
def grantGoes : Chain → IRRModel → Bool
  | .backend, _ => true
  | .auth _ c, rq => grantGoes c rq
  | .quota c, rq => grantGoes c rq
  | .capped _, _ => false
  | .corrupt _, _ => false

/-- **The live set after the outcome `o`** of `rq` dispatched with `v3`: a grant applied appends
its id. Only a request dispatched as a grant (`dispatchKind`) with `v3` (the lease-grant plan's
Freeze, amendment (B)): without `v3`, `dispatch` returns `.applied` without calling the chain
(`dispatchStep`), and a request whose first set field is another keeps its stray `LeaseGrant`
field unread; both leave the live set, as `dispatchTable`. -/
def grantIds (rq : IRRModel) (v3 : Bool) (o : Outcome) (L : List w64) : List w64 :=
  if dispatchKind rq = .leaseGrant ∧ v3 = true then
    match o, rq.leaseGrant with
    | .applied .., some g => L ++ [g.id]
    | _, _ => L
  else L

/-- **The rest buckets after the outcome `o`** of `rq` dispatched with `v3`, the record at the TTL
`t` (a request dispatched as a grant with `v3` only, as `grantIds`). -/
def grantRest (t : w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (r : RestM) : RestM :=
  if dispatchKind rq = .leaseGrant ∧ v3 = true then
    match o, rq.leaseGrant with
    | .applied .., some g => restGrantT g.id t r
    | _, _ => r
  else r

/-- **The record's TTL `t` at least the grant's request** (the lease-expiry plan's S2–S4, Q-S6
(A-ii), 2026-11-05): what `dispatch`'s and `Apply`'s posts say of the TTL `grantRest` puts
(`lease.grantTTL_ge`); vacuous for a request with no grant field. (2026-12-09, coordinator-E #84
7553499780) And at most the larger of the request and `maxLeaseTTL`: an applied grant's `t` is
`grantTTL mt ttl` with `mt ≤ MaxLeaseTTL` (`lease.lessorCfg`) and `ttl ≤ MaxLeaseTTL`, so `t ≤
maxLeaseTTL`; a rejected one's `t` is the request's own (`grantTTLW`), which this relative form allows. -/
def grantTTLOk (rq : IRRModel) (t : w64) : Prop :=
  ∀ g : LeaseGrantModel, rq.leaseGrant = some g →
    sint.Z g.ttl ≤ sint.Z t ∧ sint.Z t ≤ max (sint.Z g.ttl) maxLeaseTTL

/-- A TTL `grantTTLOk` holds of: the request's own (`0` with no grant field). -/
def grantTTLW (rq : IRRModel) : w64 :=
  match rq.leaseGrant with
  | some g => g.ttl
  | none => W64 0

theorem grantTTLOk_w (rq : IRRModel) : grantTTLOk rq (grantTTLW rq) := by
  intro g hg; unfold grantTTLW; rw [hg]; exact ⟨Int.le_refl _, Int.le_max_left _ _⟩

theorem grantTTLOk_of (rq : IRRModel) (g : LeaseGrantModel) (t : w64) (hg : rq.leaseGrant = some g)
    (h : sint.Z g.ttl ≤ sint.Z t) (h' : sint.Z t ≤ max (sint.Z g.ttl) maxLeaseTTL) :
    grantTTLOk rq t := by
  intro g' hg'; rw [hg] at hg'; cases hg'; exact ⟨h, h'⟩

/-- (#90 pg56) **An applied grant's record TTL is the lessor's** (`leaseTTLsMt`'s one-request form): the `t`
`grantRest` puts at an applied v3 grant is `grantTTL mt` of the request; vacuous at any other request or outcome
(whose `t` `grantRest` does not use). -/
def grantTTLMt (mt : w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (t : w64) : Prop :=
  dispatchKind rq = .leaseGrant → v3 = true → (∃ l ns, o = .applied l ns) →
    ∀ g : LeaseGrantModel, rq.leaseGrant = some g → t = lease.grantTTL mt g.ttl

/-- `grantTTLMt` at a request that is not a grant. -/
theorem grantTTLMt_kind (mt : w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (t : w64)
    (h : dispatchKind rq ≠ .leaseGrant) : grantTTLMt mt rq v3 o t :=
  fun hk => absurd hk h

/-- `grantTTLMt` at a rejection. -/
theorem grantTTLMt_rejected (mt : w64) (rq : IRRModel) (v3 : Bool) (e : RejectKind) (t : w64) :
    grantTTLMt mt rq v3 (.rejected e) t := by
  rintro - - ⟨l, ns, h⟩; cases h

/-- `grantTTLMt` off the v3 path. -/
theorem grantTTLMt_v2 (mt : w64) (rq : IRRModel) (o : Outcome) (t : w64) :
    grantTTLMt mt rq false o t := by
  rintro - h; cases h

/-- `grantTTLMt` of the lessor's TTL. -/
theorem grantTTLMt_of (mt : w64) (rq : IRRModel) (g : LeaseGrantModel) (v3 : Bool) (o : Outcome)
    (hg : rq.leaseGrant = some g) : grantTTLMt mt rq v3 o (lease.grantTTL mt g.ttl) := by
  intro _ _ _ g' hg'; rw [hg] at hg'; cases hg'; rfl

theorem grantIds_rejected (rq : IRRModel) (v3 : Bool) (e : RejectKind) (L : List w64) :
    grantIds rq v3 (.rejected e) L = L := by
  unfold grantIds; split <;> rfl

theorem grantRest_rejected (t : w64) (rq : IRRModel) (v3 : Bool) (e : RejectKind) (r : RestM) :
    grantRest t rq v3 (.rejected e) r = r := by
  unfold grantRest; split <;> rfl

/-- No grant field: the identity. -/
theorem grantIds_none (rq : IRRModel) (v3 : Bool) (o : Outcome) (L : List w64)
    (h : rq.leaseGrant = none) : grantIds rq v3 o L = L := by
  unfold grantIds; cases o <;> simp [h]

theorem grantRest_none (t : w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (r : RestM)
    (h : rq.leaseGrant = none) : grantRest t rq v3 o r = r := by
  unfold grantRest; cases o <;> simp [h]

/-- A request not dispatched as a grant: the identity. -/
theorem grantIds_nonGrant (rq : IRRModel) (v3 : Bool) (o : Outcome) (L : List w64)
    (h : dispatchKind rq ≠ .leaseGrant) : grantIds rq v3 o L = L := by
  unfold grantIds; rw [if_neg (fun h' => h h'.1)]

theorem grantRest_nonGrant (t : w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (r : RestM)
    (h : dispatchKind rq ≠ .leaseGrant) : grantRest t rq v3 o r = r := by
  unfold grantRest; rw [if_neg (fun h' => h h'.1)]

/-- **The live set after the outcome `o`** of `rq` dispatched with `v3`, for a revocation (the
lease-expiry plan's X7, the user's decision of 2026-11-04: the post names the outcome): an applied
revocation of `id` drops it (whether it was live or not: not live, the filter keeps the set); a
rejection, or a request not dispatched as a revocation with `v3`, keeps it, as `grantIds`. -/
def revokeIds (rq : IRRModel) (v3 : Bool) (o : Outcome) (L : List w64) : List w64 :=
  if dispatchKind rq = .leaseRevoke ∧ v3 = true then
    match o, rq.leaseRevoke with
    | .applied .., some id => L.filter (· != id)
    | _, _ => L
  else L

/-- **The rest buckets after the outcome `o`** of a revocation dispatched with `v3`, the live set
before it `T`: an applied revocation of a live lease deletes its record (`restRevoke`); of one not
live (the lessor's `ErrLeaseNotFound`), nothing. -/
def revokeRest (T : List w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (r : RestM) : RestM :=
  if dispatchKind rq = .leaseRevoke ∧ v3 = true then
    match o, rq.leaseRevoke with
    | .applied .., some id => if id ∈ T then restRevoke id r else r
    | _, _ => r
  else r

theorem revokeIds_rejected (rq : IRRModel) (v3 : Bool) (e : RejectKind) (L : List w64) :
    revokeIds rq v3 (.rejected e) L = L := by
  unfold revokeIds; split <;> rfl

theorem revokeRest_rejected (T : List w64) (rq : IRRModel) (v3 : Bool) (e : RejectKind)
    (r : RestM) : revokeRest T rq v3 (.rejected e) r = r := by
  unfold revokeRest; split <;> rfl

/-- A request not dispatched as a revocation: the identity. -/
theorem revokeIds_nonRevoke (rq : IRRModel) (v3 : Bool) (o : Outcome) (L : List w64)
    (h : dispatchKind rq ≠ .leaseRevoke) : revokeIds rq v3 o L = L := by
  unfold revokeIds; rw [if_neg (fun h' => h h'.1)]

theorem revokeRest_nonRevoke (T : List w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (r : RestM)
    (h : dispatchKind rq ≠ .leaseRevoke) : revokeRest T rq v3 o r = r := by
  unfold revokeRest; rw [if_neg (fun h' => h h'.1)]

theorem revokeIds_noV3 (rq : IRRModel) (o : Outcome) (L : List w64) :
    revokeIds rq false o L = L := by
  unfold revokeIds; rw [if_neg (fun h' => Bool.false_ne_true h'.2)]

theorem revokeRest_noV3 (T : List w64) (rq : IRRModel) (o : Outcome) (r : RestM) :
    revokeRest T rq false o r = r := by
  unfold revokeRest; rw [if_neg (fun h' => Bool.false_ne_true h'.2)]

/-- An applied revocation of `id`. -/
theorem revokeIds_applied (rq : IRRModel) (id : w64) (l : mvcc.Log) (ns : Bool) (L : List w64)
    (hk : dispatchKind rq = .leaseRevoke) (hs : rq.leaseRevoke = some id) :
    revokeIds rq true (.applied l ns) L = L.filter (· != id) := by
  unfold revokeIds; rw [if_pos ⟨hk, rfl⟩, hs]

theorem revokeRest_applied (T : List w64) (rq : IRRModel) (id : w64) (l : mvcc.Log) (ns : Bool)
    (r : RestM) (hk : dispatchKind rq = .leaseRevoke) (hs : rq.leaseRevoke = some id) :
    revokeRest T rq true (.applied l ns) r = if id ∈ T then restRevoke id r else r := by
  unfold revokeRest; rw [if_pos ⟨hk, rfl⟩, hs]

/-- Without `v3` (`dispatch` does not call the chain): the identity. -/
theorem grantIds_noV3 (rq : IRRModel) (o : Outcome) (L : List w64) :
    grantIds rq false o L = L := by
  unfold grantIds; rw [if_neg (fun h' => Bool.false_ne_true h'.2)]

theorem grantRest_noV3 (t : w64) (rq : IRRModel) (o : Outcome) (r : RestM) :
    grantRest t rq false o r = r := by
  unfold grantRest; rw [if_neg (fun h' => Bool.false_ne_true h'.2)]

/-- **A revocation's no-lock fact** (T10 step 2, `LeaseRevoke`'s `kvPost` `N`): the outcome `o` left the
live set `T` and the rest buckets `rs` as they were (the lease not live). -/
def revokeNoEff (rq : IRRModel) (T : List w64) (rs : RestM) (o : Outcome) : Prop :=
  revokeIds rq true o T = T ∧ revokeRest T rq true o rs = rs

/-- An outcome that is not `.applied`: the identity. -/
theorem grantIds_not_applied (rq : IRRModel) (v3 : Bool) (o : Outcome) (L : List w64)
    (h : ∀ log' ns, o ≠ .applied log' ns) : grantIds rq v3 o L = L := by
  cases o with
  | rejected => exact grantIds_rejected _ _ _ _
  | applied log' ns => exact absurd rfl (h log' ns)

theorem grantRest_not_applied (t : w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (r : RestM)
    (h : ∀ log' ns, o ≠ .applied log' ns) : grantRest t rq v3 o r = r := by
  cases o with
  | rejected => exact grantRest_rejected _ _ _ _ _
  | applied log' ns => exact absurd rfl (h log' ns)

theorem grantIds_applied (rq : IRRModel) (g : LeaseGrantModel) (log' : mvcc.Log) (ns : Bool)
    (L : List w64) (hk : dispatchKind rq = .leaseGrant) (h : rq.leaseGrant = some g) :
    grantIds rq true (.applied log' ns) L = L ++ [g.id] := by
  unfold grantIds; rw [if_pos ⟨hk, rfl⟩, h]

theorem grantRest_applied (t : w64) (rq : IRRModel) (g : LeaseGrantModel) (log' : mvcc.Log)
    (ns : Bool) (r : RestM) (hk : dispatchKind rq = .leaseGrant) (h : rq.leaseGrant = some g) :
    grantRest t rq true (.applied log' ns) r = restGrantT g.id t r := by
  unfold grantRest; rw [if_pos ⟨hk, rfl⟩, h]

theorem grantRest_mem (t : w64) (rq : IRRModel) (v3 : Bool) (o : Outcome) (r : RestM) :
    (grantRest t rq v3 o r).mem = r.mem := by
  unfold grantRest; split
  · split <;> rfl
  · rfl

/-- **A grant's outcome is the lessor's verdict** (the lease-grant plan's Freeze, amendment (C),
the user's, 2026-11-03): for `rq` dispatched as the grant `g` with `v3`, the outcome `o` is
applied exactly when the chain `c` lets the grant through (`grantGoes`) and the lessor's condition
holds at the live set `T` (`grantIdsOk`); vacuous for any other request or without `v3`.
`dispatch.spec`'s and `Apply.spec`'s posts carry it, so the server's table (`dispatchTable`) follows
the live set (`grantIds`). -/
def grantOutOk (c : Chain) (rq : IRRModel) (v3 : Bool) (T : List w64) (o : Outcome) : Prop :=
  dispatchKind rq = .leaseGrant → v3 = true → ∀ g : LeaseGrantModel, rq.leaseGrant = some g →
    ((∃ l ns, o = .applied l ns) ↔ grantGoes c rq = true ∧ grantIdsOk T g.id g.ttl)

theorem grantOutOk_nonGrant (c : Chain) (rq : IRRModel) (v3 : Bool) (T : List w64) (o : Outcome)
    (h : dispatchKind rq ≠ .leaseGrant) : grantOutOk c rq v3 T o :=
  fun hk => absurd hk h

theorem grantOutOk_noV3 (c : Chain) (rq : IRRModel) (T : List w64) (o : Outcome) :
    grantOutOk c rq false T o :=
  fun _ h => absurd h Bool.false_ne_true

section replyRo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

omit sem in
/-- **A message content without unknown fields at its top level** (`levels`' first entry is the message's
own; its sub-messages' are not said). -/
def topUfNil (I : PbTypeC GF) (c : I.data.C) : Prop :=
  (I.data.levels c).head?.map Prod.snd = some []

/-- **An admin reply `resp` of the type `I`, frozen, unless the request failed** (`err ≠ nil`, and
then the reply is a typed nil, as `auth/store.go` and `apply/backend.go` return `nil, err`): its
`roC` at some content without unknown fields (`topUfNil`, 2026-12-22, #102: what a registered reply's
`send` needs, the server builds the reply itself; #81 R-W D8/D9, ledger 2026-12-05; here since D9's extension to `AuthStatus`,
whose triple in `applierTriples` names it; the error arm's `resp = null`: ledger 2026-12-05, (d)). -/
def adminRespRo (I : PbTypeC GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∨ ∃ c : I.data.C, I.data.roC resp c ∗ ⌜topUfNil I c⌝)

instance adminRespRo_persistent (I : PbTypeC GF) (resp : Loc) (err : GoInterface) :
    Persistent (adminRespRo I resp err) := by
  unfold adminRespRo; infer_instance

end replyRo

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-! ## The environment and the thread's resources -/

/-- **An off mode is the server's** (#89 1d.2): `M.isOn = false → M = .off` (named, so that tactics
which use every hypothesis, `word`, `simp_all`, leave it alone). -/
def offFixed (M : auth.AuthMode) : Prop := M.isOn = false → M = auth.AuthMode.off

/-- **A chain's environment** (strict M1, 2026-11-05: the frozen draft's `AEnvA`,
`notes/mvcc-api-clients/ServerSpecs.lean` §4, restated in place): the store handle `kv` the
backend's KV is and its name `γ` (mvcc's API), the server's names of the store's state `γs`
(`KVStoreCore.lean`), the raft witness of the logs `Nx` (the server's `kvNx`), the batch lock's
invariant per backend `Pk` (`Restore` replaces the backend) and the post-lock hook `f`, frozen, the
auth store's reader resource `RD` (see the file header); `γrev`, the ghost map of the revisions'
tokens the server's apply thread mints as the KV's log grows (the clients' `etcdRevToken`, the
vertical slice's unit V1: `InvRequest.lean`, `revTok`), which the apply package does not use; the
compaction permit `Cp` (the server's `crevOk`); the backend tie `BkTie` (abstract to the apply
package: the server's, that `B` is its current backend). -/
structure AEnv (GF : BundledGFunctors) where
  kv : GoInterface
  γ : MvccName
  γs : KVSNames
  Nx : mvcc.Log → IProp GF
  Pk : mvcc.KBReal → IProp GF
  f : GoFunc
  RD : IProp GF
  γrev : GName
  /-- the auth store's mode (2026-10-14, unit T1, a boolean; 2026-10-23, the auth plan's A0,
  `auth.AuthMode`): the auth store's contract's (`isAuthStore … E.authMode`); the auth layer's
  boolean mode (`Chain.auth E.authOn`) is `E.authOn`, whether it may refuse -/
  authMode : auth.AuthMode
  /-- (#89 1d.2, 2026-12-05) the server's off mode is `auth.AuthMode.off`, at fixed names: an off-mode
  store built at fresh names (`auth.AuthMode.offN γo`, its constructor's) reaches the server only
  through its contracts carried to `.off` (`isAuthStore_offN`), so the server's modes stay the three
  of before the payload; by computation for a literal mode -/
  authOff : offFixed authMode := by intro h; first | rfl | cases h
  /-- the apply thread's right to `ForceSnapshot` (D14i, 2026-10-17: the server's
  `s.forceDiskSnapshot`, which `ForceSnapshot` writes), threaded to the cluster methods -/
  FS : IProp GF
  /-- the apply thread's resources `ConsistentIndex` reads under (D14i: the server's apply
  protocol's state with the consistent index's owner share), lent out of the critical section's
  precondition (`ciSplit`), with the value `ConsistentIndex` returns under each (`ciC C x`: under
  `C` it returns `x`; C1's A2, 2026-10-28: the authenticate request's token index) -/
  ciC : IProp GF → w64 → Prop
  /-- (D22, 2026-10-23: the backend over every bucket) the apply thread's resource of the rest
  buckets and the cluster's in-memory members at their value (`RestModel.lean`): the cluster's
  `SetVersion` and `UpdateAttributes` change it (`isCluster`) -/
  RO : RestM → IProp GF
  /-- (D22, 2026-10-23) the write right of the writers the workload does not reach (the alarm
  store's, the auth store's, the lessor's, the cluster's `SetDowngradeInfo`); the server's is
  `False` -/
  RW : IProp GF
  /-- (D22 receiver epochs, S7b, 2026-10-23) the server's ghost variable of its current backend
  (`s.be`'s, `bemuP`), which the apply package does not use (as `γrev`) -/
  γbe : GName
  /-- (2026-12-05, `/version`'s item 1) the server's live flag (`bemuP`'s closed case: `true` once `Cleanup` closed
  the backend; the apply thread holds it whole at `false`, `srvBeOwn`), which the apply package does not use -/
  γlv : GName := 0
  /-- (d6 §13.10.4, B3, 2026-12-06) the lend token of the current backend's share (`kvBk` holds it): the server keeps the
  backend's other half in a share invariant (`srvShare`), whose lent arm is this token, so that the apply thread can
  take the whole share in its windows (`Restore`, the stop); one per backend (`AEnv.onBe` takes a fresh one). The apply
  package does not read it beyond `kvBk` -/
  γl : GName := 0
  /-- the compaction permit of a revision (the server's `crevOk`) -/
  Cp : Int → IProp GF
  /-- the backend tie (the server's: `B` is its current backend) -/
  BkTie : mvcc.KBReal → IProp GF
  /-- (C3's server stage, 2026-11-02) the cluster's compaction retention (`KVNames.cret`, which
  `srvKVInvsA` ties it to); the apply package does not use it -/
  cret : Nat := 0
  /-- (the lease-grant stage, B1, 2026-11-02) whether the cluster grants leases (`KVNames.lg`, which
  `srvKVInvsOff` ties it to): the per-request premise admits a grant only then (`rqOk`); the apply
  package does not read it until its chain passes it to `rqOk` (commit 4 of the lease-grant plan's
  last section; the lease-expiry plan's X7 option (iii), 2026-11-04: the field is the cluster's lease
  mode `lm`, `AEnv.lg` its grant flag) -/
  lm : lease.Mode := .none
  /-- (D11 (β′), ledger amendment 2, 2026-12-12) the gate of the auth store's admin writes (`isAuthStepsX`'s `G`,
  `AdminReq.gate`): `True` by default; the server's is `(KVNames.au = true)`, which `srvKVInvs` ties it to. Invariant
  I-L: with auth off at boot no admin write reaches the auth buckets. The apply package does not read it -/
  adminGate : Prop := True
  /-- (I-L; D67 lead 24, ledger 2026-12-13) the batch lock's view resource the cluster's saves update (the backend
  contract's `Pr`): `True` by default; the fresh server's is `srvPr` (the installed writer's), whose cluster writes come
  with `writerCluster_pre`'s one close (`restWrCl`). The apply package passes it to `isCluster` and nothing else -/
  PrB : mvcc.KBReal → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True)
  /-- (the lease-grant stage, 2.0, 2026-11-03) the ghost variable of the lessor's live set, whose
  halves the apply thread's image (`srvRest`) and its KV resources (`kvOwn`'s `leasesLive`) hold in
  a cluster that grants leases (`ltHalf`); unused otherwise -/
  γlt : GName := default
  /-- (auth-lease S4 item 7b, the applier at a window, 2026-11-17) the lessor window the apply thread's lease owner is
  in (`leasesLive`'s `lease.lessorUserW … E.win`): `none` (the default) outside the server's per-entry apply, which
  opens one per entry (`lease.win_push`) with the target items of the entry (`winTgt`); the other predicates do not
  read it -/
  win : Option lease.LWin := none
  /-- (item 7b) the server's token of the current window (`leasesLive` holds it at `win`, the end builder of
  `envAus` takes it to record the commit in the window: F4); `True` by default -/
  Wt : Option lease.LWin → IProp GF := fun _ => iprop(True)
  /-- (item 7b K1, 2026-11-17) the apply thread's share of the store's state `γs.st` (`kvOwn`'s `wStQ E.γs E.stq`):
  `½` (the default, `wSt`), or `¼` at the server, whose lessor tie holds the other quarter of its half -/
  stq : Qp := (1 : Qp).half
  /-- (d6 §13.12.5, step 5) the entry's target witness: what the end builder of `envAus` is given, beside `E.Nx`,
  for the log a non-empty commit makes, and what the chain's certificates (`certPre`, `certPreT`, `certPreW`) give
  with `E.Nx`. By default `E.Nx` (it adds nothing). The server's: a committed prefix with that model whose
  last entry is the next to apply (`srvNxT`), from which its end builder moves the link to the commit's target -/
  NxT : mvcc.Log → IProp GF := Nx
  /-- (lease timing S5 stage B, the claim tie's ghost, 2026-12-07) the ghost variable of the latest applied lease-primary
  claim (the server's `leaseClaimLatest`): half in the server's claim invariant (`srvLeaseClaimInv`), half the apply
  thread's (`claimHalf`), which `dispatch` lends the `LeasePrimaryApplier`'s methods (`lpOk`); unused otherwise -/
  γcl : GName := 0
  /-- (claim tie step 4, ledger 2026-12-08) the ghost of the current backend's claim key (`ApplyPhys.ck`): half in
  the backend's batch lock (`metaTMR`), half the apply thread's beside its half of `γcl` (`claimHalf`) -/
  γck : GName := 0
  /-- (claim tie step 4, G1(a) part 2, ledger 2026-12-08) the current backend's open-value keys' flag (`γB.okf`): the
  client's half the apply thread's, beside its half of `γck` (`claimHalf`), what the claim key's put takes -/
  γok : GName := 0
  /-- (the claim tie's ghost) what the `LeasePrimaryApplier`'s methods borrow beside the claim, at the backend the tie
  names (`lrOwn`): the server's reader slot of `s.bemu`, a thread token and its share of the current backend's ghost
  variable (`srvLR`), with its lease-primary facts; `True` by default -/
  LR : mvcc.KBReal → IProp GF := fun _ => iprop(True)
  /-- (lease stage B, #90 ruling 1, ledger 2026-12-08) the apply thread's half of the lessor's epoch, kept beside its
  half of the claim (`claimHalf`), which the `LeasePrimaryApplier`'s promotion moves (the server's `srvLessorEpoch`);
  (#90 r47, ledger 2026-12-09 r47) at the latest claim, which bounds the epoch; `True` by default -/
  LE : w64 → IProp GF := fun _ => iprop(True)
  /-- (S5c of the promise ghost, #90, ledger 2026-12-10 pg19) the evidence a lease-primary claim carries to the
  promotion: for the claim `c` the entry makes (`cl + 1`), naming `member`, applied while the lessor's live set is
  `T` (the rest buckets' half of `γlt`, `ltHalf`), what `ApplyLeasePrimary` promotes with (the server's `srvLPEv`:
  the claim's spend, the committed prefix through it, the live set within its lease table); `True` by default -/
  LPEv : w64 → w64 → List w64 → IProp GF := fun _ _ _ => iprop(True)
  /-- A restartable lessor can retain a member's claim across a crash.
  The caller supplies the action for its backend and its actual postcondition. -/
  lpRow : Option (w64 → GName → Nat → IProp GF) := none
  lpForce : w64 → w64 → mvcc.KBReal → IProp GF → IProp GF := fun _ _ _ _ => iprop(True)
  /-- (#90 S8c, 5e text 3, ledger pg68/pg70) the evidence an applied grant of `id` carries at the apply thread's claim
  `ε` (`grantEv`, `grantPre`), which `leLend`'s primary arm turns into the lessor's grant payload (the server's
  `srvGrantEv`); `True` by default -/
  GrantEv : w64 → Nat → IProp GF := fun _ _ => iprop(True)
  /-- (#90 S8c, ledger pg53 (B), pg68 (B′)) the evidence an applied grant of `id` at the request TTL `ttl` carries
  (`grantEv`), which `leLend`'s TTL conjunct turns into the lessor's TTL record (the server's `srvGrantTtlEv`); `True`
  by default -/
  GrantTtlEv : w64 → w64 → IProp GF := fun _ _ => iprop(True)
  /-- (#90 pg54, `leaseTTLsMt`, approved #84 7606839405) the cluster's minimum lease TTL (`LeaseTimeNames.mt`, every
  member's `minLeaseTTL`, `lease.minTTLCfg`), at which an applied grant's record TTL is `lease.grantTTL mt` of its
  request (`grantTTLMt`, `srvRestAt`'s `leaseTTLsMt`); the server's `ρ.rd.kv.lt.mt` -/
  mt : w64 := W64 2
  /-- The ordinary writer's transfer slot for lease-map transitions.
  Guarded writers pass the journal through the commit callback directly. -/
  rawTag : Option (GName × (List EntryModel → IProp GF)) := none

open Classical in
/-- The ordinary lease calls operate directly on the lease bucket.
Installed writers use separate calls with a close for the actual write. -/
def AEnv.legacyRO {GF : BundledGFunctors} (E : AEnv GF) : RestM → IProp GF :=
  if E.PrB = (fun _ _ => iprop(True)) then E.RO else fun _ => iprop(False)

theorem AEnv.legacyRO_eq {GF : BundledGFunctors} (E : AEnv GF)
    (h : E.PrB = (fun _ _ => iprop(True))) : E.legacyRO = E.RO := by
  unfold AEnv.legacyRO; rw [if_pos h]

theorem AEnv.legacyRO_installed {GF : BundledGFunctors} (E : AEnv GF)
    (h : E.PrB ≠ (fun _ _ => iprop(True))) : E.legacyRO = fun _ => iprop(False) := by
  unfold AEnv.legacyRO; rw [if_neg h]

/-- **The apply thread's ghost channel through a write's commit** (d6 a5 P1, round (B) B1, 2026-12-08; ledger "d6 a5
P1 (envAus argument)"): what the end builder of `envAus` takes from the commit's caller (`I x`) and gives back after
the commit of `pend` (`O pend x`). A KV applier gets `I x` from the hook's output through its contract
(`csContractK`) and hands the commit's `O pend x` to the contract's close. The apply package quantifies it; the server
instantiates it (`KChan.triv` until its link's channel is built). -/
structure KChan (GF : BundledGFunctors) where
  X : Type
  I : X → IProp GF
  O : List mvcc.Change → X → IProp GF
  /-- The batch lock supplies the other eighth for Compact. -/
  loan : Bool := false

/-- The channel that carries nothing. -/
abbrev KChan.triv : KChan GF := ⟨Unit, fun _ => iprop(True), fun _ _ => iprop(True), false⟩

/-- **The outcome fact a KV writer's close takes** (d6 round (B) B2, Finding 10, PROVISIONAL pending coordinator-E,
#84 7527653251): some outcome of the method's chain `c` on `rq` at `log`, lease-exact at the live set `T` when `lg`,
leaves the log `l`. Both branches of the close carry it: `l = log` with no commit (`Ch.I x` back), `l = commitLog log
pend` after the commit of `pend`. Without the lease part a leased put or transaction meets it vacuously (the backend
may reject it whatever the lease). -/
def closeOk (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64) (X : Outcome → Prop)
    (l : mvcc.Log) : Prop :=
  ∃ oc, chainStep backendStep c rq log oc ∧ X oc ∧ (lg = true → leaseExactL T rq log oc) ∧ oc.logAfter log = l

/-- **The KV writer's critical-section contract** (d6 Finding 4 closure (b) with (α), round (B) B1, 2026-12-08): the
hook's contract at the batch lock's invariant `P` and the hook `f`, whose close, given the hook's `Q`, hands out the
channel's input `Ch.I x` and takes back either that input (no commit) or the commit's output `Ch.O pend x` with the
outcome fact of the method's chain `c` on `rq` at `log`: some outcome of `chainStep backendStep c rq log` commits
`pend` (α). A component writer gets `csContractA` back by feeding `Ch.I x` to the close (`csContractK_to_A`). -/
def csContractK (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    (X : Outcome → Prop) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    -- (I-L; D67 step 3b, the chain) the hook's run lent `BL` (the backend's read: `mPre*` at `rtHeldBL`)
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗
    (Q -∗ ∃ x : Ch.X, Ch.I x ∗ (((Ch.I x ∗ ⌜closeOk c rq log lg T X log⌝) ∨ ∃ pend, Ch.O pend x ∗
      ⌜closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗ P ∗ Post)))

/-- `csContractK` with `v3`, else `Pre` alone (`cPre`'s KV form). -/
def cPreK (v3 : Bool) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    (X : Outcome → Prop) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  if v3 then csContractK Ch c rq log lg T X P f Pre Q Post BL else Pre

/-- `⅜`: the apply thread's share of the backend's claim-key ghost `γck` (lease timing stage B step 4, #84
7519754546; `claimHalf`). (2026-12-14: moved here from `InvUber.lean`, for `lpCl`.) -/
def claimFrac38 : Qp := ⟨3 / 8, by grind⟩

/-- I-L, I-B. (2026-12-14, the lease-primary claim's handoff, coordinator-E #84 7703922381, ledger 2026-12-14 "the
physical lease-primary claim at the processed prefix") **The lease-primary write's critical section after the hook**,
at the batch lock's invariant `P`, the backend `B`, the claim-key ghost `ck` and the claim `cl` the apply thread holds
(its `⅜` of `ck`, `claimHalf`): an accessor on the hook's `Q`, under the lock at the session `st`, given that `⅜` (given
back): the claim the hook keys see is `cl`, and it lends the hook keys' client half at `st`; after a put that replaces
only the claim key, by bytes whose claim is `cl + 1`, the hook keys at the new data and the `⅜` at `cl` move the claim
ghost to `cl + 1` (the `⅜` comes back there; the other shares, the batch lock's and the link's claim slot's, are the
accessor's maker's), and give some `Qd` and its close, which reads the `⅜` at `cl + 1` and gives back `P` and `Post`.
(The KV writer's close, `Q ={⊤}=∗ P ∗ Post`, would end the critical section before the put: `ApplyLeasePrimary` puts
the claim after the hook.) The claim `cl` is a parameter (#92 7705547907): the maker knows which claim of the applied
log it is, which the claim ghost alone does not tell apart before and after the put. -/
def lpCl (P : IProp GF) (Q Post : IProp GF) (B : mvcc.KBReal) (ck : GName) (cl : w64) : IProp GF :=
  iprop(∀ st : backend.BSess, backend.batchLocked B.γB B.P B.be st -∗ Q -∗
    dghostVar ck (DFrac.own claimFrac38) cl ={⊤}=∗
      ⌜claimOfP B.P st.S = cl⌝ ∗ backend.batchLocked B.γB B.P B.be st ∗ backend.hkOwn B.γB (backend.hkData B.P st.S) ∗
      dghostVar ck (DFrac.own claimFrac38) cl ∗
      ∀ v : GoString, ⌜claimNum (some v) = cl + W64 1⌝ -∗
        backend.hkOwn B.γB (backend.hkData B.P (claimPutS st.S v)) -∗
        dghostVar ck (DFrac.own claimFrac38) cl ={⊤}=∗
        dghostVar ck (DFrac.own claimFrac38) (cl + W64 1) ∗
        ∃ Qd : IProp GF, Qd ∗ (Qd -∗ dghostVar ck (DFrac.own claimFrac38) (cl + W64 1) ={⊤}=∗
          P ∗ Post ∗ dghostVar ck (DFrac.own claimFrac38) (cl + W64 1)))

/-- I-L, I-B. (2026-12-14, #84 7703922381) **The lease-primary write's contract**: the hook's `Pre` and run, and
`lpCl` in place of the KV writer's close. -/
def cPreLP (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF)
    (B : mvcc.KBReal) (ck : GName) (cl : w64) : IProp GF :=
  iprop(Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗ lpCl P Q Post B ck cl)

/-- I-L, I-B. (2026-12-14, #84 7703922381) **The write contract `kvOwnPre` holds, by request kind**: `cPreLP` for a
`LeasePrimary` request with `v3`, else `cPreK`. -/
def cPreKL (v3 : Bool) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    (X : Outcome → Prop) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (B : mvcc.KBReal) (ck : GName) (cl : w64) : IProp GF :=
  if v3 = true ∧ dispatchKind rq = .leasePrimary then cPreLP P f Pre Q Post BL B ck cl
  else cPreK v3 Ch c rq log lg T X P f Pre Q Post BL

/-- `cPreKL` away from `LeasePrimary` is `cPreK`. -/
theorem cPreKL_nonLP {BL : Loc → backend.RView → IProp GF} (v3 : Bool) (Ch : KChan GF) (c : Chain) (rq : IRRModel)
    (log : mvcc.Log) (lg : Bool) (T : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (B : mvcc.KBReal) (ck : GName) (cl : w64) (h : dispatchKind rq ≠ .leasePrimary) :
    cPreKL v3 Ch c rq log lg T X P f Pre Q Post BL B ck cl = cPreK v3 Ch c rq log lg T X P f Pre Q Post BL := by
  unfold cPreKL; rw [if_neg (fun h' => h h'.2)]

/-- `cPreKL` without `v3` is `Pre`. -/
theorem cPreKL_false {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel)
    (log : mvcc.Log) (lg : Bool) (T : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (B : mvcc.KBReal) (ck : GName) (cl : w64) :
    cPreKL false Ch c rq log lg T X P f Pre Q Post BL B ck cl = Pre := by
  unfold cPreKL cPreK; simp

/-- `cPreKL` at `LeasePrimary` with `v3` is `cPreLP`. -/
theorem cPreKL_lp {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel)
    (log : mvcc.Log) (lg : Bool) (T : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (B : mvcc.KBReal) (ck : GName) (cl : w64) (h : dispatchKind rq = .leasePrimary) :
    cPreKL true Ch c rq log lg T X P f Pre Q Post BL B ck cl = cPreLP P f Pre Q Post BL B ck cl := by
  unfold cPreKL; rw [if_pos ⟨rfl, h⟩]

/-- **An outcome of the capped layer's inner chain is one of the layer's**, for a request the layer does not
always refuse and (#89 step 3), for a transaction that fits, the capped applier does not refuse it (`hq`: its `Cost` is
not positive). -/
theorem chainStep_capped_inner (c : Chain) (rq : IRRModel) (log : mvcc.Log) (oc : Outcome)
    (hk : cappedRejects (dispatchKind rq) = false) (hq : rqTxnFits rq → cappedRejectsRq rq = false)
    (h : chainStep backendStep c rq log oc) : chainStep backendStep (.capped c) rq log oc := by
  simp only [chainStep, hk, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨Or.inr h, fun hf => by simp only [hq hf, Bool.false_eq_true, ↓reduceIte]; exact h⟩
  · exact h

/-- A layer's rejection gives the outcome fact at the log kept. -/
theorem closeOk_rejected (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64) {X : Outcome → Prop}
    (r : RejectKind) (hr : r ≠ .backend) (h : chainStep backendStep c rq log (.rejected r))
    (hX : X (.rejected r) := by trivial) : closeOk c rq log lg T X log :=
  ⟨.rejected r, h, hX, fun _ => leaseExactL_rejected T rq log r hr, rfl⟩

/-- **A request the backend leaves alone has the outcome fact at the log kept, through any chain**: a backend outcome
`bo` keeping the log (lease-exact where asked) is passed on by every layer, or a layer rejects. -/
theorem closeOk_of_backend (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64) (bo : Outcome)
    (hb : backendStep rq log bo) (hl : bo.logAfter log = log) (he : lg = true → leaseExactL T rq log bo) :
    ∀ c : Chain, closeOk c rq log lg T (fun _ => True) log
  | .backend => ⟨bo, hb, trivial, he, hl⟩
  | .corrupt c => by
      by_cases hk : corruptRejects (dispatchKind rq) = true
      · exact closeOk_rejected _ rq log lg T .corrupt (by decide) (by simp only [chainStep, hk, ↓reduceIte])
      · obtain ⟨oc, h1, h2⟩ := closeOk_of_backend rq log lg T bo hb hl he c
        exact ⟨oc, by simp only [chainStep, hk, Bool.false_eq_true, ↓reduceIte]; exact h1, h2⟩
  | .capped c => by
      by_cases hk : cappedRejects (dispatchKind rq) = true
      · exact closeOk_rejected _ rq log lg T .noSpace (by decide) (by simp only [chainStep, hk, ↓reduceIte])
      · have hk' : cappedRejects (dispatchKind rq) = false := by simpa using hk
        by_cases hq : rqTxnFits rq → cappedRejectsRq rq = false
        · obtain ⟨oc, h1, h2⟩ := closeOk_of_backend rq log lg T bo hb hl he c
          exact ⟨oc, chainStep_capped_inner c rq log oc hk' hq h1, h2⟩
        · -- (#89 step 3) a transaction that fits, with a put: refused
          have hf : rqTxnFits rq ∧ cappedRejectsRq rq = true := by
            by_cases hf : rqTxnFits rq
            · refine ⟨hf, ?_⟩
              cases h : cappedRejectsRq rq
              · exact absurd (fun _ => h) hq
              · rfl
            · exact absurd (fun h => absurd h hf) hq
          have ht : dispatchKind rq = .txn := by
            by_cases hne : dispatchKind rq = .txn
            · exact hne
            · have := cappedRejectsRq_of_ne_txn hk' hne; rw [hf.2] at this; cases this
          exact closeOk_rejected _ rq log lg T .noSpace (by decide) (by simp [chainStep, ht, hf.2, cappedRejects])
  | .auth on c => by
      obtain ⟨oc, h1, h2⟩ := closeOk_of_backend rq log lg T bo hb hl he c
      refine ⟨oc, ?_, h2⟩
      simp only [chainStep]
      split
      · exact Or.inr h1
      · exact h1
  | .quota c => by
      obtain ⟨oc, h1, h2⟩ := closeOk_of_backend rq log lg T bo hb hl he c
      exact ⟨oc, Or.inl h1, h2⟩

/-- A request neither a put, a transaction, a delete, a revocation nor an empty one: its backend outcome keeps the log
(`backendStep`'s last arms), so the outcome fact at the log kept holds through any chain. -/
theorem closeOk_keep (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    (hb : backendStep rq log (.applied log false)) (hp : dispatchKind rq ≠ .put) (ht : dispatchKind rq ≠ .txn) :
    closeOk c rq log lg T (fun _ => True) log :=
  closeOk_of_backend rq log lg T _ hb rfl (fun _ => leaseExactL_other T rq log _ hp ht) c

/-- An admin request (`adminKindOk`) leaves the KV: the outcome fact at the log kept, through any chain. -/
theorem closeOk_admin (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    (hadm : adminKindOk rq) : closeOk c rq log lg T (fun _ => True) log := by
  have h : backendStep rq log (.applied log false) ∧ dispatchKind rq ≠ .put ∧ dispatchKind rq ≠ .txn := by
    unfold adminKindOk at hadm
    unfold backendStep
    cases hk : dispatchKind rq <;> simp only [hk] at hadm ⊢ <;> first | exact hadm.elim | simp
  exact closeOk_keep c rq log lg T h.1 h.2.1 h.2.2

open Iris.ProofMode in
/-- A component writer's contract from the KV writer's: the close fed its own input, with the outcome fact at the log
kept (`hkeep`: a rejection, or a request that leaves the KV). -/
theorem csContractK_to_A {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (hkeep : closeOk c rq log lg T X log) :
    csContractK Ch c rq log lg T X P f Pre Q Post BL ⊢ srvApi.csContractA P f Pre Q Post BL := by
  unfold csContractK srvApi.csContractA
  iintro ⟨HPre, Htr, Hcl⟩
  iframe HPre Htr
  iintro HQ
  icases Hcl $$ HQ with ⟨%x, Hx, Hcl⟩
  iapply Hcl
  ileft; iframe Hx; ipureintro; exact hkeep

open Iris.ProofMode in
/-- `cPreK` gives `cPre` (`csContractK_to_A`). -/
theorem cPreK_to_cPre {BL : Loc → backend.RView → IProp GF} (v3 : Bool) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool)
    (T : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (hkeep : v3 = true → closeOk c rq log lg T X log) :
    cPreK v3 Ch c rq log lg T X P f Pre Q Post BL ⊢ cPre v3 P f Pre Q Post BL := by
  unfold cPreK cPre
  cases v3
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [↓reduceIte]; exact csContractK_to_A Ch c rq log lg T P f Pre Q Post (hkeep rfl)

open Iris.ProofMode in
/-- `cPreK`'s `Pre` (the contract dropped). -/
theorem cPreK_pre {BL : Loc → backend.RView → IProp GF} (v3 : Bool) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool)
    (T : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) :
    cPreK v3 Ch c rq log lg T X P f Pre Q Post BL ⊢ Pre := by
  unfold cPreK
  cases v3
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [↓reduceIte]; unfold csContractK; iintro ⟨H, -⟩; iexact H

open Iris.ProofMode in
/-- At the trivial channel, the KV writer's contract is the component writer's. -/
theorem csContractK_triv {BL : Loc → backend.RView → IProp GF} (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64) {X : Outcome → Prop}
    (P : IProp GF)
    (f : GoFunc) (Pre Q Post : IProp GF) :
    srvApi.csContractA P f Pre Q Post BL ⊢ csContractK KChan.triv c rq log lg T X P f Pre Q Post BL := by
  unfold csContractK srvApi.csContractA
  iintro ⟨HPre, Htr, Hcl⟩
  iframe HPre Htr
  iintro HQ
  iexists ()
  isplitr
  · itrivial
  iintro -
  iapply Hcl $$ HQ

open Iris.ProofMode in
/-- `cPre` gives `cPreK` at the trivial channel. -/
theorem cPreK_triv {BL : Loc → backend.RView → IProp GF} (v3 : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) :
    cPre v3 P f Pre Q Post BL ⊢ cPreK v3 KChan.triv c rq log lg T X P f Pre Q Post BL := by
  unfold cPreK cPre
  cases v3
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [↓reduceIte]; exact csContractK_triv c rq log lg T P f Pre Q Post

/-- `closeOk` at another chain and live set, every outcome fact of the second giving the first's. -/
theorem closeOk_mono {c c' : Chain} {rq : IRRModel} {log : mvcc.Log} {lg lg' : Bool} {T T' : List w64}
    {X X' : Outcome → Prop}
    (h : ∀ oc, chainStep backendStep c' rq log oc → X' oc → (lg' = true → leaseExactL T' rq log oc) →
      chainStep backendStep c rq log oc ∧ X oc ∧ (lg = true → leaseExactL T rq log oc))
    {l : mvcc.Log} : closeOk c' rq log lg' T' X' l → closeOk c rq log lg T X l := by
  rintro ⟨oc, h1, hx, h2, h3⟩
  obtain ⟨h1', hx', h2'⟩ := h oc h1 hx h2
  exact ⟨oc, h1', hx', h2', h3⟩

open Iris.ProofMode in
/-- **A layer passes the contract on to its inner chain** `c'` (as `certPre_mono`), and the contract moves to another
live set (`lg' T'`): every outcome fact of the inner chain at `lg' T'` is one of the layer's at `lg T`. -/
theorem csContractK_monoX {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c c' : Chain) (rq : IRRModel) (log : mvcc.Log) (lg lg' : Bool)
    (T T' : List w64) (X X' : Outcome → Prop) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (h : ∀ oc, chainStep backendStep c' rq log oc → X' oc → (lg' = true → leaseExactL T' rq log oc) →
      chainStep backendStep c rq log oc ∧ X oc ∧ (lg = true → leaseExactL T rq log oc)) :
    csContractK Ch c rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c' rq log lg' T' X' P f Pre Q Post BL := by
  unfold csContractK
  iintro ⟨HPre, Htr, Hcl⟩
  iframe HPre Htr
  iintro HQ
  icases Hcl $$ HQ with ⟨%x, Hx, Hcl⟩
  iexists x
  iframe Hx
  iintro Hr
  iapply Hcl
  icases Hr with (⟨Hx, %Hoc⟩ | ⟨%pend, Ho, %Hoc⟩)
  · ileft; iframe Hx; ipureintro; exact closeOk_mono h Hoc
  · iright; iexists pend; iframe Ho; ipureintro; exact closeOk_mono h Hoc

/-- `csContractK_monoX` at the same outcome fact. -/
theorem csContractK_monoL {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c c' : Chain) (rq : IRRModel) (log : mvcc.Log) (lg lg' : Bool)
    (T T' : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (h : ∀ oc, chainStep backendStep c' rq log oc → (lg' = true → leaseExactL T' rq log oc) →
      chainStep backendStep c rq log oc ∧ (lg = true → leaseExactL T rq log oc)) :
    csContractK Ch c rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c' rq log lg' T' X P f Pre Q Post BL :=
  csContractK_monoX Ch c c' rq log lg lg' T T' X X P f Pre Q Post (fun oc h1 hx h2 =>
    ⟨(h oc h1 h2).1, hx, (h oc h1 h2).2⟩)

/-- `csContractK_monoL` at the same live set. -/
theorem csContractK_mono {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c c' : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (h : ∀ oc, chainStep backendStep c' rq log oc → chainStep backendStep c rq log oc) :
    csContractK Ch c rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c' rq log lg T X P f Pre Q Post BL :=
  csContractK_monoL Ch c c' rq log lg lg T T P f Pre Q Post (fun oc h1 h2 => ⟨h oc h1, h2⟩)

/-- **The contract at any live set, for a request whose outcomes `leaseExactL` does not read** (neither a put nor a
transaction: `leaseExactL_other`). -/
theorem csContractK_relive {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg lg' : Bool)
    (T T' : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (hp : dispatchKind rq ≠ .put) (ht : dispatchKind rq ≠ .txn) :
    csContractK Ch c rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c rq log lg' T' X P f Pre Q Post BL :=
  csContractK_monoL Ch c c rq log lg lg' T T' P f Pre Q Post (fun oc h1 _ =>
    ⟨h1, fun _ => leaseExactL_other T rq log oc hp ht⟩)

theorem csContractK_auth {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool)
    (T : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) :
    csContractK Ch (.auth on c) rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c rq log lg T X P f Pre Q Post BL :=
  csContractK_mono Ch _ c rq log lg T P f Pre Q Post (fun oc h => by simp only [chainStep]; split <;> simp [h])

theorem csContractK_quota {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) :
    csContractK Ch (.quota c) rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c rq log lg T X P f Pre Q Post BL :=
  csContractK_mono Ch _ c rq log lg T P f Pre Q Post (fun _ h => Or.inl h)

theorem csContractK_capped {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (hk : cappedRejects (dispatchKind rq) = false)
    (hq : rqTxnFits rq → cappedRejectsRq rq = false) :
    csContractK Ch (.capped c) rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c rq log lg T X P f Pre Q Post BL :=
  csContractK_mono Ch _ c rq log lg T P f Pre Q Post (fun oc h => chainStep_capped_inner c rq log oc hk hq h)

theorem csContractK_corrupt {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (hk : corruptRejects (dispatchKind rq) = false) :
    csContractK Ch (.corrupt c) rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c rq log lg T X P f Pre Q Post BL :=
  csContractK_mono Ch _ c rq log lg T P f Pre Q Post (fun oc h => by
    simp only [chainStep, hk, Bool.false_eq_true, ↓reduceIte]; exact h)

omit package_sem in
/-- **Whether the cluster grants leases** (the lease-expiry plan's X7 option (iii), 2026-11-04: until
then the field `lg`): its lease mode is not `none`. -/
@[reducible] def AEnv.lg (E : AEnv GF) : Bool := decide (E.lm ≠ .none)

omit package_sem in
theorem AEnv.lg_eq (E : AEnv GF) : E.lg = decide (E.lm ≠ .none) := rfl

omit package_sem in
theorem AEnv.lm_of_lg_false {E : AEnv GF} (h : E.lg = false) : E.lm = .none := by
  simpa [AEnv.lg_eq] using h
omit package_sem in
theorem AEnv.lm_of_lg_true {E : AEnv GF} (h : E.lg = true) : E.lm ≠ .none := by
  simpa [AEnv.lg_eq] using h
omit package_sem in
theorem AEnv.lg_false_of_lm {E : AEnv GF} (h : E.lm = .none) : E.lg = false := by
  simp [AEnv.lg_eq, h]
omit package_sem in
theorem AEnv.lg_true_of_lm {E : AEnv GF} (h : E.lm ≠ .none) : E.lg = true := by
  simpa [AEnv.lg_eq] using h

/-- Whether the auth store may refuse (`Chain.auth E.authOn`; until the auth plan's A0 a field):
`false` exactly in the mode `off`. -/
def AEnv.authOn (E : AEnv GF) : Bool := E.authMode.isOn

theorem AEnv.authOn_eq (E : AEnv GF) : E.authOn = E.authMode.isOn := rfl

/-- With auth off, the mode is `off` (revoke-open review round 1, NIT 3.3, 2026-11-06: until then a
conjunct of the revocation's bundle). -/
theorem AEnv.authMode_off_of_authOn (E : AEnv GF) (h : E.authOn = false) :
    E.authMode = auth.AuthMode.off :=
  E.authOff h

omit package_sem in
/-- An off mode of the server is at the fixed names (`authOff`). -/
theorem AEnv.offN_default (E : AEnv GF) {γo : auth.OffNames} (h : E.authMode = .offN γo) :
    γo = default := by
  have h2 := E.authOff (by simp [h])
  rw [h] at h2
  cases h2; rfl

/-- **The apply thread's half of the lessor's live set `L`** (the lease-grant stage, 2.0,
2026-11-03): in a cluster that grants leases (`E.lg`), half of `E.γlt` at `L`; `True` otherwise
(`ltHalf_false`). Its two holders tie the image's lease records to the lessor's live set. -/
def ltHalf (E : AEnv GF) (L : List w64) : IProp GF :=
  if E.lg then ghostVar E.γlt (1 : Qp).half L else iprop(True)

theorem ltHalf_false (E : AEnv GF) (L : List w64) (h : E.lg = false) :
    ltHalf E L = iprop(True) := by
  unfold ltHalf; rw [h]; rfl

open Iris.ProofMode in
/-- The two halves agree (in a cluster that grants leases). -/
theorem ltHalf_agree (E : AEnv GF) (L T : List w64) (h : E.lg = true) :
    ltHalf E L ∗ ltHalf E T ⊢ ⌜L = T⌝ := by
  unfold ltHalf; simp only [h, ↓reduceIte]
  iintro ⟨H1, H2⟩
  ihave %Heq := ghostVar_agree E.γlt L (1 : Qp).half T (1 : Qp).half $$ H1 H2
  ipureintro; exact Heq

open Iris.ProofMode in
/-- The two halves together update the live set. -/
theorem ltHalf_update (E : AEnv GF) (L T L' : List w64) :
    ⊢ ltHalf E L -∗ ltHalf E T ==∗ ltHalf E L' ∗ ltHalf E L' := by
  unfold ltHalf
  cases h : E.lg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - !>
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    exact ghostVar_update_halves (GF := GF) L' E.γlt L T

/-- **The apply thread's half of the ids the lessor ever had, `U`** (the lease-expiry plan's E3 (c),
2026-11-05): in a cluster that grants leases (`E.lg`), `lease.leaseEver (mvccLeases E.γ) U`; `True`
otherwise. `dispatch` and `Apply` take it and give it back with an applied grant's id added
(`grantIds`). -/
def everOwn (E : AEnv GF) (U : List w64) : IProp GF :=
  if E.lg then lease.leaseEver (mvccLeases E.γ) U else iprop(True)

omit package_sem in
theorem everOwn_false (E : AEnv GF) (U : List w64) (h : E.lg = false) :
    everOwn E U = iprop(True) := by
  unfold everOwn; rw [h]; rfl

omit package_sem in
theorem everOwn_true (E : AEnv GF) (U : List w64) (h : E.lg = true) :
    everOwn E U = lease.leaseEver (mvccLeases E.γ) U := by
  unfold everOwn; rw [h]; rfl

omit package_sem in
theorem everOwn_of_lg (E : AEnv GF) (U : List w64) (h : E.lg = true) :
    everOwn E U ⊢ lease.leaseEver (mvccLeases E.γ) U := by
  rw [everOwn_true E U h]

omit package_sem in
theorem everOwn_to_lg (E : AEnv GF) (U : List w64) (h : E.lg = true) :
    lease.leaseEver (mvccLeases E.γ) U ⊢ everOwn E U := by
  rw [everOwn_true E U h]

/-- **A request's grant id is new to `U`, unless the lessor is monotone** (E3 (c); persistent):
for a request dispatched as the grant `g`, the lessor monotone or `g.id ∉ U` (what
`lease.lessor.Grant.spec` takes); nothing for another kind. -/
def grantFresh (E : AEnv GF) (rq : IRRModel) (U : List w64) : IProp GF :=
  iprop(□ (⌜dispatchKind rq = .leaseGrant⌝ → ∀ g : LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ →
    lease.lessorModeIs (mvccLeases E.γ) true ∨ ⌜g.id ∉ U⌝))

instance grantFresh_persistent (E : AEnv GF) (rq : IRRModel) (U : List w64) :
    Persistent (grantFresh (GF := GF) E rq U) := by
  unfold grantFresh; infer_instance

omit package_sem in
open Iris.ProofMode in
theorem grantFresh_of_not_grant (E : AEnv GF) (rq : IRRModel) (U : List w64)
    (h : dispatchKind rq ≠ .leaseGrant) : ⊢ grantFresh (GF := GF) E rq U := by
  iunfold grantFresh
  iintro !> %hk
  exact absurd hk h

/-- **A fresh response header's four id fields owned** (2.11a, 2026-11-03): `ClusterId`, `MemberId`,
`RaftTerm`, `LeaderId` at the header `h`, any values (`txn.respHdrOwn`'s body). -/
def hdrFields (h : Loc) : IProp GF :=
  iprop(∃ (c m t l : w64),
    structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦ c ∗
    structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦ m ∗
    structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦ t ∗
    structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦ l)

/-- **The lessor window's target for `rq` at `log`** (auth-lease S4 item 7b, the applier at a window, 2026-11-17): in
a window `(s, T)`, every outcome of the backend lease-exact at the live set `L` leaves the item map `T` (the server
opens the window at the item map after the entry); `True` with no window. -/
def winTgt (w : Option lease.LWin) (rq : IRRModel) (log : mvcc.Log) (L : List w64) : Prop :=
  ∀ (s : Nat) (T : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64), w = some (s, T) →
    ∀ oc, backendStep rq log oc → leaseExactL L rq log oc →
      T = mvcc.leaseItemsOf (mvcc.stateAfter (oc.logAfter log))

theorem winTgt_none (rq : IRRModel) (log : mvcc.Log) (L : List w64) : winTgt none rq log L := by
  intro s T h; cases h

/-- Condition for the untagged gate to supply the raw update right.
Tagged ordinary servers instead use the writer gate in `domainGateAt`. -/
def rawDomain (E : AEnv GF) : Prop :=
  E.lpRow = none ∨ E.PrB = fun _ _ => iprop(True)

def domainGate (E : AEnv GF) : IProp GF :=
  iprop(⌜rawDomain E⌝ -∗ lease.domainOwn (mvccLeases E.γ))

def domainGateAt (E : AEnv GF) (L : List w64) : IProp GF :=
  match E.rawTag with
  | none => domainGate E
  | some (δ,W) => leaseTags.gate δ W L

def liveHalf (E : AEnv GF) (L : List w64) : IProp GF :=
  iprop(ltHalf E L ∗ domainGateAt E L)

open Iris.ProofMode in
theorem liveHalf_raw (E : AEnv GF) (L : List w64) (h : E.rawTag = none) :
    ltHalf E L ∗ lease.leaseRevokers (mvccLeases E.γ) L ⊢
      liveHalf E L ∗ lease.leaseHandles (mvccLeases E.γ) L := by
  simp only [liveHalf, lease.leaseRevokers, domainGateAt, h, domainGate]
  iintro ⟨Hl,Hh,Hd⟩; iframe Hl Hh; iintro -; iexact Hd

open Iris.ProofMode in
theorem domainGate_empty (E : AEnv GF) (h : ¬ rawDomain E) :
    ⊢ domainGate E := by
  unfold domainGate; iintro %hr; contradiction

/-- The backend chooses the result of the physical write and joins
it with the result of the atomic domain change on success. -/
def domainPlan (E : AEnv GF) (T : List w64) (ok : Prop) (L : List w64)
    (Close : IProp GF → IProp GF) (Post : IProp GF) : IProp GF := by
  classical
  exact iprop(domainGateAt E T -∗ ∃ (D : Option (IProp GF)) (X : IProp GF),
    lease.domainPre D (mvccLeases E.γ) L ok ∗ (⌜ok⌝ -∗ Close X) ∗
    (lease.domainPost D (mvccLeases E.γ) -∗ domainGateAt E (if ok then L else T) ∗ (X -∗ Post)))

open Iris.ProofMode in
theorem domainPlan_raw (E : AEnv GF) (T : List w64) (ok : Prop) (L : List w64)
    (Close : IProp GF → IProp GF) (Post : IProp GF) (h : rawDomain E) (ht : E.rawTag = none) :
    (⌜ok⌝ -∗ Close Post) ⊢ domainPlan E T ok L Close Post := by
  simp only [domainPlan, domainGateAt, ht, domainGate]
  iintro H Hg
  ihave Hd := Hg $$ %h
  iexists none,Post
  simp only [lease.domainPost,Option.getD_none,lease.domainPre]
  iframe Hd H
  iintro Hd; isplitl [Hd]
  · iintro -; iexact Hd
  iintro H; iexact H

/-- **`leasesLive` at the live set `T`** (auth-lease S3a2, Draft §1): the lease owner's resource at `T`, every
lease of `s` in `T`, the apply thread's half of `T` (`leasesLive_iff_at`). -/
def leasesLiveAt (E : AEnv GF) (s : List EtcdKv) (T : List w64) : IProp GF :=
  iprop(txn.leasesKnown T s ∗ lease.lessorUserW (mvccLeases E.γ) T (mvcc.leaseItemsOf s) E.win ∗ liveHalf E T ∗
    E.Wt E.win)

/-- **The live leases of the state `s`** (2026-10-13, unit 8 of the backend): the lease owner's
resource at some live set `L` (its half of the lessor's live set, a reader slot of its lock) of
which every lease of `s` is; (unit T3, L2b, 2026-10-25) its item map `s`'s (each key's lease, the
lessor's `itemMap` and the leases' item sets); (the lease-grant stage, 2.0) the apply thread's half
of the live set (`ltHalf`). Strict M1: at the store's lessor names `mvccLeases E.γ`. -/
def leasesLive (E : AEnv GF) (s : List EtcdKv) : IProp GF :=
  iprop(∃ L : List w64, txn.leasesKnown L s ∗ lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf s) E.win ∗
    liveHalf E L ∗ E.Wt E.win)

open Iris.ProofMode in
/-- (S5 step 5b of the promise ghost, ledger 2026-12-10 pg16) The owner's half of the live set, lent out of
`leasesLive` (what `dispatch` lends `ApplyLeasePrimary`, `lpOk`). -/
theorem leasesLive_liveList (E : AEnv GF) (s : List EtcdKv) :
    leasesLive E s ⊢ ∃ L : List w64, lease.leaseLiveList (mvccLeases E.γ) (1 : Qp).half L ∗
      (lease.leaseLiveList (mvccLeases E.γ) (1 : Qp).half L -∗ leasesLive E s) := by
  unfold leasesLive lease.lessorUserW lease.leaseOwnW lease.leaseLiveList
  iintro ⟨%L, Hk, ⟨⟨Hf, Hc⟩, Hrd, Hrv⟩, Hlt, Hw⟩
  iexists L
  isplitl [Hf]
  · iexact Hf
  iintro Hf
  iexists L
  iframe

open Iris.ProofMode in
/-- (S5c of the promise ghost, ledger 2026-12-10 pg19) The owner's half of the live set, lent out of `leasesLive`,
at the apply thread's live set `T` in a cluster that grants leases (`ltHalf_agree`). -/
theorem leasesLive_liveList_lt (E : AEnv GF) (s : List EtcdKv) (T : List w64) :
    leasesLive E s ∗ ltHalf E T ⊢ ∃ L : List w64, ⌜E.lg = true → L = T⌝ ∗
      lease.leaseLiveList (mvccLeases E.γ) (1 : Qp).half L ∗
      (lease.leaseLiveList (mvccLeases E.γ) (1 : Qp).half L -∗ leasesLive E s) ∗ ltHalf E T := by
  unfold leasesLive lease.lessorUserW lease.leaseOwnW lease.leaseLiveList
  iintro ⟨⟨%L, Hk, ⟨⟨Hf, Hc⟩, Hrd, Hrv⟩, Hlt, Hw⟩, HT⟩
  iexists L
  have hag : ltHalf E L ∗ ltHalf E T ⊢ ⌜E.lg = true → L = T⌝ ∗ ltHalf E L ∗ ltHalf E T := by
    unfold ltHalf
    cases hg : E.lg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨-, -⟩
      isplitr
      · ipureintro; intro h; cases h
      isplitl <;> itrivial
    · simp only [↓reduceIte]
      iintro ⟨H1, H2⟩
      icombine H1 H2 gives %Hv
      iframe H1 H2
      ipureintro; exact fun _ => Hv.2
  iunfold liveHalf at Hlt
  icases Hlt with ⟨Hlt, Hg⟩
  ihave ⟨%Heq, Hlt, HT⟩ := hag $$ [$Hlt $HT]
  isplitr
  · ipureintro; exact Heq
  isplitl [Hf]
  · iexact Hf
  iframe HT
  iintro Hf
  iexists L
  iunfold liveHalf; iframe

open Iris.ProofMode in
/-- `leasesLive` is `leasesLiveAt` at some live set. -/
theorem leasesLive_iff_at (E : AEnv GF) (s : List EtcdKv) :
    leasesLive E s ⊣⊢ ∃ T, leasesLiveAt E s T := by
  unfold leasesLive leasesLiveAt; exact .rfl

/-- **The builders the chain uses** (persistent; in `backendOptsOk`'s KV clause; the draft's
`envAus`): `kvAus.law`'s apply-thread conjuncts at `E.Nx`/`E.Cp`, and (strict M1, 2026-11-05, the
migration's choice: the KV methods' floor `floorOkO`, which the sole writer's pin gave until M1)
the writer's floor: its log extends every floor `kvLogLb E.γs F` (`KVStoreCore.writer_floor`).
(R8, 2026-11-07) The writer's facts include a floor of its log, `kvLogLb E.γs log`, as
`KVStoreCore.writer_facts` gives, and the witness persistent (the server's `kvNx` is) (for
`newHeader`'s, so the lease responses' headers, `grantHdr`, whose `srvRevLb` needs both).
(Auth-lease S4 item 7b, F4) The end builder takes the window token `E.Wt w`, the lessor's witness at `w` for the items
after the commit and, for a commit that changes the log (`pend ≠ []`), that they are the window's target; an empty
commit leaves the log, so the window has nothing to record (a context error's commit, before the backend runs).
(d6 §13.12.5) and, for a non-empty commit, the entry's target witness `E.NxT`.
(d6 a5 P1, round (B) B1, 2026-12-08) The end builder takes the channel's input `Ch.I x` and gives its output
`Ch.O pend x` with the commit (`KChan`). -/
def envAus (E : AEnv GF) (Ch : KChan GF) : IProp GF :=
  iprop(□ (∀ log c (X : IProp GF), wStQ E.γs E.stq log c -∗ (wStQ E.γs E.stq log c -∗ X) -∗
        auBegin E.γ (stAt log c) X) ∗
    □ (∀ log c (X : IProp GF), wStQ E.γs E.stq log c -∗ (wStQ E.γs E.stq log c -∗ X) -∗
        auRead E.γ (fun σ => iprop(⌜σ = stAt log c⌝ ∗ X))) ∗
    □ (∀ log c pend (w : Option lease.LWin) (x : Ch.X), wStQ E.γs E.stq log c -∗ E.Wt w -∗ Ch.I x -∗
        E.Nx (mvcc.commitLog log pend) -∗ (⌜pend ≠ []⌝ -∗ E.NxT (mvcc.commitLog log pend)) -∗
        ⌜pend ≠ [] → ∀ (s : Nat) (T : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64), w = some (s, T) →
          T = mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog log pend))⌝ -∗
        lease.winWit (mvccLeases E.γ) w (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog log pend))) -∗
        auEnd E.γ (stAt log c) pend iprop(wStQ E.γs E.stq (mvcc.commitLog log pend) c ∗ E.Wt w ∗ Ch.O pend x)) ∗
    □ (∀ log c (rev : w64), ⌜sint.Z rev < log.length⌝ → wStQ E.γs E.stq log c -∗ crOwn E.γs c -∗
        E.Cp (sint.Z rev) -∗ auCompact E.γ rev (fun σ => iprop(⌜σ = stAt log c⌝ ∗
          wStQ E.γs E.stq log (cmpRevAfter c rev) ∗ crOwn E.γs (cmpRevAfter c rev)))) ∗
    □ (∀ log c, wStQ E.γs E.stq log c ={⊤}=∗ wStQ E.γs E.stq log c ∗ kvLogLb E.γs log ∗ □ E.Nx log ∗
        ⧖ (mvcc.logCh log) ∗ ⌜MvccReachable (stAt log c) ∧ log.length + 3 ≤ 2 ^ 63⌝) ∗
    □ (∀ log c F, wStQ E.γs E.stq log c -∗ kvLogLb E.γs F ={⊤}=∗ wStQ E.γs E.stq log c ∗ ⌜F <+: log⌝))

instance envAus_persistent (E : AEnv GF) (Ch : KChan GF) : Persistent (envAus E Ch) := by
  unfold envAus; infer_instance

/-- **The store's backend, as the apply thread holds it** (the draft's `kvBk`): the current
backend `B` at its batch lock's invariant `E.Pk B`, half the share (B3, d6 §13.10.4, 2026-12-06: until then
the whole share; the server keeps the other half in its share invariant), the backend's lend token `E.γl`
(which takes that half out of the invariant), its hook `E.f` frozen, the server's tie. -/
def kvBk (E : AEnv GF) : IProp GF :=
  iprop(∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B)

/-- **The lessor's range deleter, held** (the merge of `lean`, 2026-11-06: `lean`'s
`lease.rdAt E.γ.leases E.s`, a deleter that is the `Write` of every watchable store over `E.s`,
restated over the API): the owner's half of `le.rd` at a deleter that is the store's
(`mvccDeleter`, keyed on the store's name alone, which `KV.Restore` keeps). What `revokeRes`,
`revokeOwn` and `revokeResAfter` hold. -/
def rdHeld (E : AEnv GF) : IProp GF :=
  iprop(∃ rd : GoFunc, lease.rdOwn (mvccLeases E.γ) rd ∗ mvccDeleter rd E.γ)

/-- **The apply thread's token for one call** (the reader tokens of mvcc's API, 2026-11-06): a
reader token of the store (`mvccReaders E.γ 1`: `newHeader`'s `KV.Rev`, the KV methods'
transactions and the lessor's range deleter each hold one while they read). Every chain triple
takes it and gives it back; the server hands one per call. (Until R12, 2026-11-07, also the thread
token `threadTok`, which only mvcc's contracts used: since mvcc's reader token carries the store's
lock slots they take none.) -/
def applyTok (E : AEnv GF) : IProp GF :=
  iprop(mvcc.api.mvccReaders E.γ 1)

/-- **The apply thread's KV resources** at the committed log `log` (strict M1, 2026-11-05: the
draft's `kvOwnA`): its half of the store's state (`wSt`), the backend's share and hook (`kvBk`),
every lease of its state live (with the apply thread's half of the lessor's live set, `leasesLive`),
the auth store's reader resource (`E.RD`). The thread's tokens are not in it: the chain's triples
take `applyTok E` beside it. -/
def kvOwn (E : AEnv GF) (log : mvcc.Log) : IProp GF :=
  iprop((∃ c : Int, wStQ E.γs E.stq log c) ∗ kvBk E ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD)

/-- **The apply thread's KV resources with the live set `L` exposed** (auth-lease S3a, Draft rev 5 §3a):
`kvOwn`'s, `leasesLive`'s live set named (`kvOwn_iff_at`). -/
def kvOwnAt (E : AEnv GF) (log : mvcc.Log) (L : List w64) : IProp GF :=
  iprop((∃ c : Int, wStQ E.γs E.stq log c) ∗ kvBk E ∗
    (txn.leasesKnown L (mvcc.stateAfter log) ∗
      lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win ∗ liveHalf E L ∗
      E.Wt E.win) ∗
    E.RD)

open Iris.ProofMode in
/-- **`kvOwn` is `kvOwnAt` at some live set** (Draft rev 5 §3a's law). -/
theorem kvOwn_iff_at (E : AEnv GF) (log : mvcc.Log) : kvOwn E log ⊣⊢ ∃ L, kvOwnAt E log L := by
  constructor
  · unfold kvOwn leasesLive kvOwnAt
    iintro ⟨Hw, Hbk, ⟨%L, Hk, Hu, Hlt⟩, Hrd⟩
    iexists L
    iframe
  · unfold kvOwn leasesLive kvOwnAt
    iintro ⟨%L, Hw, Hbk, ⟨Hk, Hu, Hlt⟩, Hrd⟩
    iframe Hw Hbk Hrd
    iexists L
    iframe

open Iris.ProofMode in
/-- `kvOwnAt` with a pure fact about its live set forgets to `kvOwn`. -/
theorem kvOwn_of_atP (E : AEnv GF) (log : mvcc.Log) (P : List w64 → Prop) :
    (∃ L, ⌜P L⌝ ∗ kvOwnAt E log L) ⊢ kvOwn E log := by
  iintro ⟨%L, -, H⟩
  iapply (kvOwn_iff_at E log).2
  iexists L; iexact H

open Iris.ProofMode in
/-- `kvOwn` with any fact its live set meets, at every live set. -/
theorem kvOwn_atP (E : AEnv GF) (log : mvcc.Log) (P : List w64 → Prop) (hP : ∀ L, P L) :
    kvOwn E log ⊢ ∃ L, ⌜P L⌝ ∗ kvOwnAt E log L := by
  iintro H
  ihave ⟨%L, H⟩ := (kvOwn_iff_at E log).1 $$ H
  iexists L
  iframe H
  ipureintro; exact hP L

open Iris.ProofMode in
/-- `kvOwnAt` forgets its live set (`kvOwn_iff_at`). -/
theorem kvOwn_of_at (E : AEnv GF) (log : mvcc.Log) (L : List w64) : kvOwnAt E log L ⊢ kvOwn E log := by
  iintro H
  iapply (kvOwn_iff_at E log).2
  iexists L; iexact H

open Iris.ProofMode in
/-- **`kvOwnAt`'s live set is the caller's half's** (in a cluster that grants leases): the other half
of the live set `T` (`ltHalf E T`) agrees with `kvOwnAt`'s; both given back. -/
theorem kvOwnAt_ltHalf (E : AEnv GF) (log : mvcc.Log) (L T : List w64) :
    kvOwnAt E log L ∗ ltHalf E T ⊢ ⌜E.lg = true → L = T⌝ ∗ kvOwnAt E log L ∗ ltHalf E T := by
  unfold kvOwnAt liveHalf ltHalf
  cases h : E.lg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨H, -⟩
    isplitl []
    · ipureintro; intro h'; cases h'
    iframe H
    try itrivial
  · simp only [↓reduceIte]
    iintro ⟨⟨Hw, Hbk, ⟨Hk, Hu, ⟨Hlt,Hg⟩, Hwt⟩, Hrd⟩, HT⟩
    icombine Hlt HT gives %H
    iframe Hw Hbk Hk Hu Hlt Hg Hwt Hrd HT
    ipureintro; intro _; exact H.2

/-- `kvOwn` at a rejection above the backend: lease-exact at its live set. -/
theorem kvOwn_rejected (E : AEnv GF) (log : mvcc.Log) (rq : IRRModel) (r : RejectKind)
    (hr : r ≠ .backend) :
    kvOwn E log ⊢ ∃ L, ⌜leaseExactL L rq log (.rejected r)⌝ ∗ kvOwnAt E log L :=
  kvOwn_atP E log _ (fun L => leaseExactL_rejected L rq log r hr)

open Iris.ProofMode in
/-- The auth store's reader resource of the apply thread's KV resources, lent out (unit A2). -/
theorem kvOwn_rd (E : AEnv GF) (log : mvcc.Log) :
    kvOwn E log ⊢ E.RD ∗ (E.RD -∗ kvOwn E log) := by
  unfold kvOwn
  iintro ⟨Hw, Hbk, Hll, Hrd⟩
  iframe Hrd
  iintro Hrd
  iframe

/-- (2026-11-01, J8a: the reader resource borrowed per call) **`A` lends the auth store's reader
resource**: the auth layer's `Apply` borrows `E.RD` from its caller's resources `A` for the admin
check (`IsAdminPermitted`) and gives it back; the apply thread's `A` holds it in `kvOwn`
(`rdLend_kvOwn`). Until then the auth layer's mutex held a copy, so each applier made took one. -/
def rdLend (E : AEnv GF) (A : IProp GF) : IProp GF :=
  iprop(□ (A -∗ E.RD ∗ (E.RD -∗ A)))

instance rdLend_persistent (E : AEnv GF) (A : IProp GF) : Persistent (rdLend E A) := by
  unfold rdLend; infer_instance

open Iris.ProofMode in
/-- A lender framed with more resources (the auth layer's `authInfo`, `L hs`). -/
theorem rdLend_frame (E : AEnv GF) (A X : IProp GF) : rdLend E A ⊢ rdLend E iprop(A ∗ X) := by
  unfold rdLend
  iintro #Hl
  imodintro
  iintro ⟨HA, HX⟩
  ihave ⟨Hrd, Hb⟩ := Hl $$ HA
  iframe Hrd
  iintro Hrd
  iframe HX
  iapply Hb; iexact Hrd

open Iris.ProofMode in
/-- The apply thread's resources lend it through their `kvOwn`. -/
theorem rdLend_kvOwn (E : AEnv GF) (X : IProp GF) (log : mvcc.Log) (Y : IProp GF) :
    ⊢ rdLend E iprop(X ∗ kvOwn E log ∗ Y) := by
  unfold rdLend
  iintro !> ⟨HX, Hkv, HY⟩
  ihave ⟨Hrd, Hb⟩ := kvOwn_rd E log $$ Hkv
  iframe Hrd
  iintro Hrd
  iframe HX HY
  iapply Hb; iexact Hrd

open Iris.ProofMode in
/-- The auth store's reader resource and the lease owner's resource (`leasesLive`'s
`lease.lessorUser`, at the item map of the log's state) of the apply thread's KV resources, lent
out (the lease-keys plan: the auth layer's checks read the item map). -/
theorem kvOwn_lend (E : AEnv GF) (log : mvcc.Log) :
    kvOwn E log ⊢ E.RD ∗ ∃ L : List w64,
      lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win ∗
      (E.RD -∗ lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win -∗
        kvOwn E log) := by
  unfold kvOwn leasesLive
  iintro ⟨Hw, Hbk, ⟨%L, #Hk, Hu, Hlt⟩, Hrd⟩
  iframe Hrd
  iexists L
  iframe Hu
  iintro Hrd Hu
  iframe Hw Hbk Hrd
  iexists L
  iframe Hk Hu Hlt

/-- **The thread-owned resources of the chain `c`'s methods** at its value `a`, for the
principal `info`: the outermost auth layer's `authInfo`, holding `info` (owned while the layer's
`Apply` holds its mutex; A3, 2026-10-23: the principal is an index, so that the methods' posts
can state the request's class for it; the index is a phantom below that layer, whose inner
chain's resources are at any principal), and the inner chain's. -/
def chainRes : Chain → GoInterface → go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF
  | .backend, _, _ => iprop(True)
  | .auth _ c, a, info =>
      iprop(∃ (p : Loc) (inner : GoInterface),
        ⌜a = interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p⌝ ∗
        structFieldRef authApplierV3 go!"applierV3" p ↦□ inner ∗
        structFieldRef authApplierV3 go!"authInfo" p ↦ info ∗
        ∃ info' : go_etcd_io.etcd.server.v3.auth.AuthInfo, chainRes c inner info')
  | .quota c, a, info =>
      iprop(∃ (p : Loc) (inner : GoInterface),
        ⌜a = interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p⌝ ∗
        structFieldRef quotaApplierV3 go!"applierV3" p ↦□ inner ∗ chainRes c inner info)
  | .capped c, a, info =>
      iprop(∃ (p : Loc) (inner : GoInterface),
        ⌜a = interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p⌝ ∗
        structFieldRef applierV3Capped go!"applierV3" p ↦□ inner ∗ chainRes c inner info)
  | .corrupt c, a, info =>
      iprop(∃ (p : Loc) (inner : GoInterface),
        ⌜a = interface.mkOk (go.GoType.PointerType applierV3Corrupt.ty) #p⌝ ∗
        structFieldRef applierV3Corrupt go!"applierV3" p ↦□ inner ∗ chainRes c inner info)

/-- The chain's resources at some principal (after a method that may reset the auth layer's
`authInfo`: `UserGet` and `RoleGet` clear it when they reject, `auth.go`). -/
def chainResAny (c : Chain) (a : GoInterface) : IProp GF :=
  iprop(∃ info : go_etcd_io.etcd.server.v3.auth.AuthInfo, chainRes c a info)

theorem chainResAny_of (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    chainRes (GF := GF) c a info ⊢ chainResAny c a := by
  iintro H; iunfold chainResAny; iexists info; iexact H

/-! ## The class of a request through the chain (A3 of the auth plan, 2026-10-23) -/

/-- **The class a run of `rq` through `c` with the outcome `oc` establishes** for the principal
`info` in the mode `M` (persistent): each wrapper that rejects says, if it did not reject, what
the rest says; the (outermost) auth layer says that if it did not reject, its checks passed, so
the request's permissions were granted to `info` at recorded states (`reqClass`). -/
def chainClass (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    Chain → IRRModel → Outcome → IProp GF
  | .backend, _, _ => iprop(True)
  | .auth _ _, rq, oc => iprop(∀ _ : oc ≠ .rejected .auth, reqClass M info rq)
  | .quota c, rq, oc => chainClass M info c rq oc
  | .capped c, rq, oc => iprop(∀ _ : oc ≠ .rejected .noSpace, chainClass M info c rq oc)
  | .corrupt c, rq, oc => iprop(∀ _ : oc ≠ .rejected .corrupt, chainClass M info c rq oc)

instance chainClass_persistent (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (c : Chain) (rq : IRRModel) (oc : Outcome) : Persistent (chainClass (GF := GF) M info c rq oc) := by
  induction c with
  | backend => simp only [chainClass]; infer_instance
  | auth on c ih => simp only [chainClass]; infer_instance
  | quota c ih => simp only [chainClass]; exact ih
  | capped c ih => simp only [chainClass]; infer_instance
  | corrupt c ih => simp only [chainClass]; infer_instance

/-- The request's class gives the chain's, whatever the outcome. -/
theorem chainClass_of_reqClass (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (c : Chain) (rq : IRRModel) (oc : Outcome) :
    reqClass (GF := GF) M info rq ⊢ chainClass M info c rq oc := by
  induction c with
  | backend => simp only [chainClass]; iintro -; itrivial
  | auth on c ih => simp only [chainClass]; iintro #H %_; iexact H
  | quota c ih => simp only [chainClass]; exact ih
  | capped c ih => simp only [chainClass]; iintro #H %_; iapply ih $$ H
  | corrupt c ih => simp only [chainClass]; iintro #H %_; iapply ih $$ H

/-- A request the auth layer's KV methods do not check: the trivial class. -/
theorem chainClass_nonKV (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (c : Chain) (rq : IRRModel) (oc : Outcome) (h : isKVKind (dispatchKind rq) = false) :
    ⊢ chainClass (GF := GF) M info c rq oc := by
  iintro; iapply chainClass_of_reqClass; iapply reqClass_nonKV M info rq h

/-- The auth layer's rejection says nothing. -/
theorem chainClass_auth_rejected (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (on : Bool) (c : Chain) (rq : IRRModel) :
    ⊢ chainClass (GF := GF) M info (.auth on c) rq (.rejected .auth) := by
  simp only [chainClass]; iintro %h; exact absurd rfl h

/-- The auth layer passed: the request's class. -/
theorem chainClass_auth_pass (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (on : Bool) (c : Chain) (rq : IRRModel) (oc : Outcome) :
    reqClass (GF := GF) M info rq ⊢ chainClass M info (.auth on c) rq oc := by
  simp only [chainClass]; iintro #H %_; iexact H

theorem chainClass_quota (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (c : Chain) (rq : IRRModel) (oc : Outcome) :
    chainClass (GF := GF) M info c rq oc ⊢ chainClass M info (.quota c) rq oc := by
  simp only [chainClass]; iintro H; iexact H

theorem chainClass_capped (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (c : Chain) (rq : IRRModel) (oc : Outcome) :
    chainClass (GF := GF) M info c rq oc ⊢ chainClass M info (.capped c) rq oc := by
  simp only [chainClass]; iintro #H %_; iexact H

theorem chainClass_capped_rejected (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (c : Chain) (rq : IRRModel) :
    ⊢ chainClass (GF := GF) M info (.capped c) rq (.rejected .noSpace) := by
  simp only [chainClass]; iintro %h; exact absurd rfl h

theorem chainClass_corrupt_rejected (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (c : Chain) (rq : IRRModel) :
    ⊢ chainClass (GF := GF) M info (.corrupt c) rq (.rejected .corrupt) := by
  simp only [chainClass]; iintro %h; exact absurd rfl h

/-- **The outcome passed the auth layer's checks**: applied, or rejected by the backend. -/
def authPassed : Outcome → Prop
  | .rejected k => k = .backend
  | .applied _ _ => True

/-- Through the uber-applier's chain (`alarmChain`), an outcome that passed the auth layer's
checks has the request's class. -/
theorem chainClass_alarm (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (on ns cr : Bool) (rq : IRRModel) (oc : Outcome) (h : authPassed oc) :
    chainClass (GF := GF) M info (alarmChain on ns cr) rq oc ⊢ reqClass M info rq := by
  have h1 : oc ≠ .rejected .auth := by
    intro e; subst e; simp [authPassed] at h
  have h2 : oc ≠ .rejected .noSpace := by
    intro e; subst e; simp [authPassed] at h
  have h3 : oc ≠ .rejected .corrupt := by
    intro e; subst e; simp [authPassed] at h
  unfold alarmChain baseChain
  cases ns <;> cases cr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> simp only [chainClass]
  · iintro H; ihave H := H $$ %h1; iexact H
  · iintro H; ihave H := H $$ %h3; ihave H := H $$ %h1; iexact H
  · iintro H; ihave H := H $$ %h2; ihave H := H $$ %h1; iexact H
  · iintro H; ihave H := H $$ %h3; ihave H := H $$ %h2; ihave H := H $$ %h1; iexact H

/-! ## The lease class of a request through the chain (the lease-keys plan, 2026-10-31) -/

/-- **The lease class a run of `rq` through `c` with the outcome `oc` establishes** for the
principal `info` in the mode `M`, at the lease owner's item map `I` (persistent): as `chainClass`,
with the auth layer's `reqLeaseClass` (`checkLeasePuts`: the keys of a put's, a transaction's puts'
or a revocation's lease writable by `info`). A conjunct of its own beside `chainClass` (in `kvPost`
and `kvPostF`, not the auth-on track's `kvPostFL`, whose lessor finds no lease:
`notes/lease-keys-plan.md`, Q5). -/
def chainLeaseClass (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) : Chain → IRRModel → Outcome → IProp GF
  | .backend, _, _ => iprop(True)
  | .auth _ _, rq, oc => iprop(∀ _ : oc ≠ .rejected .auth, reqLeaseClass M info I rq)
  | .quota c, rq, oc => chainLeaseClass M info I c rq oc
  | .capped c, rq, oc => iprop(∀ _ : oc ≠ .rejected .noSpace, chainLeaseClass M info I c rq oc)
  | .corrupt c, rq, oc => iprop(∀ _ : oc ≠ .rejected .corrupt, chainLeaseClass M info I c rq oc)

instance chainLeaseClass_persistent (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) (oc : Outcome) :
    Persistent (chainLeaseClass (GF := GF) M info I c rq oc) := by
  induction c with
  | backend => simp only [chainLeaseClass]; infer_instance
  | auth on c ih => simp only [chainLeaseClass]; infer_instance
  | quota c ih => simp only [chainLeaseClass]; exact ih
  | capped c ih => simp only [chainLeaseClass]; infer_instance
  | corrupt c ih => simp only [chainLeaseClass]; infer_instance

/-- The request's lease class gives the chain's, whatever the outcome. -/
theorem chainLeaseClass_of_req (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) (oc : Outcome) :
    reqLeaseClass (GF := GF) M info I rq ⊢ chainLeaseClass M info I c rq oc := by
  induction c with
  | backend => simp only [chainLeaseClass]; iintro -; itrivial
  | auth on c ih => simp only [chainLeaseClass]; iintro #H %_; iexact H
  | quota c ih => simp only [chainLeaseClass]; exact ih
  | capped c ih => simp only [chainLeaseClass]; iintro #H %_; iapply ih $$ H
  | corrupt c ih => simp only [chainLeaseClass]; iintro #H %_; iapply ih $$ H

/-- A request with no lease to check has the trivial lease class. -/
theorem chainLeaseClass_noLease (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) (oc : Outcome)
    (h : dispatchKind rq ≠ .put ∧ dispatchKind rq ≠ .txn ∧ dispatchKind rq ≠ .leaseRevoke) :
    ⊢ chainLeaseClass (GF := GF) M info I c rq oc := by
  iintro; iapply chainLeaseClass_of_req
  unfold reqLeaseClass
  split
  · exact absurd ‹_› h.1
  · exact absurd ‹_› h.2.1
  · exact absurd ‹_› h.2.2
  · itrivial

theorem chainLeaseClass_backend {M : auth.AuthMode} {info : go_etcd_io.etcd.server.v3.auth.AuthInfo}
    {I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64} {rq : IRRModel} {oc : Outcome} :
    ⊢ chainLeaseClass (GF := GF) M info I .backend rq oc := by
  simp only [chainLeaseClass]; iintro; itrivial

theorem chainLeaseClass_auth_rejected (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (on : Bool) (c : Chain) (rq : IRRModel) :
    ⊢ chainLeaseClass (GF := GF) M info I (.auth on c) rq (.rejected .auth) := by
  simp only [chainLeaseClass]; iintro %h; exact absurd rfl h

theorem chainLeaseClass_auth_pass (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (on : Bool) (c : Chain) (rq : IRRModel) (oc : Outcome) :
    reqLeaseClass (GF := GF) M info I rq ⊢ chainLeaseClass M info I (.auth on c) rq oc := by
  simp only [chainLeaseClass]; iintro #H %_; iexact H

theorem chainLeaseClass_quota (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) (oc : Outcome) :
    chainLeaseClass (GF := GF) M info I c rq oc ⊢ chainLeaseClass M info I (.quota c) rq oc := by
  simp only [chainLeaseClass]; iintro H; iexact H

theorem chainLeaseClass_capped (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) (oc : Outcome) :
    chainLeaseClass (GF := GF) M info I c rq oc ⊢ chainLeaseClass M info I (.capped c) rq oc := by
  simp only [chainLeaseClass]; iintro #H %_; iexact H

theorem chainLeaseClass_capped_rejected (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) :
    ⊢ chainLeaseClass (GF := GF) M info I (.capped c) rq (.rejected .noSpace) := by
  simp only [chainLeaseClass]; iintro %h; exact absurd rfl h

theorem chainLeaseClass_corrupt (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) (oc : Outcome) :
    chainLeaseClass (GF := GF) M info I c rq oc ⊢ chainLeaseClass M info I (.corrupt c) rq oc := by
  simp only [chainLeaseClass]; iintro #H %_; iexact H

theorem chainLeaseClass_corrupt_rejected (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain) (rq : IRRModel) :
    ⊢ chainLeaseClass (GF := GF) M info I (.corrupt c) rq (.rejected .corrupt) := by
  simp only [chainLeaseClass]; iintro %h; exact absurd rfl h

/-- Through the uber-applier's chain, an outcome that passed the auth layer's checks has the
request's lease class. -/
theorem chainLeaseClass_alarm (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (on ns cr : Bool) (rq : IRRModel) (oc : Outcome) (h : authPassed oc) :
    chainLeaseClass (GF := GF) M info I (alarmChain on ns cr) rq oc ⊢ reqLeaseClass M info I rq := by
  have h1 : oc ≠ .rejected .auth := by
    intro e; subst e; simp [authPassed] at h
  have h2 : oc ≠ .rejected .noSpace := by
    intro e; subst e; simp [authPassed] at h
  have h3 : oc ≠ .rejected .corrupt := by
    intro e; subst e; simp [authPassed] at h
  unfold alarmChain baseChain
  cases ns <;> cases cr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> simp only [chainLeaseClass]
  · iintro H; ihave H := H $$ %h1; iexact H
  · iintro H; ihave H := H $$ %h3; ihave H := H $$ %h1; iexact H
  · iintro H; ihave H := H $$ %h2; ihave H := H $$ %h1; iexact H
  · iintro H; ihave H := H $$ %h3; ihave H := H $$ %h2; ihave H := H $$ %h1; iexact H

/-- **The admin check of `Apply` passed for the request's principal** (persistent): a request
that needs admin permission (`needAdminPermission`) ran its `applyFunc` only after
`IsAdminPermitted(principalOf rq)` answered `nil`, whose verdict this is (A0); stated for a chain
with the auth layer enabled (`c.authOn`; with it disabled the verdict is trivial, `adminVerdict
.off`). -/
def adminPass (M : auth.AuthMode) (c : Chain) (rq : IRRModel) : IProp GF :=
  iprop(∀ _ : c.authOn = true ∧ needAdminPermission rq = true,
    auth.adminVerdict M (some (principalOf rq)) GoInterface.nil)

instance adminPass_persistent (M : auth.AuthMode) (c : Chain) (rq : IRRModel) :
    Persistent (adminPass (GF := GF) M c rq) := by
  unfold adminPass; infer_instance

/-- A chain without an enabled auth layer: the admin pass is trivial. -/
theorem adminPass_off (M : auth.AuthMode) (c : Chain) (rq : IRRModel) (h : c.authOn = false) :
    ⊢ adminPass (GF := GF) M c rq := by
  unfold adminPass; iintro %hh; simp [h] at hh

/-- The admin pass of a wrapper layer is its inner's (the same `authOn`). -/
theorem adminPass_wrap (M : auth.AuthMode) (c c' : Chain) (rq : IRRModel) (h : c'.authOn = c.authOn) :
    adminPass (GF := GF) M c rq ⊢ adminPass M c' rq := by
  unfold adminPass; rw [h]

/-! ## The outcomes, in the heap -/

/-- The error of a rejection `k`: the corrupt applier's `ErrCorrupt`, the capped applier's
`ErrNoSpace`, the auth store's (not nil, one `errors.Is` can take and one of the auth package's
error variables: `authApplyErrIs`, the contract's; the auth plan's E3i, 2026-10-27),
or the backend's (`bk`, by the request). -/
def rejErrIs (bk : GoInterface → IProp GF) : RejectKind → GoInterface → IProp GF
  | .corrupt, err => txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt err
  | .noSpace, err => txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace err
  | .auth, err => iprop(⌜err ≠ GoInterface.nil⌝ ∗ authApplyErrIs err)
  | .backend, err => bk err
  | .notPrimary, err => txn.errVarIs go_etcd_io.etcd.server.v3.lease.ErrNotPrimary err

/-- The error of an applied request: `nil`, or the quota's `ErrNoSpace` (`ns`). -/
def noSpaceErrIs (ns : Bool) (err : GoInterface) : IProp GF :=
  if ns then txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace err
  else iprop(⌜err = GoInterface.nil⌝)

/-- **A put's answer** for the outcome `oc` at `log` (`txn.Put` at the sole writer): rejected, no
response; applied, the response at the new revision with the previous key-value if `PrevKv`
asked for it. -/
def putOutcomeIs (log : mvcc.Log) (o : OpFull) (resp : Loc) (err : GoInterface) :
    Outcome → IProp GF
  | .rejected k => iprop(⌜resp = null⌝ ∗
      rejErrIs (fun e => iprop(txn.errVarIs go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound e ∨
        txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound e)) k err)
  | .applied _ ns => iprop(txn.putResponseIs resp (W64 (log.length : Int))
      (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter log) else none) ∗
      noSpaceErrIs ns err)

/-- **A delete's answer** (`txn.DeleteRange` at the sole writer): the number of keys deleted,
the revision (`writeRev`), the deleted key-values if `PrevKv`. The backend's own rejection (the
range read's context error) does not happen at `context.TODO()` (never done: `txn.DeleteRange`'s
`nd`; 2026-10-12, it was `err ≠ nil ∧ PrevKv`). -/
def deleteOutcomeIs (log : mvcc.Log) (o : OpFull) (resp : Loc) (err : GoInterface) :
    Outcome → IProp GF
  | .rejected k => iprop(⌜resp = null⌝ ∗
      rejErrIs (fun _ => iprop(False)) k err)
  | .applied _ ns => iprop(txn.deleteRangeResponseIs resp
      (W64 ((mvcc.writeRev log (txn.delChanges (mvcc.stateAfter log) o) : Nat) : Int))
      (rangeIn (mvcc.stateAfter log) o).length
      (if o.base.prevKV then rangeIn (mvcc.stateAfter log) o else []) ∗
      noSpaceErrIs ns err)

/-- **A range's answer** (`txn.Range` at the sole writer): `rangeResult` at `log`'s last
revision (with the total count) and the compaction revision `crev` the read observed, without the
context error (at `context.TODO()`, never done: `txn.Range`'s `nd`): no error, or `ErrFutureRev`,
or (M2, `notes/m2-plan.md`, S1) `ErrCompacted` below `crev`. (#81 R-W D5', 2026-12-05, ledger of that date;
F1) And, if it answered, the reply frozen (`txn.rangeRespFz`: its runtime cells, its header's ids read-only:
nobody fills the header of the apply thread's range), for `dispatch`'s deferred `proto.Size`. -/
def rangeOutcomeIs (log : mvcc.Log) (o : OpFull) (resp : Loc) (err : GoInterface) :
    Outcome → IProp GF
  | .rejected k => iprop(⌜resp = null⌝ ∗ rejErrIs (fun _ => iprop(False)) k err)
  | .applied _ _ => iprop((∃ crev : Int,
      txn.rangeResult resp err log (W64 ((log.length : Int) - 1)) crev o true ∗
      ⌜err = GoInterface.nil ∨ sint.Z (W64 ((log.length : Int) - 1)) < sint.Z o.base.rev ∨
        sint.Z (mvcc.rangeRev (W64 ((log.length : Int) - 1)) o.base.rev) < crev⌝) ∗
      txn.rangeRespFz resp err)

/-- **A transaction's answer** (`txn.Txn` at the sole writer): `checkTxn`'s error (with, #90 2026-12-08,
its key-not-found fact at `log`: `txn.checkErrIsAt`), or the
response of the server's run `srvRunTxn` at the revision `writeRev` (`skip`: ranges header-only). -/
def txnOutcomeIs (log : mvcc.Log) (t : TxnModel) (skip : Bool) (resp : Loc) (err : GoInterface) :
    Outcome → IProp GF
  | .rejected k => iprop(⌜resp = null⌝ ∗ rejErrIs (txn.checkErrIsAt (mvcc.stateAfter log) t) k err)
  | .applied _ ns => iprop(txn.txnResponseIs skip (W64 (log.length : Int)) (mvcc.stateAfter log) resp
      (W64 (mvcc.writeRev log (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.1
        : Int)) t
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 ∗
      noSpaceErrIs ns err)

/-- **An applied write's response header, owned** (the field `hf` of the response; not
persistent): its four id fields (`txn.respHdrOwn`: the txn package allocated the header; the gRPC
layer's `header.fill` writes them), at a log of `NewStore`'s two revisions at least and room for
the write (`putOk`/`delOk`: so the response's revision is not `0`). Beside the outcome's
persistent answer (`putOutcomeIs`, ...) in `putAnswerIs`/`deleteAnswerIs` (2026-10-12, the
request path's unit 3a). Strict M1, 2026-11-05: room `+3` (the writer's facts'); R8, 2026-11-07: `+4` again, as on `lean`
(`putOk`/`delOk`; a transaction's `rqOk` arm and `txnPre` carry `putOk` too, from the server's
`rqSmall`), what the client's contracts need of the log a write met. -/
def appliedHdr (log : mvcc.Log) (hf : Loc) : IProp GF :=
  iprop(txn.respHdrOwn hf ∗ ⌜2 ≤ log.length ∧ log.length + 4 ≤ 2 ^ 63⌝)

/-- **A put's answer, with the response header** (not persistent): `putOutcomeIs`, and, if
applied, the response header's id fields owned (`appliedHdr`). What `Put`'s triple returns.
(#81 R-W D5', 2026-12-05, ledger of that date; F1) And the reply's runtime cells (`txn.putRespRt`:
both levels' `pbMsg`, its `PrevKv` frozen), which `dispatch`'s deferred `proto.Size` needs. -/
def putAnswerIs (log : mvcc.Log) (o : OpFull) (resp : Loc) (err : GoInterface) :
    Outcome → IProp GF
  | .rejected k => putOutcomeIs log o resp err (.rejected k)
  | .applied l ns => iprop(putOutcomeIs log o resp err (.applied l ns) ∗
      appliedHdr log (structFieldRef etcdserverpb.PutResponse go!"Header" resp) ∗
      txn.putRespRt resp (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter log) else none))

/-- **A delete's answer, with the response header** (as `putAnswerIs`; #81 R-W D5', 2026-12-05,
ledger of that date: and the reply's runtime cells, `txn.delRangeRespRt`). -/
def deleteAnswerIs (log : mvcc.Log) (o : OpFull) (resp : Loc) (err : GoInterface) :
    Outcome → IProp GF
  | .rejected k => deleteOutcomeIs log o resp err (.rejected k)
  | .applied l ns => iprop(deleteOutcomeIs log o resp err (.applied l ns) ∗
      appliedHdr log (structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" resp) ∗
      txn.delRangeRespRt resp (if o.base.prevKV then rangeIn (mvcc.stateAfter log) o else []))

/-- **A transaction's answer, with the response header** (as `putAnswerIs`; 2026-10-12, the
request path's unit 3b: `newTxnResp` allocates the header). (#81 R-W D6', 2026-12-05, ledger of that
date; F1) And the reply's runtime cells (`txn.txnRespRt`: both levels' `pbMsg`, every element frozen
as protobuf's `ResponseOp`), which `dispatch`'s deferred `proto.Size` needs. -/
def txnAnswerIs (log : mvcc.Log) (t : TxnModel) (skip : Bool) (resp : Loc) (err : GoInterface) :
    Outcome → IProp GF
  | .rejected k => txnOutcomeIs log t skip resp err (.rejected k)
  | .applied l ns => iprop(txnOutcomeIs log t skip resp err (.applied l ns) ∗
      appliedHdr log (structFieldRef etcdserverpb.TxnResponse go!"Header" resp) ∗
      txn.txnRespRt resp)

/-- **The lessor's error of a revocation** (the lease-revoke plan, F3): none, or
`ErrLeaseNotFound` (what the gRPC layer maps to its own code, L4). -/
def revokeErrIs (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ ∃ e : GoInterfaceOk,
    globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e ∗
      ⌜err = GoInterface.ok e⌝)

instance revokeErrIs_persistent (err : GoInterface) : Persistent (revokeErrIs (GF := GF) err) := by
  unfold revokeErrIs; infer_instance

/-- **A revocation's answer** (the lease-revoke plan, R7, F3): rejected, no response and the
layer's error; applied, a response (not nil), the lessor's error (one `errors.Is` can take, and none
or `ErrLeaseNotFound`). (The lease-expiry plan's X6, 2026-11-04: the response's header moved to
`revokeAnswer`, in `revokeResAfter`, as the grant's in `grantAnswer`.) -/
def revokeOutcomeIs (resp : Loc) (err : GoInterface) : Outcome → IProp GF
  | .rejected k => iprop(⌜resp = null⌝ ∗ rejErrIs (fun _ => iprop(False)) k err)
  | .applied _ _ => iprop(⌜resp ≠ null⌝ ∗ applyErrIs err ∗ revokeErrIs err)

/-- **A granted lease's response header** at the header field `hf` (the lease-grant stage, 2.6,
2026-11-03): its id fields owned (`txn.respHdrOwn`) and its revision read-only, the last of the
committed log `log`, which is witnessed (`E.Nx`, the server's `kvNx`; the merge of `lean`,
2026-11-06: in place of mvcc's `idxCert`, `certOk`, as `certPre`): what `newHeader` gives at the
writer (2.11a). Not `appliedHdr` (`+ 4`), which no grant callee gives. (R8, 2026-11-07, the
coordinator's decision on R6's blocker 3) Also the log a floor of the store's (`kvLogLb E.γs
log`, `newHeader`'s): the server's lease responses' `srvRevLb` needs it. (#81 R-W D7, 2026-12-05, ledger
of that date) And the header's hidden cells in protobuf's invariant (`pbMsg`, `newHeader`'s post), so that
`dispatch`'s deferred `proto.Size` of the reply can write them (F1). -/
def grantHdr (E : AEnv GF) (log : mvcc.Log) (hf : Loc) : IProp GF :=
  iprop(txn.respHdrOwn hf ∗ ∃ (h : Loc) (rv : w64), hf ↦□ h ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv ∗
    □ E.Nx log ∗ kvLogLb E.γs log ∗
    ⌜sint.Z rv = (log.length : Int) - 1 ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63⌝ ∗
    pbMsg etcdserverpb.ResponseHeader h [])

/-- **A granted lease's `*pb.LeaseGrantResponse` `r`** (2.6): its `ID` the grant's, its `TTL` and
`Error` read-only (any values), its header `grantHdr` at some certified log; not `null` (amendment
(H), 2026-11-03: the backend answers `&pb.LeaseGrantResponse{}`). (#90 pg77 (b), approved #84 7613089422)
The answered TTL is the granted lease's (`resp.TTL = l.TTL()`, `backend.go`'s `LeaseGrant`), with the lessor's
facts on it (`isApplyLessor`'s `Grant`): at least the request's, at most `MaxLeaseTTL`, `lease.grantTTL E.mt`. -/
def grantRespIs (E : AEnv GF) (r : Loc) (g : LeaseGrantModel) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" r ↦□ g.id ∗
    (∃ t : w64, structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" r ↦□ t ∗
      ⌜sint.Z g.ttl ≤ sint.Z t ∧ sint.Z t ≤ maxLeaseTTL ∧ t = lease.grantTTL E.mt g.ttl⌝) ∗
    (∃ e : GoString, structFieldRef etcdserverpb.LeaseGrantResponse go!"Error" r ↦□ e) ∗
    (∃ log : mvcc.Log, grantHdr E log (structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" r)) ∗
    pbMsg etcdserverpb.LeaseGrantResponse r [])

/-- **A refused grant's `*pb.LeaseGrantResponse` `r`** (#81 R-W D7 extended, 2026-12-05, ledger of that
date; F1): `nil` (a layer's rejection: `return nil, err`), or the backend's reply on the lessor's error, a
fresh `&pb.LeaseGrantResponse{}` (`backend.go`: `Header` nil), or with `ErrNoSpace` the backend's complete
reply (`quota.go`: its header `grantHdr`'s); its `ID`, `TTL`, `Error` read-only and its hidden cells in
protobuf's invariant (`pbMsg`), which `dispatch`'s deferred `proto.Size` sizes and writes. -/
def grantErrRespIs (E : AEnv GF) (r : Loc) : IProp GF :=
  iprop(⌜r = null⌝ ∨ ⌜r ≠ null⌝ ∗
    (∃ i : w64, structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" r ↦□ i) ∗
    (∃ t : w64, structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" r ↦□ t) ∗
    (∃ e : GoString, structFieldRef etcdserverpb.LeaseGrantResponse go!"Error" r ↦□ e) ∗
    (structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" r ↦□ (null : Loc) ∨
      ∃ log : mvcc.Log, grantHdr E log (structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" r)) ∗
    pbMsg etcdserverpb.LeaseGrantResponse r [])

/-- **A grant's answer** (2.6, the `authnAnsM` pattern beside `dispatchAnswer`, Q2): for a grant
`g`, the response a `*pb.LeaseGrantResponse`; without error, its fields (`grantRespIs`) and the
lease live in the lessor's history from some index (`leaseLiveFrom`; the lease-expiry plan's X2,
2026-11-04: mode-free, until then `leaseGrantedAt`, which needs the monotone mode; `lease.srvInv`'s
law gives it back at `mono`), and (the lease-expiry plan's S2–S4, Q-S8, 2026-11-05) the lease's
request, the request's TTL (`lease.leaseReqIs`); `True` for a request with no grant. (Review r1
F12, 2026-11-05: until then also the lease's read-only `ttl` field at least the request's TTL,
E3/R5, which no consumer reads since `leaseReqIs`.) (#81 R-W D7 extended, 2026-12-05) With an error,
the reply as `grantErrRespIs`. -/
def grantAnswer (E : AEnv GF) (rq : IRRModel) (resp err : GoInterface) : IProp GF :=
  match rq.leaseGrant with
  | some g => iprop(∃ r : Loc,
      ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty) #r⌝ ∗
      ((⌜err = GoInterface.nil⌝ ∗ grantRespIs E r g ∗
          ∃ (i : Nat) (l : Loc), lease.leaseLiveFrom (mvccLeases E.γ) i g.id l ∗
            lease.leaseReqIs (mvccLeases E.γ) g.id g.ttl) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ grantErrRespIs E r)))
  | none => iprop(True)

/-- **A revocation's `*pb.LeaseRevokeResponse` `r`** (the lease-expiry plan's X6, 2026-11-04,
mirroring the grant's `grantRespIs`): not `null`, its header `grantHdr` at some certified log
(`newHeader`'s, after the revocation). -/
def revokeRespIs (E : AEnv GF) (r : Loc) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗
    (∃ log : mvcc.Log, grantHdr E log (structFieldRef etcdserverpb.LeaseRevokeResponse go!"Header" r)) ∗
    pbMsg etcdserverpb.LeaseRevokeResponse r [])

/-- **A revocation's answer** (X6, the user's (a): the lease-grant plan's 2.6 mirrored): for a
revocation, the response a `*pb.LeaseRevokeResponse`; without error, its header (`revokeRespIs`) and membership in the pre-apply table `T`;
(#81 R-W D7 extended, 2026-12-05, ledger of that date; F1) with an error, `nil` (a layer's rejection) or
the same (the backend's reply on `ErrLeaseNotFound`, `backend.go`: `newHeader()` in both arms);
`True` for a request with no revocation. -/
def revokeAnswer (E : AEnv GF) (rq : IRRModel) (T : List w64) (resp err : GoInterface) : IProp GF :=
  match rq.leaseRevoke with
  | some id => iprop(∃ r : Loc,
      ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty) #r⌝ ∗
      ((⌜err = GoInterface.nil ∧ id ∈ T⌝ ∗ revokeRespIs E r) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ (⌜r = null⌝ ∨ revokeRespIs E r))))
  | none => iprop(True)

/-- A revocation's answer with an error and no response (a layer's rejection). -/
theorem revokeAnswer_err (E : AEnv GF) (rq : IRRModel) (T : List w64) (resp : Loc) (err : GoInterface)
    (h : err ≠ GoInterface.nil) (hr : resp = null := by rfl) :
    ⊢ revokeAnswer (GF := GF) E rq T
      (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty) #resp) err := by
  unfold revokeAnswer
  split
  · iintro; iexists resp; isplitr
    · ipureintro; rfl
    iright; isplitr
    · ipureintro; exact h
    ileft; ipureintro; exact hr
  · iintro; itrivial

/-- The result of `authApplierV3.Apply`'s admin check failing: a fresh `&Result{Err: err}`, the
auth store's error. -/
def rejectResultIs (ar : Loc) : IProp GF :=
  iprop(⌜ar ≠ null⌝ ∗ ∃ v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result, ar ↦ v ∗
    ⌜v.Err' ≠ GoInterface.nil ∧ v.Resp' = GoInterface.nil⌝ ∗ applyErrIs v.Err')

/-! ## The methods' pre- and postconditions

Each method of the `applierV3` value `a` of the chain `c`, at the sole writer's log `log`. The
KV methods (and the revocation, which deletes through the store) run the request `rq` (the one
`dispatch` passes on: `dispatchKind rq`) and come to an outcome of `chainStep backendStep c`;
the others leave the log as it is. A method that may write the backend takes the
critical-section contract `csContract P f Pre Q Post` and returns `Post` (it wrote in one
critical section of the batch lock, the hook first) or `Pre` (it did not). The methods that
may open a store write transaction (`Put`, `DeleteRange`, `Txn`, `LeaseRevoke`) take the
backend's share (`mPre`; strict M1, 2026-11-05: until then a write token `mvcc.storeWT`), the
components' writers the backend's tokens (`mPreW`). Every triple takes and gives back the thread's
token (`applyTok E`: a reader token of the store). -/

/-- **The certificates of the logs `rq` may commit** through the chain `c` at `log` (persistent;
2026-10-14, unit T1): the store's caller certifies (`mvcc.certOk`) the log after every outcome of
`chainStep` (strict M1, 2026-11-05: the environment's witness `E.Nx`, the server's `kvNx`, which
the end builder takes). The KV methods take it; a layer that passes `rq` on passes it on for its
inner chain (`certPre_mono`). The etcd server's: the log after `rq` is the KV model of the committed
raft log through `rq`'s entry. -/
def certPre (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) : IProp GF :=
  iprop(□ ∀ oc : Outcome, ⌜chainStep backendStep c rq log oc⌝ -∗ E.Nx (oc.logAfter log) ∗ E.NxT (oc.logAfter log))

instance certPre_persistent (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) :
    Persistent (certPre E c rq log) := by
  unfold certPre; infer_instance

/-- `certPre` with `v3` (`dispatch` runs the KV methods only then), else nothing. -/
def certPreV (v3 : Bool) (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) : IProp GF :=
  if v3 then certPre E c rq log else iprop(True)

instance certPreV_persistent (v3 : Bool) (E : AEnv GF) (c : Chain) (rq : IRRModel)
    (log : mvcc.Log) : Persistent (certPreV v3 E c rq log) := by
  unfold certPreV; split <;> infer_instance

theorem certPreV_true (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) :
    certPreV true E c rq log ⊢ certPre E c rq log := by
  simp only [certPreV, ↓reduceIte]; exact .rfl

open Iris.ProofMode in
theorem certPre_mono (E : AEnv GF) (c c' : Chain) (rq : IRRModel) (log : mvcc.Log)
    (h : ∀ oc, chainStep backendStep c' rq log oc → chainStep backendStep c rq log oc) :
    certPre E c rq log ⊢ certPre E c' rq log := by
  unfold certPre
  iintro #H
  imodintro
  iintro %oc %hs
  iapply H
  ipureintro; exact h oc hs

theorem certPre_auth (E : AEnv GF) (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log) :
    certPre E (.auth on c) rq log ⊢ certPre E c rq log :=
  certPre_mono E _ c rq log (fun oc h => by simp only [chainStep]; split <;> simp [h])

theorem certPre_quota (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) :
    certPre E (.quota c) rq log ⊢ certPre E c rq log :=
  certPre_mono E _ c rq log (fun _ h => Or.inl h)

theorem certPre_capped (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (hk : cappedRejects (dispatchKind rq) = false) (hq : rqTxnFits rq → cappedRejectsRq rq = false) :
    certPre E (.capped c) rq log ⊢ certPre E c rq log :=
  certPre_mono E _ c rq log (fun oc h => chainStep_capped_inner c rq log oc hk hq h)

/-- An outcome of the auth layer's inner chain is one of the layer's (the KV close's inclusion at a wrapper). -/
theorem chainStep_auth_inner (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (oc : Outcome)
    (h : chainStep backendStep c rq log oc) : chainStep backendStep (.auth on c) rq log oc := by
  simp only [chainStep]; split <;> simp [h]

theorem chainStep_quota_inner (c : Chain) (rq : IRRModel) (log : mvcc.Log) (oc : Outcome)
    (h : chainStep backendStep c rq log oc) : chainStep backendStep (.quota c) rq log oc := Or.inl h


open Iris.ProofMode in
open Iris.ProofMode in
/-- The backend's certificate of the log `log'` it commits. -/
theorem certPre_backend_applied (E : AEnv GF) (rq : IRRModel) (log log' : mvcc.Log) (ns : Bool)
    (h : backendStep rq log (.applied log' ns)) :
    certPre E .backend rq log ⊢ E.Nx log' ∗ E.NxT log' := by
  unfold certPre
  iintro #H
  ihave Hc := H $$ %(Outcome.applied log' ns) %h
  simp only [Outcome.logAfter]
  iexact Hc

omit package_sem in
open Iris.ProofMode in
/-- (d6 §13.12.5) A persistent chain witness `W l` (`E.Nx = W`) gives the entry's target witness too, where the
environment's is its chain witness (`E.NxT = E.Nx`, the default): what a certificate's producer is given. -/
theorem nxPair_of (E : AEnv GF) {W : mvcc.Log → IProp GF} (hNx : E.Nx = W) (hNxT : E.NxT = E.Nx) (l : mvcc.Log)
    [Persistent (W l)] : W l ⊢ W l ∗ □ E.NxT l := by
  rw [hNxT, hNx]
  iintro #H
  isplitl []
  · iexact H
  · imodintro; iexact H

/-- **The certificates of the outcomes lease-exact at the live set `T`** (auth-lease S3a2, Draft §1): `certPre`
narrowed to the outcomes of `chainStep` that are lease-exact (`leaseExactL`) at `T`. A put's and a
transaction's precondition carry it at the live set of their `mPreAt` (`putPre`, `txnPre`): the store's caller
certifies only the logs the request can commit against the lessor's live set. -/
def certPreT (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) : IProp GF :=
  iprop(□ ∀ oc : Outcome, ⌜chainStep backendStep c rq log oc ∧ leaseExactL T rq log oc⌝ -∗
    E.Nx (oc.logAfter log) ∗ E.NxT (oc.logAfter log))

instance certPreT_persistent (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) : Persistent (certPreT E c rq log T) := by
  unfold certPreT; infer_instance

open Iris.ProofMode in
/-- `certPre` gives `certPreT` at any live set. -/
theorem certPreT_of_certPre (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) : certPre E c rq log ⊢ certPreT E c rq log T := by
  unfold certPre certPreT
  iintro #H !> %oc %h
  iapply H $$ %oc %h.1

open Iris.ProofMode in
/-- `certPreT` for a wrapper chain (`certPre_mono`'s). -/
theorem certPreT_mono (E : AEnv GF) (c c' : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    (h : ∀ oc, chainStep backendStep c' rq log oc → chainStep backendStep c rq log oc) :
    certPreT E c rq log T ⊢ certPreT E c' rq log T := by
  unfold certPreT
  iintro #H !> %oc %hs
  iapply H $$ %oc %(⟨h oc hs.1, hs.2⟩)

theorem certPreT_auth (E : AEnv GF) (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) : certPreT E (.auth on c) rq log T ⊢ certPreT E c rq log T :=
  certPreT_mono E _ c rq log T (fun oc h => by simp only [chainStep]; split <;> simp [h])

theorem certPreT_quota (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) :
    certPreT E (.quota c) rq log T ⊢ certPreT E c rq log T :=
  certPreT_mono E _ c rq log T (fun _ h => Or.inl h)

theorem certPreT_capped (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    (hk : cappedRejects (dispatchKind rq) = false) (hq : rqTxnFits rq → cappedRejectsRq rq = false) :
    certPreT E (.capped c) rq log T ⊢ certPreT E c rq log T :=
  certPreT_mono E _ c rq log T (fun oc h => chainStep_capped_inner c rq log oc hk hq h)

/-- **A backend the tie does not refute** (2026-11-06, the server track's sixth session): the
tie at `B` is not inconsistent. For the server's tie (`srvBkTie d`, `B = d`) this is `B = d`
(`InvApplier.tieOk_srv`). A pure fact, so a method that hands the tie on (into `kvOwn`) can keep it
beside the reader token it gives back (`bkRTOf`). -/
def tieOk (E : AEnv GF) (B : mvcc.KBReal) : Prop := ¬ (E.BkTie B ⊢ iprop(False))

open Iris.ProofMode in
/-- The tie at `B` gives `tieOk E B` (kept). -/
theorem tieOk_of (E : AEnv GF) (B : mvcc.KBReal) : E.BkTie B ⊢ E.BkTie B ∗ ⌜tieOk E B⌝ := by
  by_cases h : (E.BkTie B ⊢ iprop(False))
  · iintro H
    ihave Hf := h $$ H
    iexfalso; iexact Hf
  · iintro H
    iframe H
    ipureintro; exact h

/-- **A reader token given back** (2026-11-06, the server track's sixth session; until then
`∃ B, bkRT B`, which lost the backend, so the apply thread could not lend it to the next entry):
the reader token of a backend `B` the tie does not refute (`tieOk`). The writing methods' and
`dispatch`'s/`Apply`'s postconditions give it back. -/
def bkRTOf (E : AEnv GF) : IProp GF := iprop(∃ B : mvcc.KBReal, ⌜tieOk E B⌝ ∗ bkRT B)

open Iris.ProofMode in
/-- The reader token of the tie's backend, given back. -/
theorem bkRTOf_intro (E : AEnv GF) (B : mvcc.KBReal) :
    E.BkTie B ∗ bkRT B ⊢ E.BkTie B ∗ bkRTOf E := by
  iintro ⟨Ht, Hrt⟩
  icases tieOk_of E B $$ Ht with ⟨Ht, %Hok⟩
  iframe Ht
  iunfold bkRTOf
  iexists B
  iframe Hrt
  ipureintro; exact Hok

/-- **A write-back token of the tie's backend** (auth-schema-fix F1, 2026-11-12): a write-back
token (`bkWT`) of the backend `d` that the environment's tie names (every backend the tie allows is
`d`). What an admin request's batch transactions spend in the mode `on`: the auth store's
`authBatchTx.Unlock` is `tx.Unlock(); tx.Commit()` (server/storage/schema/auth.go:112), each a
write-back of the backend. -/
def bkWTFor (E : AEnv GF) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, ⌜∀ B, (E.BkTie B ⊢ iprop(⌜B = d⌝))⌝ ∗ bkWT d)

omit package_sem in
open Iris.ProofMode in
/-- At a tie naming one backend `d` (the server's, `srvBkTie d`), `bkWTFor` is `d`'s token. -/
theorem bkWTFor_tie (E : AEnv GF) (d : mvcc.KBReal) (hd : E.BkTie = fun B => iprop(⌜B = d⌝)) :
    bkWTFor E ⊢ bkWT d := by
  iintro H
  iunfold bkWTFor at H
  icases H with ⟨%d', %h, Hw⟩
  have h' : d = d' := by
    apply Iris.pure_soundness (PROP := IProp GF)
    refine (Iris.BI.pure_intro (rfl : d = d)).trans ?_
    have := h d
    rw [hd] at this
    exact this
  subst h'
  iexact Hw

omit package_sem in
open Iris.ProofMode in
/-- The token of the tie's backend `d`, at a tie naming `d`. -/
theorem bkWTFor_intro (E : AEnv GF) (d : mvcc.KBReal) (hd : E.BkTie = fun B => iprop(⌜B = d⌝)) :
    bkWT d ⊢ bkWTFor E := by
  iintro Hw
  iunfold bkWTFor
  iexists d
  iframe Hw
  ipureintro
  intro B
  rw [hd]

omit package_sem in
open Iris.ProofMode in
/-- The token of the tie's backend is a token of the backend `B` the tie names (the tie kept). -/
theorem bkWTFor_at (E : AEnv GF) (B : mvcc.KBReal) :
    E.BkTie B ∗ bkWTFor E ⊢ E.BkTie B ∗ bkWT B := by
  iintro ⟨Ht, H⟩
  iunfold bkWTFor at H
  icases H with ⟨%d, %h, Hw⟩
  by_cases hB : B = d
  · subst hB; iframe Ht Hw
  · ihave %hBd := (h B) $$ Ht
    exact absurd hBd hB

/-- **The write-back tokens an admin request is given** (auth-schema-fix F1, 2026-11-12): three
`bkWTFor`, the most an on-mode admin request spends (`AuthEnable`'s: two for its batch's
`Unlock`, one for its `ForceCommit`); each request uses what it needs and drops the rest. -/
def adminWTs (E : AEnv GF) : IProp GF := iprop(bkWTFor E ∗ bkWTFor E ∗ bkWTFor E)

/-- (I-L; D67 step (B), ledger 2026-12-13) **The read the batch-lock holder of the backend `B` lends its hook**
(`rtHeldBL`): what the apply thread's KV arm's contracts lend the server's hook. -/
abbrev bkRd (B : mvcc.KBReal) : Loc → backend.RView → IProp GF := backend.rtHeldBL B.γB B.P B.be

/-- (I-L; D67 step (B)) **No read lent** (the default of the preconditions the auth-on admin arm shares with the KV
arm: `mPre`, `mPreW`, `kvOwnPre`, `bkToks`; its admin steps are not ported to the read, step (A)). -/
abbrev noRd : mvcc.KBReal → Loc → backend.RView → IProp GF := fun _ _ _ => iprop(True)

/-- **The common precondition of a writing method** (`info`: the principal, A3; strict M1,
2026-11-05: the draft's `mPreA`): the apply thread's resources without the backend's share, the
chain's, and the backend's share with the critical-section contract at its lock's invariant, at
the backend `B` the tie names. -/
def mPre (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (log : mvcc.Log) (Pre Q Post : IProp GF)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      csContractA (E.Pk B) E.f Pre Q Post (BLf B))

/-- **`mPre` at the live set `T`** (auth-lease S3a2, Draft §1): `mPre`'s resources with `leasesLive`'s live set
named (`mPre_iff_at`). -/
def mPreAt (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel)
    (log : mvcc.Log) (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLiveAt E (mvcc.stateAfter log) T ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      csContractK Ch c rq log true T X (E.Pk B) E.f Pre Q Post (bkRd B))

/-- **`mPre` with the KV writer's contract** (d6 round (B) B1, 2026-12-08): `mPre`'s text with `csContractK` at the
channel `Ch` and the method's `c rq log` (`deletePre`, `revokePre`; the admin steps retain `mPre`). -/
def mPreK (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (rq : IRRModel) (log : mvcc.Log) (X : Outcome → Prop) (Pre Q Post : IProp GF) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      csContractK Ch c rq log false [] X (E.Pk B) E.f Pre Q Post (bkRd B))

open Iris.ProofMode in
/-- **`mPreK` is `mPreAt` at some live set** (a request whose outcomes `leaseExactL` does not read: the contract's
live set moves, `csContractK_relive`). -/
theorem mPreK_iff_at (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) {X : Outcome → Prop}
    (Pre Q Post : IProp GF) (hp : dispatchKind rq ≠ .put) (ht : dispatchKind rq ≠ .txn) :
    mPreK E Ch c a info rq log X Pre Q Post ⊣⊢ ∃ T, mPreAt E Ch c a info rq log T X Pre Q Post := by
  constructor
  · unfold mPreK leasesLive mPreAt leasesLiveAt
    iintro ⟨Hw, ⟨%L, Hk, Hu, Hlt⟩, Hrd, Hres, %B, Hb1, Hb2, Hb3, Hb4, Hcs⟩
    iexists L; iframe Hw Hk Hu Hlt Hrd Hres
    iexists B; iframe Hb1 Hb2 Hb3 Hb4
    iapply csContractK_relive Ch c rq log false true [] L _ E.f Pre Q Post hp ht $$ Hcs
  · unfold mPreK leasesLive mPreAt leasesLiveAt
    iintro ⟨%L, Hw, ⟨Hk, Hu, Hlt⟩, Hrd, Hres, %B, Hb1, Hb2, Hb3, Hb4, Hcs⟩
    iframe Hw Hrd Hres
    isplitl [Hk Hu Hlt]
    · iexists L; iframe
    iexists B; iframe Hb1 Hb2 Hb3 Hb4
    iapply csContractK_relive Ch c rq log true false L [] _ E.f Pre Q Post hp ht $$ Hcs

/-- The common postcondition of a writing method that leaves the log as it is (the chain's
resources at some principal: `UserGet` and `RoleGet` reset the auth layer's `authInfo` when
they reject). -/
def mPost (E : AEnv GF) (c : Chain) (a : GoInterface) (log : mvcc.Log)
    (Pre Post : IProp GF) : IProp GF :=
  iprop(kvOwn E log ∗ chainResAny c a ∗ (Post ∨ Pre))

/-- **`mPost` with the no-lock fact `φ`** (T10 step 2): the admin steps' (`AuthSteps`,
`AuthStepsX`), whose `Pre` disjunct (returned without the batch lock) carries the store's fact
(`err ≠ nil`, or the flag already as the step would set it), the authority's being unchanged. -/
def mPostF (E : AEnv GF) (c : Chain) (a : GoInterface) (log : mvcc.Log)
    (Pre Post : IProp GF) (φ : Prop) : IProp GF :=
  iprop(kvOwn E log ∗ chainResAny c a ∗ (Post ∨ (Pre ∗ ⌜φ⌝)))

/-- **`mPre` with the backend's tokens** (strict M1, 2026-11-05, decided by the coordinator): for
the methods whose components write the backend themselves (the lessor's grant and checkpoint, the
alarm and auth stores), a write-back token and a reader token of the backend `B` (`bkWT`, `bkRT`,
in place of mvcc's `storeWT`/`storeRT`). -/
def mPreW (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) :
    IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗ bkWT B ∗ bkRT B ∗
      csContractA (E.Pk B) E.f Pre Q Post (BLf B))

/-- Its postcondition: `mPost`'s, and the reader token back. -/
def mPostW (E : AEnv GF) (c : Chain) (a : GoInterface) (log : mvcc.Log)
    (Pre Post : IProp GF) : IProp GF :=
  iprop(mPost E c a log Pre Post ∗ bkRTOf E)

/-- The precondition of a method that writes only with `shouldApplyV3` (`v3`: the cluster's):
`cPre v3`, the critical-section contract with `v3`, else `Pre` alone, with the backend's tokens. -/
def mPreV (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log)
    (Pre Q Post : IProp GF)
    -- (I-L; D67 lead 24) the close the writer spends (`cPreC`): by default the contract's own
    (CL : mvcc.KBReal → IProp GF := fun B => iprop(Q ={⊤}=∗ E.Pk B ∗ Post)) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗ bkWT B ∗ bkRT B ∗
      cPreC v3 (E.Pk B) E.f Pre Q Post (bkRd B) (CL B))

/-- I-L. (D67 lead 24) **The cluster writers' close at the rest model `rs` and the request `cr`**: the backend's
`rbCloseS` at the environment's `PrB`, from the cluster's buckets at `rs` to their contents after `cr` (with `v3`);
`DowngradeInfoSet` (written through `E.RW`, which the server does not issue) keeps the contract's own close. -/
def clusterClV (v3 : Bool) (E : AEnv GF) (cr : ClusterReq) (rs : RestM) (Q Post : IProp GF) :
    mvcc.KBReal → IProp GF :=
  match cr with
  | .dg _ => fun B => iprop(Q ={⊤}=∗ E.Pk B ∗ Post)
  | cr => fun B => backend.rbCloseS B.γB (E.Pk B) Q Post (E.PrB B) membership.clusterBkts rs.bk (cr.eff v3 rs).bk

/-- I-L. (D67 lead 24) `clusterClV`'s close at `ClusterVersionSet`, as `isCluster`'s row takes it. -/
theorem cPreC_clusterClV_ver (v3 : Bool) (E : AEnv GF) (v : GoString) (rs : RestM) (P : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF) (B : mvcc.KBReal) :
    cPreC v3 P f Pre Q Post BL (clusterClV v3 E (.ver v) rs Q Post B) ⊢
      cPreC v3 P f Pre Q Post BL (backend.rbCloseS B.γB (E.Pk B) Q Post (E.PrB B) membership.clusterBkts rs.bk
        (restSetVersion v3 v rs).bk) := .rfl

/-- I-L. (D67 lead 24) `clusterClV`'s close at `ClusterMemberAttrSet`, as `isCluster`'s row takes it. -/
theorem cPreC_clusterClV_attr (v3 : Bool) (E : AEnv GF) (a : MemberAttrModel) (rs : RestM) (P : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF) (B : mvcc.KBReal) :
    cPreC v3 P f Pre Q Post BL (clusterClV v3 E (.attr a) rs Q Post B) ⊢
      cPreC v3 P f Pre Q Post BL (backend.rbCloseS B.γB (E.Pk B) Q Post (E.PrB B) membership.clusterBkts rs.bk
        (restUpdateAttrs v3 ⟨a.memberID, a.name, a.clientURLs⟩ rs).bk) := .rfl

/-- Its postcondition: `cPost v3` (`Post ∨ (Pre ∗ ⌜φ⌝)` with `v3`, else `Pre`: no write; `φ` the
no-lock outcome's model fact, T10 step 2), the reader token back. -/
def mPostV (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log)
    (Pre Post : IProp GF) (φ : Prop) : IProp GF :=
  iprop(kvOwn E log ∗ chainRes c a info ∗ cPost v3 Pre Post φ ∗ bkRTOf E)

/-- I-L. Each half of the compaction right is an eighth of the revision. -/
def cmpLoanHalf (E : AEnv GF) (c : Int) : IProp GF :=
  ghostVar E.γs.cr (1 : Qp).half.half.half c

def cmpShare (loan : Bool) : Qp :=
  if loan = false then (1 : Qp).half.half else (1 : Qp).half.half.half

def cmpRight (loan : Bool) (E : AEnv GF) (c : Int) : IProp GF :=
  ghostVar E.γs.cr (cmpShare loan) c

/-- I-L. With a shared writer, a successful Compact borrows the second half
of the right from the hook. The caller puts the new revision back after the
physical write. Errors leave the initial resource untouched. -/
def cmpCS (loan : Bool) (E : AEnv GF) (P Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (rev : w64) : IProp GF :=
  if loan = false then csContractA P E.f Pre Q Post BL
  else iprop(Pre ∗ ⌜E.f ≠ func.nil⌝ ∗ ∃ c : Int,
    mvcc.api.hookRun P E.f Pre iprop(Q ∗ cmpLoanHalf E c) BL ∗
      (⌜c < sint.Z rev⌝ -∗ Q ∗ cmpLoanHalf E (sint.Z rev) ={⊤}=∗ P ∗ Post))

/-- Only the dispatched v3 Compact can borrow the link's revision share.
The old writer and the split writer can have the same rest-bucket predicate. -/
def cmpLoanRev (v3 : Bool) (Ch : KChan GF) (rq : IRRModel) : Option w64 :=
  if v3 = true ∧ dispatchKind rq = .compaction ∧ Ch.loan = true then rq.compaction else none

theorem cmpLoanRev_other (v3 : Bool) (Ch : KChan GF) (rq : IRRModel)
    (h : dispatchKind rq ≠ .compaction) : cmpLoanRev v3 Ch rq = none := by
  simp [cmpLoanRev, h]

theorem cmpLoanRev_plain (v3 : Bool) (Ch : KChan GF) (rq : IRRModel)
    (h : Ch.loan = false) : cmpLoanRev v3 Ch rq = none := by
  simp [cmpLoanRev, h]

/-- **The apply thread's resources at `log` with the contract of a write with `v3`**
(`uberApplier.Apply`'s and `dispatch`'s, strict M1, 2026-11-05: `kvOwn` with the contract at the
batch lock of the backend `kvBk` holds, and the backend's tokens for the components' writes). -/
def kvOwnPre (v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF) (cl : w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗ bkWT B ∗ bkRT B ∗
      (match cmpLoanRev v3 Ch rq with
       | some rev => cmpCS true E (E.Pk B) Pre Q Post (BLf B) rev
       | none => cPreKL v3 Ch c rq log E.lg T X (E.Pk B) E.f Pre Q Post (BLf B) B E.γck cl))

/-- I-L. (D67 lead 24, #92 7684477250) **A request whose write is to its rest buckets alone**: a cluster save
(`ClusterVersionSet`, `ClusterMemberAttrSet`), an alarm request (#89 piece E, 2026-12-24): the kinds whose write the
installed writer closes with one `rbCloseS` (`writerCluster_pre`), the bucket write and the entry's consistent index in
one batch. -/
def restWrRq (rq : IRRModel) : Prop :=
  dispatchKind rq = .clusterVersionSet ∨ dispatchKind rq = .clusterMemberAttrSet ∨ dispatchKind rq = .alarm

/-- **The buckets a `restWrRq` request writes**: the alarm bucket for an alarm request, else the cluster's. -/
def restWrBkts (rq : IRRModel) : GoString → Prop :=
  if dispatchKind rq = .alarm then (· = go!"alarm") else membership.clusterBkts

theorem restWrBkts_alarm {rq : IRRModel} (h : dispatchKind rq = .alarm) : restWrBkts rq = (· = go!"alarm") := by
  unfold restWrBkts; rw [if_pos h]

theorem restWrBkts_cluster {rq : IRRModel} (h : dispatchKind rq ≠ .alarm) : restWrBkts rq = membership.clusterBkts := by
  unfold restWrBkts; rw [if_neg h]

/-- I-L. (D67 lead 24) **The installed writer's close of a rest-bucket write** at the rest model `rs` (the `E.RO rs` of
`Apply`): the backend's `rbCloseS` at `E.PrB`, from the request's buckets (`restWrBkts`) at `rs` to `restAfter rq true rs`. -/
def restWrCl (E : AEnv GF) (rq : IRRModel) (rs : RestM) (Q Post : IProp GF) : mvcc.KBReal → IProp GF :=
  fun B => backend.rbCloseS B.γB (E.Pk B) Q Post (E.PrB B) (restWrBkts rq) rs.bk (restAfter rq true rs).bk

/-- I-L. (D67 lead 24) **`kvOwnPre` with the installed writer's cluster close** in place of the KV writer's
(`csContractK`): with `v3`, the hook's `Pre` and run and `restWrCl` for the tied backend; without, `Pre`. -/
def kvOwnPreC (v3 : Bool) (E : AEnv GF) (rq : IRRModel) (log : mvcc.Log) (rs : RestM) (Pre Q Post : IProp GF)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗ bkWT B ∗ bkRT B ∗
      cPreC v3 (E.Pk B) E.f Pre Q Post (BLf B) (restWrCl E rq rs Q Post B))

/-- I-L. (D67 lead 24) **`Apply`'s and `dispatch`'s write resources**: the installed writer's (`cc`, a
rest-bucket write only) or the ordinary `kvOwnPre`. -/
def kvOwnPreO (cc v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) (X : Outcome → Prop) (rs : RestM) (Pre Q Post : IProp GF) (cl : w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  if cc then kvOwnPreC v3 E rq log rs Pre Q Post BLf else kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf

/-- I-L. (D67 lead 24, codex-1 7684378427) **Which close a write brings**: the installed writer's only for a rest-bucket
write (`restWrRq`), and the ordinary one for such a write with `v3` only where `E.PrB` is trivial. -/
def ccOk (cc v3 : Bool) (E : AEnv GF) (rq : IRRModel) : Prop :=
  (cc = true → restWrRq rq) ∧ (v3 = true → cc = false → (restWrRq rq ∨ dispatchKind rq = .leaseRevoke) →
    E.PrB = (fun _ _ => iprop(True)) ∧ (dispatchKind rq = .leaseRevoke → E.rawTag = none))

/-- The postcondition of a KV method on `rq`: an outcome of the chain, its answer `R`, the log
it commits, and the request's class for the principal `info` (A3, `chainClass`) and its lease class
at the owner's item map of the state before it (`chainLeaseClass`, the lease-keys plan). The
contract's `Pre` (no batch lock taken) comes with the no-lock outcome's model fact (T10 step 2): the
outcome left the log, and `N oc` (the method's further fact: `LeaseRevoke`'s live set and rest
state). `N` defaults to `fun _ => True`, which every user but the three `LeaseRevoke` specs keeps. -/
def kvPost (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (rq : IRRModel) (log : mvcc.Log) (R : Outcome → IProp GF) (Pre Post : IProp GF)
    (N : Outcome → Prop := fun _ => True) : IProp GF :=
  iprop(∃ oc : Outcome, ⌜chainStep backendStep c rq log oc⌝ ∗ R oc ∗
    kvOwn E (oc.logAfter log) ∗ chainRes c a info ∗
    (Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ N oc⌝)) ∗ chainClass E.authMode info c rq oc ∗
    chainLeaseClass E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) c rq oc)

/-- **A floor met** (the vertical slice's unit V2): an outcome where the backend ran (`applied`)
ran at a log extending the floor `F` (a certified log the request's client saw: the backend
opens its transaction at the longer of `F` and the sole writer's log, `txn.pinned_floor`). -/
def floorOkO (F log : mvcc.Log) (oc : Outcome) : Prop :=
  ∀ (l : mvcc.Log) (b : Bool), oc = .applied l b → F <+: log

/-- The postcondition of a KV method on `rq` with a floor `F` (unit V2): `kvPost`'s, the outcome
meeting the floor; (auth-lease S3a, Draft rev 5 §3a, N1 (ii′)) the thread's resources at a live set
`L` against which the outcome is lease-exact (`leaseExactL`, `kvOwnAt`). The no-lock fact and its
`N` (default `fun _ => True`) as in `kvPost`. -/
def kvPostF (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (rq : IRRModel) (log F : mvcc.Log) (R : Outcome → IProp GF) (Pre Post : IProp GF)
    (N : Outcome → Prop := fun _ => True) : IProp GF :=
  iprop(∃ oc : Outcome, ⌜chainStep backendStep c rq log oc ∧ floorOkO F log oc⌝ ∗ R oc ∗
    (∃ L : List w64, ⌜leaseExactL L rq log oc⌝ ∗ kvOwnAt E (oc.logAfter log) L) ∗
    chainRes c a info ∗ (Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ N oc⌝)) ∗ chainClass E.authMode info c rq oc ∗
    chainLeaseClass E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) c rq oc)

/-- `Put(r)`'s precondition: `r` is `rq`'s put `o`; (auth-lease S3a2, Draft §1) the certificate of the outcomes
lease-exact at the live set `T` of the method's resources (`certPreT`, `mPreAt`), the caller picking `T`. -/
def putPre (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(⌜rq.put = some o ∧ dispatchKind rq = .put ∧ putOk log ∧
      o.key.length ≤ etcdKeyMax ∧ o.val.length ≤ etcdKeyMax⌝ ∗ txn.putRequestIs r o ∗
    ∃ T : List w64, ⌜winTgt E.win rq log T⌝ ∗ certPreT E c rq log T ∗ mPreAt E Ch c a info rq log T (fun _ => True) Pre Q Post)

/-- `DeleteRange(r)`'s precondition. -/
def deletePre (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(⌜rq.deleteRange = some o ∧ dispatchKind rq = .deleteRange ∧ delOk log o⌝ ∗
    certPre E c rq log ∗ txn.deleteRangeRequestIs r o ∗ mPreK E Ch c a info rq log (fun _ => True) Pre Q Post ∗
    ∃ T : List w64, ⌜winTgt E.win rq log T⌝)

/-- `Range(r)`'s precondition (a read: no contract). -/
def rangePre (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) : IProp GF :=
  iprop(⌜rq.range = some o ∧ dispatchKind rq = .range ∧ rangeOk log o⌝ ∗
    txn.rangeRequestIs r o ∗ kvOwn E log ∗ chainRes c a info)

/-- `Range(r)`'s postcondition. -/
def rangePost (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(∃ oc : Outcome, ⌜chainStep backendStep c rq log oc⌝ ∗ rangeOutcomeIs log o resp err oc ∗
    kvOwn E (oc.logAfter log) ∗ chainRes c a info ∗ chainClass E.authMode info c rq oc)

/-- `Txn(r, skip)`'s precondition (auth-lease S3a2: the certificate at the live set, as `putPre`). -/
def txnPre (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (t : TxnModel) (log : mvcc.Log) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(⌜rq.txn = some t ∧ dispatchKind rq = .txn ∧ txn.TxnPreA log t ∧ putOk log ∧
      t.putsLe etcdKeyMax⌝ ∗
    txn.txnRequestIs r t ∗
    -- (#89 step 3) the request as the wire has it, the transaction `Cost` reads (the capped applier)
    (∃ tw, ⌜rq.txnW = some tw⌝ ∗ txn.txnRequestIsW r tw) ∗
    ∃ T : List w64, ⌜winTgt E.win rq log T ∧ txn.txnKeysNodup t⌝ ∗ certPreT E c rq log T ∗
      mPreAt E Ch c a info rq log T (fun _ => True) Pre Q Post)

/-- On an ordinary journaled server each successful table change
executes the writer callback under the lessor lock. -/
def domainTransfer (E : AEnv GF) (T L : List w64) (ok : Prop) : IProp GF :=
  match E.rawTag with
  | none => iprop(True)
  | some (δ,W) => iprop(⌜ok⌝ -∗ leaseTags.step δ (mvccLeases E.γ) W T L)

open Classical in
open Iris.ProofMode in
theorem domainTransfer_open (E : AEnv GF) (T L : List w64) (ok : Prop) (hp : rawDomain E) :
    domainTransfer E T L ok ∗ domainGateAt E T ⊢
      ∃ D, lease.domainPre D (mvccLeases E.γ) L ok ∗
        (lease.domainPost D (mvccLeases E.γ) -∗ domainGateAt E (if ok then L else T)) := by
  unfold domainTransfer domainGateAt
  cases E.rawTag with
  | none =>
    simp only [domainGate]
    iintro ⟨-,H⟩
    iexists none
    simp only [lease.domainPre,lease.domainPost,Option.getD_none]
    isplitl
    · iapply H; ipureintro; exact hp
    iintro H -; iexact H
  | some p =>
    obtain ⟨δ,W⟩ := p
    simp only [leaseTags.step]
    iintro ⟨H,Hg⟩
    iexists some (leaseTags.gate δ W (if ok then L else T))
    simp only [lease.domainPre,lease.domainPost,Option.getD_some]
    isplitl
    · by_cases h : ok
      · simp only [ite_eq_left h]
        iapply H $$ %h Hg
      simp only [ite_eq_right h]
      iexact Hg
    iintro H; iexact H

/-- **What a revocation takes beside the method's resources** (the lease-revoke plan, D4): the
range deleter held (`rdHeld`), the revocable lessor, the rest at `rs`; (the lease-expiry plan's X7,
"the revoke post names the outcome", 2026-11-04) the apply thread's half of the live set at `T`
(`ltHalf`, the other half is `kvOwn`'s `leasesLive`) and the revocable mode. (Until then a cluster
that granted none, `E.lg = false`.) -/
def revokeRes (E : AEnv GF) (T : List w64) (rs : RestM) (id : w64) : IProp GF :=
  iprop(rdHeld E ∗ lease.lessorRevocable (mvccLeases E.γ) ∗ ltHalf E T ∗ E.RO rs ∗
    domainTransfer E T (T.filter (· != id)) (id ∈ T) ∗
    ⌜E.lm = .revocable ∧ E.PrB = (fun _ _ => iprop(True))⌝)

/-- **What `dispatch` holds for a revocation** (the lease-expiry plan's X7, 2026-11-04): the
lessor's range deleter (`rdHeld`, the apply thread's) and its mode revocable, for a request
dispatched as a revocation; nothing otherwise. Taken and given back by `dispatch` and `Apply`. -/
def revokeOwn (E : AEnv GF) (rq : IRRModel) : IProp GF :=
  if dispatchKind rq = .leaseRevoke then
    iprop(rdHeld E ∗ lease.lessorRevocable (mvccLeases E.γ))
  else iprop(True)

theorem revokeOwn_nonRevoke (E : AEnv GF) (rq : IRRModel) (h : dispatchKind rq ≠ .leaseRevoke) :
    revokeOwn (GF := GF) E rq = iprop(True) := by
  unfold revokeOwn; rw [if_neg h]

/-- **The second write-back token of a lease-primary request** (lease-timing, fix8, ledger 2026-12-08 "fix8's
promote branch"): `ApplyLeasePrimary` runs `ForceCommit` after its transaction's `Unlock`, each a write-back of
the backend; a token of the tie's backend for a request dispatched as a lease-primary claim, nothing otherwise
(as `revokeOwn`). The server gives one of the entry's admin tokens (`adminWTs`), which a lease-primary request,
not an admin one, leaves unused. Consumed. (#90 r47, ledger 2026-12-09 r47) With the claim `cl` it is applied at
not wrapping when it moves (`cl + 1`), if dispatched with `v3` (the server's, from the applied index: the claim counts
the applied `LeasePrimary` entries); `lpOk`'s `ApplyLeasePrimary` takes it. -/
def lpWT (E : AEnv GF) (rq : IRRModel) (cl : w64) (v3 : Bool) : IProp GF :=
  if dispatchKind rq = .leasePrimary then iprop(bkWTFor E ∗ ⌜v3 = true → uint.Z cl + 1 < 2 ^ 64⌝)
  else iprop(True)

theorem lpWT_nonPrimary (E : AEnv GF) (rq : IRRModel) (cl : w64) (v3 : Bool) (h : dispatchKind rq ≠ .leasePrimary) :
    lpWT (GF := GF) E rq cl v3 = iprop(True) := by
  unfold lpWT; rw [if_neg h]

theorem lpWT_primary (E : AEnv GF) (rq : IRRModel) (cl : w64) (v3 : Bool) (h : dispatchKind rq = .leasePrimary) :
    lpWT (GF := GF) E rq cl v3 = iprop(bkWTFor E ∗ ⌜v3 = true → uint.Z cl + 1 < 2 ^ 64⌝) := by
  unfold lpWT; rw [if_pos h]

/-- (S5c of the promise ghost, ledger 2026-12-10 pg19) **A lease-primary request's promotion evidence**: for a
request dispatched as a lease-primary claim with `v3`, the environment's evidence `E.LPEv` for the claim `cl + 1` of
its member at the live set `T`; nothing otherwise (as `lpWT`). Consumed: `dispatch` hands it to `lpOk`'s
`ApplyLeasePrimary`. -/
def lpEv (E : AEnv GF) (rq : IRRModel) (cl : w64) (T : List w64) (v3 : Bool) (Post : IProp GF) : IProp GF :=
  if dispatchKind rq = .leasePrimary ∧ v3 = true then
    iprop(∀ member : w64, ⌜rq.leasePrimary = some member⌝ -∗ E.LPEv member (cl + W64 1) T ∗
      ∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ E.lpForce member (cl + W64 1) B Post)
  else iprop(True)

theorem lpEv_nonPrimary {Post : IProp GF} (E : AEnv GF) (rq : IRRModel) (cl : w64) (T : List w64) (v3 : Bool)
    (h : dispatchKind rq ≠ .leasePrimary) : lpEv (GF := GF) E rq cl T v3 Post = iprop(True) := by
  unfold lpEv; rw [if_neg (fun h' => h h'.1)]

theorem lpEv_v2 {Post : IProp GF} (E : AEnv GF) (rq : IRRModel) (cl : w64) (T : List w64) :
    lpEv (GF := GF) E rq cl T false Post = iprop(True) := by
  unfold lpEv; rw [if_neg (fun h' => Bool.false_ne_true h'.2)]

/-- The grant's evidence at the claim and requested TTL. The ordinary
and crash writers both consume this only at a successful grant: one the chain `c` lets through (`grantGoes`: the capped
applier refuses every grant, `apply/capped.go:43-45`) and the lessor accepts. -/
def grantPayload (E : AEnv GF) (c : Chain) (rq : IRRModel) (cl : w64) (T : List w64) : IProp GF :=
  iprop(∀ g : LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ -∗ ⌜grantGoes c rq = true ∧ grantIdsOk T g.id g.ttl⌝ -∗
    E.GrantEv g.id (uint.nat cl) ∗ E.GrantTtlEv g.id g.ttl)

/-- The ordinary grant caller supplies its actual tied backend. This
avoids requiring the installed crash writer to authorize arbitrary writes. -/
def grantBackendAt (E : AEnv GF) : IProp GF :=
  iprop(⌜E.PrB = (fun _ _ => iprop(True))⌝ ∗
    □ ∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ grantBackend B (E.Pk B))

instance grantBackendAt_persistent (E : AEnv GF) : Persistent (grantBackendAt E) := by
  unfold grantBackendAt; infer_instance

def grantTransfer (E : AEnv GF) (c : Chain) (rq : IRRModel) (T : List w64) (g : LeaseGrantModel) : IProp GF :=
  domainTransfer E T (T ++ [g.id]) (grantGoes c rq = true ∧ grantIdsOk T g.id g.ttl)

def grantEv (E : AEnv GF) (c : Chain) (rq : IRRModel) (cl : w64) (T : List w64) (v3 : Bool) : IProp GF :=
  if dispatchKind rq = .leaseGrant ∧ v3 = true then
    iprop(grantBackendAt E ∗ grantPayload E c rq cl T ∗
      ∀ g : LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ -∗ grantTransfer E c rq T g)
  else iprop(True)

theorem grantEv_nonGrant (E : AEnv GF) (c : Chain) (rq : IRRModel) (cl : w64) (T : List w64) (v3 : Bool)
    (h : dispatchKind rq ≠ .leaseGrant) : grantEv (GF := GF) E c rq cl T v3 = iprop(True) := by
  unfold grantEv; rw [if_neg (fun h' => h h'.1)]

theorem grantEv_v2 (E : AEnv GF) (c : Chain) (rq : IRRModel) (cl : w64) (T : List w64) :
    grantEv (GF := GF) E c rq cl T false = iprop(True) := by
  unfold grantEv; rw [if_neg (fun h' => Bool.false_ne_true h'.2)]

omit package_sem in
/-- A grant's evidence asked at one layer of the chain is the inner layer's, when both let the same grants through. -/
theorem grantEvd_congr (E : AEnv GF) {c c' : Chain} (rq : IRRModel) (cl : w64) (T : List w64) (g : LeaseGrantModel)
    (h : grantGoes c rq = grantGoes c' rq) :
    grantBackendAt E ∗ grantTransfer E c rq T g ∗
        (⌜grantGoes c rq = true ∧ grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl) ∗ E.GrantTtlEv g.id g.ttl) ⊢
      grantBackendAt E ∗ grantTransfer E c' rq T g ∗
        (⌜grantGoes c' rq = true ∧ grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl) ∗ E.GrantTtlEv g.id g.ttl) := by
  unfold grantTransfer; rw [h]

omit package_sem in
open Iris.ProofMode in
/-- An entry's admin tokens give a lease-primary request's second token (one of them; nothing otherwise), at a claim
`cl` that does not wrap when the request moves it. -/
theorem lpWT_of_adminWTs (E : AEnv GF) (rq : IRRModel) (cl : w64) (v3 : Bool)
    (h : v3 = true → uint.Z cl + 1 < 2 ^ 64) : adminWTs E ⊢ lpWT E rq cl v3 := by
  iintro H
  iunfold adminWTs at H
  icases H with ⟨H1, -, -⟩
  unfold lpWT
  split
  · iframe H1; ipureintro; exact h
  · itrivial

/-- **What it gives back, by the outcome `o`** (R6; X7's "names the outcome"): the range deleter,
the revocable lessor, the half at `revokeIds` (the live set without the lease when applied) and the
rest at `revokeRest` (the lease's record deleted when it was live, `id ∈ T`); (X6, 2026-11-04) the
answer of the response `resp` and error `err` (`revokeAnswer`: without error, its header). -/
def revokeResAfter (E : AEnv GF) (rq : IRRModel) (T : List w64) (rs : RestM) (resp : Loc)
    (err : GoInterface) (o : Outcome) : IProp GF :=
  iprop(rdHeld E ∗ lease.lessorRevocable (mvccLeases E.γ) ∗
    ltHalf E (revokeIds rq true o T) ∗ E.RO (revokeRest T rq true o rs) ∗
    revokeAnswer E rq T
      (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty) #resp) err)

/-- `LeaseRevoke(r)`'s precondition (the lease-revoke plan, R3, 2026-10-31): the request's, room
for a revision (`putOk`: `rqOk` keeps excluding the kind for `dispatch`), the certificate, the
write token, the method's resources and the revocation's (`revokeRes`). Strict M1, 2026-11-05 (the
migration's choice): the state's size bound `(stateAfter log).length ≤ 2 ^ 62`, the lessor's sort
premise (`revokeClause`), which the server derives from the writer's receipt
(`srvApplyKV_small`: a live key-value is a change, `receiptBound ≤ 2 ^ 48`). -/
def revokePre (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log) (T : List w64) (rs : RestM)
    (Pre Q Post : IProp GF) : IProp GF :=
  iprop(⌜rq.leaseRevoke = some id ∧ dispatchKind rq = .leaseRevoke ∧ putOk log ∧
      (mvcc.stateAfter log).length ≤ 2 ^ 62⌝ ∗
    certPre E c rq log ∗
    leaseRevokeIs r id ∗ mPreK E Ch c a info rq log (fun _ => True) Pre Q Post ∗ revokeRes E T rs id ∗ ⌜winTgt E.win rq log T⌝)

/-! ### The backend's posts: no chain resources, the trivial class -/

theorem chainClass_backend {M : auth.AuthMode} {info : go_etcd_io.etcd.server.v3.auth.AuthInfo}
    {rq : IRRModel} {oc : Outcome} : ⊢ chainClass (GF := GF) M info .backend rq oc := by
  simp only [chainClass]; iintro; itrivial

theorem chainResAny_backend {a : GoInterface} : ⊢ chainResAny (GF := GF) .backend a := by
  iintro; iunfold chainResAny; iexists zeroValDef; simp only [chainRes]; itrivial

theorem kvPostF_backend {E : AEnv GF} {a : GoInterface} {info : go_etcd_io.etcd.server.v3.auth.AuthInfo}
    {rq : IRRModel} {log F : mvcc.Log} {R : Outcome → IProp GF} {Pre Post : IProp GF}
    {N : Outcome → Prop} :
    (∃ oc : Outcome, ⌜chainStep backendStep .backend rq log oc ∧ floorOkO F log oc⌝ ∗ R oc ∗
      (∃ L : List w64, ⌜leaseExactL L rq log oc⌝ ∗ kvOwnAt E (oc.logAfter log) L) ∗
      chainRes .backend a info ∗ (Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ N oc⌝))) ⊢
      kvPostF E .backend a info rq log F R Pre Post N := by
  iintro ⟨%oc, %H, HR, Hkv, Hres, HPP⟩
  unfold kvPostF
  iexists oc
  iframe HR Hkv Hres HPP
  isplitr
  · ipureintro; exact H
  isplitl
  · iapply chainClass_backend
  · iapply chainLeaseClass_backend

theorem rangePost_backend {E : AEnv GF} {a : GoInterface} {info : go_etcd_io.etcd.server.v3.auth.AuthInfo}
    {rq : IRRModel} {o : OpFull} {log : mvcc.Log} {resp : Loc} {err : GoInterface} :
    (∃ oc : Outcome, ⌜chainStep backendStep .backend rq log oc⌝ ∗ rangeOutcomeIs log o resp err oc ∗
      kvOwn E (oc.logAfter log) ∗ chainRes .backend a info) ⊢
      rangePost E .backend a info rq o log resp err := by
  iintro ⟨%oc, %H, HR, Hkv, Hres⟩
  unfold rangePost
  iexists oc
  iframe HR Hkv Hres
  isplitr
  · ipureintro; exact H
  iapply chainClass_backend

theorem mPost_backend {E : AEnv GF} {a : GoInterface} {log : mvcc.Log} {Pre Post : IProp GF} :
    kvOwn E log ∗ (Post ∨ Pre) ⊢ mPost E .backend a log Pre Post := by
  iintro ⟨Hkv, HPP⟩
  unfold mPost
  iframe Hkv HPP
  iapply chainResAny_backend

theorem mPostF_backend {E : AEnv GF} {a : GoInterface} {log : mvcc.Log} {Pre Post : IProp GF}
    {φ : Prop} : kvOwn E log ∗ (Post ∨ (Pre ∗ ⌜φ⌝)) ⊢ mPostF E .backend a log Pre Post φ := by
  iintro ⟨Hkv, HPP⟩
  unfold mPostF
  iframe Hkv HPP
  iapply chainResAny_backend

/-- The request facts of a one-argument method that leaves the log as it is, by method: what
the layers read of the request (`R r`), or what the auth store reads of it (its request clauses,
`isAuthStore`: #89 step 1b, 2026-12-04, `notes/axiom-review/newauthstore-nofit.md`; until then
`True` for the requests passed on to the store, whose clauses took any `r`), `UserGrantRole`'s
role valid UTF-8 (`irrUtf8`); `True` only for `UserList`/`RoleList`, whose requests nothing reads.
The auth store's requests are admitted in the environment's mode only (`adminAdmitted`, the auth
plan's E2i; in no mode since #89 step 1d.0, 2026-12-05). -/
def reqFacts (E : AEnv GF) (m : GoString) (r : Loc) : IProp GF :=
  if m = go!"LeaseCheckpoint" then
    iprop((∃ cms : List CheckpointModel, leaseCheckpointIs r cms ∗
      ⌜cms.length ≤ 1 ∧ ∀ cm ∈ cms, cm.remainingTTL = W64 0⌝) ∗ E.RW)
  else if m = go!"Authenticate" then
    iprop(((∃ am : AuthenticateModel, authenticateIs r am) ∗ E.RW) ∗ ⌜adminAdmitted E.authMode⌝)
  else if m = go!"UserGet" then
    iprop(((∃ n : GoString, authUserGetIs r n) ∗ E.RW) ∗ ⌜adminAdmitted E.authMode⌝)
  else if m = go!"UserAdd" then
    iprop(((∃ m : UserAddModel, authUserAddIs r m ∗ ⌜m.name.length ≤ backend.maxKeySize⌝) ∗ E.RW) ∗
      ⌜adminAdmitted E.authMode⌝)
  else if m = go!"RoleAdd" then
    iprop(((∃ n : GoString, authRoleAddIs r n ∗ ⌜n.length ≤ backend.maxKeySize⌝) ∗ E.RW) ∗
      ⌜adminAdmitted E.authMode⌝)
  else if m = go!"RoleGet" then
    iprop(((∃ n : GoString, authRoleGetIs r n) ∗ E.RW) ∗ ⌜adminAdmitted E.authMode⌝)
  else if m = go!"UserDelete" then
    iprop(((∃ n : GoString, authUserDeleteIs r n) ∗ E.RW) ∗ ⌜adminAdmitted E.authMode⌝)
  else if m = go!"UserChangePassword" then
    iprop(((∃ cm : ChangePasswordModel, authUserChangePasswordIs r cm) ∗ E.RW) ∗
      ⌜adminAdmitted E.authMode⌝)
  else if m = go!"UserGrantRole" then
    iprop(((∃ ur : GoString × GoString, authUserGrantRoleIs r ur ∗ ⌜utf8Valid ur.2⌝) ∗ E.RW) ∗
      ⌜adminAdmitted E.authMode⌝)
  else if m = go!"UserRevokeRole" then
    iprop(((∃ nr : GoString × GoString, authUserRevokeRoleIs r nr) ∗ E.RW) ∗
      ⌜adminAdmitted E.authMode⌝)
  else if m = go!"RoleGrantPermission" then
    iprop(((∃ nw : GoString × Option auth.PermW, authRoleGrantPermissionIs r nw) ∗ E.RW) ∗
      ⌜adminAdmitted E.authMode⌝)
  else if m = go!"RoleRevokePermission" then
    iprop(((∃ rke : GoString × GoString × GoString, authRoleRevokePermissionIs r rke) ∗ E.RW) ∗
      ⌜adminAdmitted E.authMode⌝)
  else if m = go!"RoleDelete" then
    iprop(((∃ n : GoString, authRoleDeleteIs r n) ∗ E.RW) ∗ ⌜adminAdmitted E.authMode⌝)
  else iprop(E.RW ∗ ⌜adminAdmitted E.authMode⌝)

/-- **A cluster method's request facts** (D22, 2026-10-23): the request `r` of the method `m`
(`ClusterReq.method`) holds `cr`; `DowngradeInfoSet`'s with the write right `E.RW`. (The
cluster-rows stage, 2026-11-02: of the rest state `rs` the applier contract's cluster row binds,
`ClusterVersionSet`'s version not above the server's, `ClusterMemberAttrSet`'s member a member of
`rs.mem`: the specs' premises; `dispatch` takes them from `rqOk` and `restReqOk`. #102 item 11, 2026-12-22: and,
without `v3`, `rs` holding a cluster version; `DowngradeInfoSet`'s record not enabled,
`version.dgRecOk`.) -/
def clusterFacts (v3 : Bool) (E : AEnv GF) (m : GoString) (cr : ClusterReq) (r : Loc) (rs : RestM) : IProp GF :=
  match cr with
  | .ver v => iprop(⌜m = go!"ClusterVersionSet"⌝ ∗ clusterVersionSetIs r v ∗
      ⌜semverValid v ∧ semverAtMostServer v ∧ (v3 = false → clusterVerIn rs.bk)⌝)
  | .attr a => iprop(⌜m = go!"ClusterMemberAttrSet"⌝ ∗ memberAttrSetIs r a ∗
      ⌜(rs.mem.lookup a.memberID).isSome = true⌝)
  | .dg d => iprop(⌜m = go!"DowngradeInfoSet"⌝ ∗ downgradeInfoSetIs r d ∗
      ⌜version.dgRecOk d.enabled d.ver⌝ ∗ E.RW)

/-- The methods `(resp, err) = m(r)` that leave the log as it is (the lease checkpoint and the auth
store's requests; the alarm has its own triple since #89 step 3 P2, `alarmTriple`; the grant has its own triple since the lease-grant stage,
2.11): writers the workload does not reach,
their facts with the write right `E.RW` (`reqFacts`, D22, 2026-10-23). -/
def respMethods : List GoString :=
  [go!"LeaseCheckpoint", go!"Authenticate", go!"UserAdd",
    go!"UserDelete", go!"UserChangePassword", go!"UserGrantRole", go!"UserGet",
    go!"UserRevokeRole", go!"RoleAdd", go!"RoleGrantPermission", go!"RoleGet",
    go!"RoleRevokePermission", go!"RoleDelete", go!"UserList", go!"RoleList"]

/-- The methods `m(r, shouldApplyV3)` returning nothing (the cluster's). -/
def clusterMethods : List GoString :=
  [go!"ClusterVersionSet", go!"ClusterMemberAttrSet", go!"DowngradeInfoSet"]

/-- (I-L; D67 step (B), ledger 2026-12-13) **The read a `respMethods` method's contract lends the hook**: the KV arm's
(`LeaseCheckpoint`, `Alarm`) the backend's (`bkRd`), the auth-on admin methods' none (`noRd`: not ported, step (A)). -/
def respBL (m : GoString) : mvcc.KBReal → Loc → backend.RView → IProp GF :=
  if m = go!"LeaseCheckpoint" ∨ m = go!"Alarm" then bkRd else noRd

/-- The methods `(resp, err) = m()` that may write (enabling or disabling auth). -/
def resp0Methods : List GoString := [go!"AuthEnable", go!"AuthDisable"]

/-! ## The triples of an applier value -/

/-- **A trace a KV method returns** (unit P1b, 2026-10-14): `nil`, or owned (`ownTrace`).
`dispatch` stores it in the result (`resTrace`), which the apply thread hands, through the wait,
to the goroutine serving the request (`raftRequest` steps and logs it). -/
def traceRes (t : Loc) : IProp GF :=
  iprop(⌜t = null⌝ ∨ ∃ e : Bool, traceutil.ownTrace t e)

theorem traceRes_null : ⊢ traceRes (GF := GF) null := by
  unfold traceRes; iintro; ileft; ipureintro; rfl


/-- **The consistent index's resources, lent out of `Pre`** (D14i, 2026-10-17): the critical
section's precondition `Pre` holds a resource `C` that `ConsistentIndex` reads under
(`E.ciC C x`, at the value `x` it reads), which a method may take out and put back before it
locks. -/
def ciSplit (E : AEnv GF) (Pre : IProp GF) : IProp GF :=
  iprop(□ (Pre -∗ ∃ (C : IProp GF) (x : w64), ⌜E.ciC C x⌝ ∗ C ∗ (C -∗ Pre)))

instance ciSplit_persistent (E : AEnv GF) (Pre : IProp GF) : Persistent (ciSplit E Pre) := by
  unfold ciSplit; infer_instance

/-- **`ciSplit` at a known index** (C1's A2, 2026-10-28): the resource `C` lent out of `Pre` is
one under which `ConsistentIndex` reads `x`. -/
def ciSplitAt (E : AEnv GF) (Pre : IProp GF) (x : w64) : IProp GF :=
  iprop(□ (Pre -∗ ∃ C : IProp GF, ⌜E.ciC C x⌝ ∗ C ∗ (C -∗ Pre)))

instance ciSplitAt_persistent (E : AEnv GF) (Pre : IProp GF) (x : w64) :
    Persistent (ciSplitAt E Pre x) := by
  unfold ciSplitAt; infer_instance

theorem ciSplit_of_at (E : AEnv GF) (Pre : IProp GF) (x : w64) :
    ciSplitAt (GF := GF) E Pre x ⊢ ciSplit E Pre := by
  iintro #H
  iunfold ciSplit
  iintro !> HP
  iunfold ciSplitAt at H
  ihave ⟨%C, %h, HC, Hb⟩ := H $$ HP
  iexists C, x
  iframe HC Hb
  ipureintro; exact h

/-! ## The compaction arm (M2, the apply side, 2026-10-31) -/

/-! ## The apply thread's compaction resources -/

/-- The apply thread holds the open token and its part of the compaction right. -/
def cmpOwn (E : AEnv GF) (c : Int) (loan : Bool := false) : IProp GF :=
  iprop(mvccOpen E.γ ∗ cmpRight loan E c)

/-- **A successful compaction's channel fact** for the requester's `<-physc` (the draft's
`cmpChanA`). -/
def cmpChan (crev : Int) (rev : w64) (ch : GoChan) : IProp GF :=
  iprop(⌜crev < sint.Z rev⌝ -∗ compactChanOk ch)

/-- **A successful compaction's response** `rp` (owned: `EtcdServer.Compact` writes it): its
header, owned (`Compaction`'s last lines, `rr.Rev` of `KV.Range(context.TODO(), "compaction", …)`).
(2026-10-31, the switch: the draft's header revision `|log| - 1` dropped: no caller reads it,
`compactResultIs` only owns the header, and `readView.Range` takes no lower bound of the log it
reads, so the revision is that of some certified log, not provably the apply thread's.) (#81 R-W D7,
2026-12-05, ledger of that date; F1) Not the two whole structs: their program fields (the reply's
`Header` read-only, the header's five fields owned: `EtcdServer.Compact` writes `Revision`, the gRPC
layer's `header.fill` the ids) and both levels' hidden cells in protobuf's invariant (`pbMsg`, allocated
with the literals), which `dispatch`'s deferred `proto.Size` writes. -/
def cmpRespOk (rp : Loc) : IProp GF :=
  iprop(⌜rp ≠ null⌝ ∗ ∃ h : Loc, structFieldRef etcdserverpb.CompactionResponse go!"Header" rp ↦□ h ∗
    ⌜h ≠ null⌝ ∗ hdrFields h ∗
    (∃ rv : w64, structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦ rv) ∗
    pbMsg etcdserverpb.CompactionResponse rp [] ∗ pbMsg etcdserverpb.ResponseHeader h [])

/-- **The answer of the chain `c`'s `Compaction(rev)`** at the compaction revision
`crev`: through a chain that reaches the backend, a response at the current revision with its trace
(`rev` above `crev`), or `ErrCompacted` with no response and no trace (`rev` at or below `crev`); the
corrupt applier's `ErrCorrupt`. The channel (`Physc`) is not stated: the request path reads it only
of a physical compaction, which the proposers never send (`compactReqIs`). -/
def cmpAnswerIs (c : Chain) (crev : Int) (rev : w64) (resp : Loc) (ch : GoChan)
    (trace : Loc) (err : GoInterface) : IProp GF :=
  if chainCompacts c then
    iprop((⌜crev < sint.Z rev ∧ err = GoInterface.nil⌝ ∗ cmpRespOk resp ∗ traceRes trace) ∨
      (⌜sint.Z rev ≤ crev ∧ resp = null ∧ trace = null ∧ err ≠ GoInterface.nil⌝ ∗
        txn.errVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted err))
  else
    iprop(⌜resp = null ∧ ch = chan.nil ∧ trace = null⌝ ∗
      txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt err)

def mPreCmp (loan : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (log : mvcc.Log) (rev : w64) (Pre Q Post : IProp GF) : IProp GF :=
  iprop((∃ cr : Int, wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      cmpCS loan E (E.Pk B) Pre Q Post (bkRd B) rev)

def cmpOwnAt (loan : Bool) (E : AEnv GF) (c : Int) : IProp GF :=
  iprop(mvccOpen E.γ ∗ cmpRight loan E c)

/-- The caller chooses the ordinary revision quarter or an eighth paired with
the writer's loan. Every wrapper forwards this choice. A successful write returns
`Post` and the caller's share at the new revision. If the request is rejected
before taking the batch lock, the caller keeps `Pre` and the old revision.
The admission check excludes the backend's future-revision error. -/
def cmpTriple (E : AEnv GF) (c : Chain) (ai : GoInterfaceOk) : IProp GF :=
  iprop(□ (∀ (loan : Bool) (cr : Loc) (rev : w64) (log : mvcc.Log) (crev : Int) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      {{ compactionIs cr rev ∗ ⌜cmpAdmitRev log rev⌝ ∗ E.Cp (sint.Z rev) ∗ applyTok E ∗
          mPreCmp loan E c (.ok ai) info log rev Pre Q Post ∗ cmpOwnAt loan E crev }}
        (App (Val #(methods ai.ty go!"Compaction" ai.v)) (Val #cr))
      {{ (resp : Loc) (ch : GoChan) (trace : Loc) (err : GoInterface),
          RET (PairV (PairV (PairV #resp #ch) #trace) #err);
          applyTok E ∗ kvOwn E log ∗ chainRes c (.ok ai) info ∗
          (Post ∨ (Pre ∗ ⌜(if chainCompacts c then cmpRevAfter crev rev else crev) = crev⌝)) ∗
          cmpOwnAt loan E (if chainCompacts c then cmpRevAfter crev rev else crev) ∗
          cmpAnswerIs c crev rev resp ch trace err ∗
          (if chainCompacts c then cmpChan crev rev ch else iprop(True)) }}))

/-- **A request's compactions are permitted** (C3's server stage, 2026-11-02; persistent): its
revision is one the store's compaction permit holds of (`mvcc.crevPermAt`, what `store.Compact`
takes), beside the pure facts `cmpAdmit`, as they gated by the kind. Free of a request of another
kind. -/
def cmpPermRq (E : AEnv GF) (rq : IRRModel) : IProp GF :=
  iprop(□ (⌜dispatchKind rq = .compaction⌝ → ∀ r : w64, ⌜rq.compaction = some r⌝ →
    E.Cp (sint.Z r)))

instance cmpPermRq_persistent (E : AEnv GF) (rq : IRRModel) :
    Persistent (cmpPermRq (GF := GF) E rq) := by
  unfold cmpPermRq; infer_instance

theorem cmpPermRq_nonCmp (E : AEnv GF) (rq : IRRModel) (h : dispatchKind rq ≠ .compaction) :
    ⊢ cmpPermRq (GF := GF) E rq := by
  iunfold cmpPermRq
  iintro !> %hk
  exact absurd hk h

/-- **A grant's permits** (the lease-grant plan's 2.10, S2; the `cmpPermRq` pattern): for a request
dispatched as a grant, its id is one the lessor may grant (`leaseGranted`). Free of a request of
another kind. (The lease-expiry plan's X2, 2026-11-04: until then also the lessor monotone,
`lessorModeIs … true`.) -/
def grantPermRq (E : AEnv GF) (rq : IRRModel) : IProp GF :=
  iprop(□ (⌜dispatchKind rq = .leaseGrant⌝ → ∀ g : LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ →
    lease.leaseGranted (mvccLeases E.γ) g.id))

instance grantPermRq_persistent (E : AEnv GF) (rq : IRRModel) :
    Persistent (grantPermRq (GF := GF) E rq) := by
  unfold grantPermRq; infer_instance

theorem grantPermRq_of_not_grant (E : AEnv GF) (rq : IRRModel)
    (h : dispatchKind rq ≠ .leaseGrant) : ⊢ grantPermRq (GF := GF) E rq := by
  iunfold grantPermRq
  iintro !> %hk
  exact absurd hk h

/-- A wrapper that passes `Compaction` on answers as its inner chain. -/
theorem cmpAnswerIs_congr (c c' : Chain) (h : chainCompacts c = chainCompacts c') (crev : Int)
    (rev : w64) (resp : Loc) (ch : GoChan) (trace : Loc) (err : GoInterface) :
    cmpAnswerIs (GF := GF) c crev rev resp ch trace err = cmpAnswerIs c' crev rev resp ch trace err := by
  unfold cmpAnswerIs; rw [h]

instance cmpTriple_persistent (E : AEnv GF) (c : Chain) (ai : GoInterfaceOk) :
    Persistent (cmpTriple E c ai) := by
  unfold cmpTriple; infer_instance

/-- **The grant triple's precondition** (2.11): in a cluster that grants leases (`E.lg`, which
`dispatch` has from `rqOk E.lg`'s grant arm: without it the two halves are `True` and do not tie the
lessor's live set to `T`), a request dispatched as the grant `g` (its request `r`), the lease marked granted (`grantPermRq`'s; the lease-expiry plan's X2: no longer the lessor's mode), the
apply thread's half of the live set `T`, the rest resource at `rs`, the common precondition with
the backend's tokens (`mPreW`; strict M1: in place of the store's write token and `mPre`) and the
consistent index's split; (the lease-expiry plan's E3 (c), 2026-11-05)
the apply thread's half of the ids the lessor ever had, `U` (`lease.leaseEver`), and the grant's id
new to them unless the lessor is monotone (`lease.lessor.Grant.spec`'s premise). (Lease stage B, #90 ruling 1 (b), ledger
2026-12-08) And the apply thread's lessor-epoch resource `E.LE`, which `dispatch` lends out of `claimHalf` (`leLend`
turns it into the lessor's epoch half the grant takes); (#90 r47, ledger 2026-12-09 r47) at the latest claim `cl`. -/
def grantPre (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (g : LeaseGrantModel) (log : mvcc.Log) (T : List w64) (rs : RestM)
    (U : List w64) (cl : w64) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(⌜E.lg = true ∧ rq.leaseGrant = some g ∧ dispatchKind rq = .leaseGrant⌝ ∗ leaseGrantIs r g ∗
    lease.leaseGranted (mvccLeases E.γ) g.id ∗ ltHalf E T ∗
    E.RO rs ∗ mPreW E c a info log Pre Q Post bkRd ∗ ciSplit E Pre ∗
    lease.leaseEver (mvccLeases E.γ) U ∗ (lease.lessorModeIs (mvccLeases E.γ) true ∨ ⌜g.id ∉ U⌝) ∗ E.LE cl ∗
    grantBackendAt E ∗ grantTransfer E c rq T g ∗
    (⌜grantGoes c rq = true ∧ grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl) ∗ E.GrantTtlEv g.id g.ttl))

/-- **What a grant's answer leaves unsaid** (#89 piece F, 2026-12-24): the backend's rejection is the lessor's error
(amendment (E), 2026-11-03); and a grant applied, with `ErrNoSpace` or without (`quota.go:63`: the lease is granted, the
error set after), issued the lease's request at the grant's TTL (`lease.leaseReqIs`), which `grantAnswer` says only of one
without error. -/
def grantSide (E : AEnv GF) (rq : IRRModel) (o : Outcome) (err : GoInterface) : IProp GF :=
  iprop((⌜o = .rejected .backend⌝ -∗ lease.lessorErrIs err) ∗
    □ ∀ (g : LeaseGrantModel) (l : mvcc.Log) (ns : Bool), ⌜rq.leaseGrant = some g ∧ o = .applied l ns⌝ -∗
      lease.leaseReqIs (mvccLeases E.γ) g.id g.ttl)

/-- A rejected grant issued nothing. -/
theorem grantSide_rejected (E : AEnv GF) (rq : IRRModel) (e : RejectKind) (err : GoInterface) :
    (⌜(Outcome.rejected e) = .rejected .backend⌝ -∗ lease.lessorErrIs err) ⊢ grantSide (GF := GF) E rq (.rejected e) err := by
  iintro H
  iunfold grantSide
  iframe H
  iintro !> %g %l %ns %h
  exact absurd h.2 nofun

/-- An applied grant's, from the lease's request. -/
theorem grantSide_applied (E : AEnv GF) (rq : IRRModel) (g : LeaseGrantModel) (l : mvcc.Log) (ns : Bool)
    (err : GoInterface) (hg : rq.leaseGrant = some g) :
    lease.leaseReqIs (mvccLeases E.γ) g.id g.ttl ⊢ grantSide (GF := GF) E rq (.applied l ns) err := by
  iintro #H
  iunfold grantSide
  isplitr
  · iintro %h; cases h
  iintro !> %g' %l' %ns' %h
  have h' := h.1
  rw [hg] at h'
  cases h'
  iexact H

/-- Applied with `ErrNoSpace` as without. -/
theorem grantSide_noSpace (E : AEnv GF) (rq : IRRModel) (l : mvcc.Log) (ns : Bool) (err err' : GoInterface) :
    grantSide (GF := GF) E rq (.applied l ns) err ⊢ grantSide E rq (.applied l true) err' := by
  iintro H
  iunfold grantSide at H
  icases H with ⟨-, #H⟩
  iunfold grantSide
  isplitr
  · iintro %h; cases h
  iintro !> %g' %l' %ns' %h
  iapply H $$ %g' %l %ns
  ipureintro; exact ⟨h.1, rfl⟩

/-- **The grant triple's postcondition** (2.11) at the outcome `o`: the chain's step
(`chainStep backendStep`), applied exactly without error, which is exactly when the chain lets the
grant through and the lessor's condition holds at `T`; the half of the live set and the rest
resource after it (`grantIds`, `grantRest`, the record's TTL `t` the lessor's, at least the request's,
`grantTTLOk`: the lease-expiry plan's S2–S4, Q-S6 (A-ii); review r1 F14), the ids the lessor
ever had after it (`grantIds` of `U`: the grant's id added exactly when applied), the answer; (strict
M1) the backend's reader token back (`mPostW`), its `Pre` disjunct (no batch lock: T10 step 2) only
at a rejection. (Lease stage B, ruling 1 (b)) And `E.LE` back (r47: at the claim `cl`). (#90 pg56) The record's TTL
`grantTTL E.mt` of the request at an applied grant (`grantTTLMt`). -/
def grantPost (E : AEnv GF) (c : Chain) (a : GoInterface) (rq : IRRModel) (g : LeaseGrantModel)
    (log : mvcc.Log) (T : List w64) (rs : RestM) (U : List w64) (cl : w64) (Pre Post : IProp GF) (resp : Loc)
    (err : GoInterface) (o : Outcome) : IProp GF :=
  iprop(mPostW E c a log iprop(Pre ∗ ⌜∃ e, o = .rejected e⌝) Post ∗ applyErrIs err ∗
    -- the backend's rejection is the lessor's error, and an applied grant's request (`grantSide`)
    grantSide E rq o err ∗
    -- (#89 piece F, 2026-12-24) no error exactly when applied without `ErrNoSpace`; applied, with it or not
    -- (`quota.go:63`: the lease is granted, the error set after), exactly when the lessor's condition holds
    ⌜chainStep backendStep c rq log o ∧ ((∃ l, o = .applied l false) ↔ err = GoInterface.nil) ∧
      ((∃ l ns, o = .applied l ns) ↔ grantGoes c rq = true ∧ grantIdsOk T g.id g.ttl)⌝ ∗
    ltHalf E (grantIds rq true o T) ∗
    (∃ t : w64, ⌜grantTTLOk rq t ∧ grantTTLMt E.mt rq true o t⌝ ∗ E.RO (grantRest t rq true o rs)) ∗
    lease.leaseEver (mvccLeases E.γ) (grantIds rq true o U) ∗
    grantAnswer E rq (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty) #resp) err ∗ E.LE cl)

/-- (#90 pg59) **A record-TTL clause weakened to its first fact** (what `Apply.spec`'s consumers keep). -/
theorem exPure_and_left {P Q : w64 → Prop} {Φ : w64 → IProp GF} :
    iprop(∃ t : w64, ⌜P t ∧ Q t⌝ ∗ Φ t) ⊢ iprop(∃ t : w64, ⌜P t⌝ ∗ Φ t) := by
  iintro ⟨%t, %h, H⟩
  iexists t
  iframe H
  ipureintro; exact h.1

/-- (#90 pg59) **A record-TTL clause's fact weakened** (`Apply.spec`'s from `dispatch.spec`'s). -/
theorem exPure_imp {P Q : w64 → Prop} {Φ : w64 → IProp GF} (h : ∀ t, P t → Q t) :
    iprop(∃ t : w64, ⌜P t⌝ ∗ Φ t) ⊢ iprop(∃ t : w64, ⌜Q t⌝ ∗ Φ t) := by
  iintro ⟨%t, %ht, H⟩
  iexists t
  iframe H
  ipureintro; exact h t ht

/-- **The reply of an alarm request `am` applied at the set `S`**: an owned `*pb.AlarmResponse` with no header and no
unknown field whose alarms are `alarmReplyOf am S`, in some order (`Get` ranges over a map), its size cache whatever
`dispatch`'s deferred `proto.Size` left. -/
def alarmReplyIs (am : AlarmModel) (S : AlarmSet) (resp : Loc) : IProp GF :=
  iprop(∃ ms : List EtcdPb.AlarmMemC, ⌜ms.Perm ((alarmReplyOf am S).map alarmMemOf)⌝ ∗
    EtcdPb.alarmRespOwnC resp ⟨none, ms, []⟩)

/-- **The KV methods' contract without the write token is not of the mode `on`** (#102 item 6). In the mode `on` the auth
applier's checks can also find the store closed (`auth.authStopped`), which only a caller that holds the store's write
token excludes (`applyTokC`): there `dispatch` sends a KV request through the triples at the latest state
(`applierKVL`). -/
def kvNotOn (M : auth.AuthMode) : Prop := ∀ γa, M ≠ .on γa

/-- **What a KV method borrows from the apply thread** (#102 item 6): its token (`applyTok`) and its hold on the auth
store, given back at the same `γc`: in the mode `on`, the store's write token on the backend named `γc`
(`auth.authWHeldM`), otherwise nothing. The apply thread holds the write token between requests (it is part of
`auth.latestResC`), and `authStore.Close` takes it, so a request applied with it never finds the store closed. -/
def applyTokC (E : AEnv GF) (γc : auth.AuthBkNames) : IProp GF := iprop(applyTok E ∗ auth.authWHeldM E.authMode γc)

/-- A method that needs only the thread's token. -/
theorem applyTokC_lend (E : AEnv GF) (γc : auth.AuthBkNames) :
    applyTokC E γc ⊢ applyTok E ∗ (applyTok E -∗ applyTokC E γc) := by
  unfold applyTokC
  iintro ⟨Ht, Hh⟩
  iframe Ht
  iintro Ht
  iframe

/-- Outside the mode `on`, the thread's token is all. -/
theorem applyTokC_notOn (E : AEnv GF) (γc : auth.AuthBkNames) (h : kvNotOn E.authMode) :
    applyTokC E γc ⊣⊢ applyTok E := by
  have hh : auth.authWHeldM (GF := GF) E.authMode γc = iprop(True) := by
    cases hM : E.authMode with
    | on γa => exact absurd hM (h γa)
    | offN _ => rfl
    | any => rfl
  unfold applyTokC
  rw [hh]
  constructor
  · iintro ⟨H, -⟩; iexact H
  · iintro H; iframe

/-- **The apply thread's checks never find the store closed**: with the hold on the auth store, an answer of the auth
applier's check is the auth package's own, with its verdict. -/
theorem authCheckOut_held (E : AEnv GF) (γc : auth.AuthBkNames) (V : IProp GF) (err : GoInterface) :
    applyTokC E γc ∗ authCheckOut E.authMode V err ={⊤}=∗
      applyTokC E γc ∗ authApplyErrIs err ∗ V := by
  unfold authCheckOut
  iintro ⟨Htt, H1, (⟨H2, HV⟩ | #Hs)⟩
  · imodintro
    unfold authApplyErrIs
    iframe
  ihave %hs := authStopped_ne E.authMode err $$ Hs
  iunfold auth.authStopped at Hs
  icases Hs with ⟨-, #Hsh, -, #Hci⟩
  unfold applyTokC
  icases Htt with ⟨-, Hw⟩
  imod (auth.authShut_wHeldM E.authMode γc hs.2) $$ Hci Hw Hsh with Hf
  iexfalso; iexact Hf

/-- **The resource family `L` lends the hold on the auth store** (`applyTokC`'s), at every history. -/
def lendsHeld (E : AEnv GF) (L : List auth.AuthState → IProp GF) : Prop :=
  ∀ hs : List auth.AuthState, L hs ⊢
    ∃ γc : auth.AuthBkNames, auth.authWHeldM E.authMode γc ∗ (auth.authWHeldM E.authMode γc -∗ L hs)

/-- **The alarm writers' close** at the rest model `rs` and the request `am` (as `clusterClV`): the backend's `rbCloseS` at
the environment's `PrB`, from the alarm bucket at `rs` to its contents after `am`. -/
def alarmCl (E : AEnv GF) (am : AlarmModel) (rs : RestM) (Q Post : IProp GF) : mvcc.KBReal → IProp GF :=
  fun B => backend.rbCloseS B.γB (E.Pk B) Q Post (E.PrB B) (· = go!"alarm") rs.bk (restAlarm am rs).bk

/-- **The chain `c`'s `Alarm` triple** (#89 step 3 P2, a3; until then a row of `respMethods` with the write right
`E.RW`): every layer passes the request to the backend (no layer overrides `Alarm`; `needAdminPermission` does not name
it), whose `Alarm`, on an admitted request (`alarmActOk`), reads or writes the alarm bucket through the store
(`isAlarmStore`) at the rest resource `E.RO rs`, the bucket the image of some set `S` (without duplicates, as the store's): the resource back at the
request's step (`restAlarm`), the reply that of `S` (`alarmReplyIs`), no error. The write is closed by the alarm
bucket's one close (`alarmCl`). -/
def alarmTriple (E : AEnv GF) (c : Chain) (ai : GoInterfaceOk) : IProp GF :=
  iprop(□ (∀ (r : Loc) (am : AlarmModel) (rs : RestM) (S : AlarmSet) (log : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      {{ applyTok E ∗ alarmRequestIs r am ∗ E.RO rs ∗
          ⌜alarmActOk am ∧ S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S)⌝ ∗
          mPreV true E c (.ok ai) info log Pre Q Post (alarmCl E am rs Q Post) ∗ ciSplit E Pre }}
        (App (Val #(methods ai.ty go!"Alarm" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          applyTok E ∗ mPostF E c (.ok ai) log Pre Post (restAlarm am rs = rs) ∗ bkRTOf E ∗
            ⌜err = GoInterface.nil⌝ ∗ alarmReplyIs am S resp ∗ E.RO (restAlarm am rs) }}))

instance alarmTriple_persistent (E : AEnv GF) (c : Chain) (ai : GoInterfaceOk) :
    Persistent (alarmTriple E c ai) := by
  unfold alarmTriple; infer_instance

/-- **The method triples of the `applierV3` value `ai` of the chain `c`** in the environment
`E` (each persistent: `dispatch` calls one per request). Each takes the principal `info` the
chain's resources hold (A3, 2026-10-23); `Apply` hands its `applyFunc` the resources at the
request's principal (`principalOf rq`), takes them back at any, and says its admin check passed
for it (`adminPass`); `Compaction` (`cmpTriple`, M2's apply side, 2026-10-31). -/
def applierTriples (E : AEnv GF) (Ch : KChan GF) (c : Chain) (ai : GoInterfaceOk) : IProp GF :=
  iprop(
    -- the KV methods (with the apply thread's hold on the auth store: `applyTokC`)
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
      {{ applyTokC E γc ∗ putPre E Ch c (.ok ai) info r rq o log Pre Q Post ∗ kvLogLb E.γs F }}
        (App (Val #(methods ai.ty go!"Put" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostF E c (.ok ai) info rq log F (putAnswerIs log o resp err) Pre Post ∗ traceRes trace ∗ applyTokC E γc }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
      {{ applyTokC E γc ∗ deletePre E Ch c (.ok ai) info r rq o log Pre Q Post ∗ kvLogLb E.γs F }}
        (App (Val #(methods ai.ty go!"DeleteRange" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostF E c (.ok ai) info rq log F (deleteAnswerIs log o resp err) Pre Post ∗ traceRes trace ∗ applyTokC E γc }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
      {{ applyTokC E γc ∗ rangePre E c (.ok ai) info r rq o log }}
        (App (Val #(methods ai.ty go!"Range" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          rangePost E c (.ok ai) info rq o log resp err ∗ traceRes trace ∗ applyTokC E γc }}) ∗
    □ (∀ (r : Loc) (skip : Bool) (rq : IRRModel) (t : TxnModel) (log F : mvcc.Log)
        (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
      {{ applyTokC E γc ∗ txnPre E Ch c (.ok ai) info r rq t log Pre Q Post ∗ kvLogLb E.γs F }}
        (App (App (Val #(methods ai.ty go!"Txn" ai.v)) (Val #r)) (Val #skip))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostF E c (.ok ai) info rq log F (txnAnswerIs log t skip resp err) Pre Post ∗ traceRes trace ∗ applyTokC E γc }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log) (T : List w64) (rs : RestM)
        (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
      {{ applyTokC E γc ∗ revokePre E Ch c (.ok ai) info r rq id log T rs Pre Q Post }}
        (App (Val #(methods ai.ty go!"LeaseRevoke" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          kvPost E c (.ok ai) info rq log
            (fun o => iprop(revokeOutcomeIs resp err o ∗ revokeResAfter E rq T rs resp err o)) Pre Post
            (revokeNoEff rq T rs) ∗
            applyTokC E γc }}) ∗
    -- (the lease-grant stage, 2.11) `LeaseGrant`
    □ (∀ (r : Loc) (rq : IRRModel) (g : LeaseGrantModel) (log : mvcc.Log) (T : List w64)
        (rs : RestM) (U : List w64) (cl : w64) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      {{ applyTok E ∗ grantPre E c (.ok ai) info r rq g log T rs U cl Pre Q Post }}
        (App (Val #(methods ai.ty go!"LeaseGrant" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          applyTok E ∗ ∃ o : Outcome, grantPost E c (.ok ai) rq g log T rs U cl Pre Post resp err o }}) ∗
    -- the methods that leave the log as it is
    □ (∀ (m : GoString) (r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo), ⌜m ∈ respMethods⌝ -∗
      {{ applyTok E ∗ reqFacts E m r ∗ mPreW E c (.ok ai) info log Pre Q Post (respBL m) ∗ ciSplit E Pre }}
        (App (Val #(methods ai.ty m ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          applyTok E ∗ mPostW E c (.ok ai) log Pre Post ∗ applyErrIs err }}) ∗
    □ (∀ (m : GoString) (log : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo), ⌜m ∈ resp0Methods⌝ -∗
      ⌜(m = go!"AuthEnable" → E.authOn = true) ∧ adminAdmitted E.authMode⌝ -∗
      {{ applyTok E ∗ mPreW E c (.ok ai) info log Pre Q Post ∗ E.RW }}
        (App (Val #(methods ai.ty m ai.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          applyTok E ∗ mPostW E c (.ok ai) log Pre Post ∗ applyErrIs err }}) ∗
    □ (∀ (log : mvcc.Log) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      {{ applyTok E ∗ kvOwn E log ∗ chainRes c (.ok ai) info }}
        (App (Val #(methods ai.ty go!"AuthStatus" ai.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          applyTok E ∗ kvOwn E log ∗ chainRes c (.ok ai) info ∗ applyErrIs err ∗
          ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
          adminRespRo (EtcdPb.pbAuthStatusRespC (GF := GF)) resp err }}) ∗
    □ (∀ (m : GoString) (r : Loc) (v3 : Bool) (log : mvcc.Log) (Pre Q Post : IProp GF)
        (cr : ClusterReq) (rs : RestM) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      ⌜m ∈ clusterMethods⌝ -∗
      {{ clusterFacts v3 E m cr r rs ∗ mPreV v3 E c (.ok ai) info log Pre Q Post (clusterClV v3 E cr rs Q Post) ∗ E.FS ∗
          E.RO rs }}
        (App (App (Val #(methods ai.ty m ai.v)) (Val #r)) (Val #v3))
      {{ RET #(); mPostV v3 E c (.ok ai) info log Pre Post (cr.eff v3 rs = rs) ∗ E.FS ∗
          E.RO (cr.eff v3 rs) }}) ∗
    -- `Apply`: the `applyFunc` under the chain's resources at the request's principal, or the
    -- auth layers' admin rejection
    □ (∀ (r : Loc) (rq : IRRModel) (skip v3 : Bool) (af : GoFunc) (A : IProp GF)
        (B : Loc → IProp GF),
      {{ irrWrapperIs r rq skip ∗ A ∗ rdLend E A ∗
          ({{ chainRes c (.ok ai) (principalOf rq) ∗ A }} (App (App (Val #af) (Val #r)) (Val #v3))
            {{ (ar : Loc), RET #ar; chainResAny c (.ok ai) ∗ B ar }}) }}
        (App (App (App (Val #(methods ai.ty go!"Apply" ai.v)) (Val #r)) (Val #v3)) (Val #af))
      {{ (ar : Loc), RET #ar;
          (B ar ∗ adminPass E.authMode c rq) ∨
            (⌜needAdminPermission rq = true⌝ ∗ A ∗ rejectResultIs ar) }}) ∗
    -- (M2, the apply side, item 9) `Compaction`
    cmpTriple E c ai ∗
    -- (#89 step 3 P2) `Alarm`
    alarmTriple E c ai)

instance applierTriples_persistent (E : AEnv GF) (Ch : KChan GF) (c : Chain) (ai : GoInterfaceOk) :
    Persistent (applierTriples E Ch c ai) := by
  unfold applierTriples; infer_instance

/-- **The `applierV3` value `a` of the chain `c`** in the environment `E`: an interface value
whose methods satisfy `applierTriples`. -/
def applierSpec (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗ applierTriples E Ch c ai)

instance applierSpec_persistent (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) :
    Persistent (applierSpec E Ch c a) := by
  unfold applierSpec; infer_instance

/-! ## The layers' structs -/

/-- (Lease stage B, #90 ruling 1 (b), ledger 2026-12-08) **The environment's lessor-epoch resource lends the lessor's epoch
half** (persistent): `E.LE` gives the half of the store's lessor's epoch at some `ε`, the grant payload `Wg` of every id
at `ε`, and is given back from the half at `ε` (#90 r47, ledger 2026-12-09 r47: at each claim `c`, the same epoch, which
keeps the server's tie `ε ≤ c`; was any epoch). The server's (`srvLeLend`): `E.LE` is its `srvLessorEpoch`. (#90 S8c,
5e text 3′ and (B′), ledger pg68, coordinator-E #84 7610365747) The payload only in the epoch's primary arm, from a grant's
evidence at the claim `c` (`E.GrantEv`), the ended arm without; and, outside the epoch, the TTL record of every grant's
TTL evidence (`E.GrantTtlEv`) at the lessor's minimum `E.mt`. (#90 pg89, ledger pg88 T4, coordinator-E #84
7617283391) The primary arm an update, giving the payload at a bound `τ0` real time has reached (or not positive),
what `lease.lessor.Grant.spec` takes. -/
def leLend (E : AEnv GF) : IProp GF :=
  iprop(□ (∀ c : w64, E.LE c -∗ ∃ ε : Nat, lease.epochHalf (mvccLeases E.γ) ε ∗
      (lease.epochEnded (mvccLeases E.γ) ε ∨
        □ (∀ id : w64, E.GrantEv id (uint.nat c) ={⊤}=∗ ∃ τ0 : Rat,
          (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗ □ lease.lessorWg (mvccLeases E.γ) id ε τ0)) ∗
      (lease.epochHalf (mvccLeases E.γ) ε -∗ E.LE c)) ∗
    -- (B′) the TTL carrier, outside the epoch: every applied grant's record, at the lessor's minimum `E.mt`
    □ (∀ id : w64, ∀ ttl : w64, E.GrantTtlEv id ttl -∗ lease.ttlRec (mvccLeases E.γ) id (sint.Z (lease.grantTTL E.mt ttl))))

instance leLend_persistent (E : AEnv GF) : Persistent (leLend E) := by
  unfold leLend; infer_instance

/-- **The backend's options** `opts` in the environment `E` (strict M1, 2026-11-05): a zap logger, the
KV (a store handle of mvcc's API, `E.kv`, with the server's builders `envAus E`), and the
components with their contracts at the batch lock `E.Pk B` of the current backend (tied by
`E.BkTie`) and the hook `E.f`; (lease stage B, ruling 1 (b), 2026-12-08) and `E.LE`'s lending (`leLend`). -/
def backendOptsOk (E : AEnv GF) (Ch : KChan GF) (opts : ApplierOptions) : IProp GF :=
  iprop(zapLoggerOk opts.Logger' ∗ isApplyKV opts.KV' E.γ ∗ ⌜opts.KV' = E.kv⌝ ∗ envAus E Ch ∗
    isApplyLessor opts.Lessor' E.γ E.mt E.Pk E.f E.BkTie E.legacyRO E.RW ∗
    isAuthStore opts.AuthStore' E.Pk E.f E.BkTie E.RD E.authMode E.RW ∗
    isAlarmStore opts.AlarmStore' E.Pk E.f E.BkTie E.RO E.PrB ∗
    isCluster opts.Cluster' E.Pk E.f E.BkTie E.RO E.RW E.PrB ∗
    isRaftStatus opts.RaftStatus' ∗ isSnapshotServer opts.SnapshotServer' E.FS ∗
    isConsistentIndexer opts.ConsistentIndex' E.ciC ∗ leLend E)

instance backendOptsOk_persistent (E : AEnv GF) (Ch : KChan GF) (opts : ApplierOptions) :
    Persistent (backendOptsOk E Ch opts) := by
  unfold backendOptsOk; infer_instance

/-- **The `*applierV3backend` `p`**: its options, read-only. -/
def backendIs (E : AEnv GF) (Ch : KChan GF) (p : Loc) : IProp GF :=
  iprop(∃ opts : ApplierOptions, structFieldRef applierV3backend go!"options" p ↦□ opts ∗
    backendOptsOk E Ch opts)

instance backendIs_persistent (E : AEnv GF) (Ch : KChan GF) (p : Loc) : Persistent (backendIs E Ch p) := by
  unfold backendIs; infer_instance

/-- **The `*quotaApplierV3` `p`**: its inner applier and its quota, read-only. -/
def quotaIs (p : Loc) (inner : GoInterface) : IProp GF :=
  iprop(structFieldRef quotaApplierV3 go!"applierV3" p ↦□ inner ∗ ∃ q : GoInterface,
    structFieldRef quotaApplierV3 go!"q" p ↦□ q ∗ isQuota q)

instance quotaIs_persistent (p : Loc) (inner : GoInterface) :
    Persistent (quotaIs (GF := GF) p inner) := by
  unfold quotaIs; infer_instance

/-- **The `*applierV3Capped` `p`**: its inner applier, read-only (its `q`, a zero
`BackendQuota`, is only `Cost`'s receiver). -/
def cappedIs (p : Loc) (inner : GoInterface) : IProp GF :=
  iprop(structFieldRef applierV3Capped go!"applierV3" p ↦□ inner)

instance cappedIs_persistent (p : Loc) (inner : GoInterface) :
    Persistent (cappedIs (GF := GF) p inner) := by
  unfold cappedIs; infer_instance

/-- **The `*applierV3Corrupt` `p`**: its inner applier, read-only. -/
def corruptIs (p : Loc) (inner : GoInterface) : IProp GF :=
  iprop(structFieldRef applierV3Corrupt go!"applierV3" p ↦□ inner)

instance corruptIs_persistent (p : Loc) (inner : GoInterface) :
    Persistent (corruptIs (GF := GF) p inner) := by
  unfold corruptIs; infer_instance

/-- The auth layer's mutex's resource: its `authInfo`, the zero `AuthInfo` between `Apply`s
(set at construction, `newAuthApplierV3`; reset after every `Apply`, and by `UserGet` and
`RoleGet` when they reject, `auth.go`). -/
def authInfoIdle (p : Loc) : IProp GF :=
  iprop(structFieldRef authApplierV3 go!"authInfo" p ↦
    (zeroValDef : go_etcd_io.etcd.server.v3.auth.AuthInfo))

/-- **The `*authApplierV3` `p`**: its inner applier, auth store and lessor, read-only, with
their contracts, and its mutex, whose resource is its `authInfo` (2026-11-01, J8a: until then also a
reader resource of the auth store, `E.RD`, unit A2, which `Apply` now borrows from its caller,
`rdLend`). -/
def authIs (E : AEnv GF) (p : Loc) (inner : GoInterface) : IProp GF :=
  iprop(structFieldRef authApplierV3 go!"applierV3" p ↦□ inner ∗
    (∃ st : GoInterface, structFieldRef authApplierV3 go!"as" p ↦□ st ∗
      isAuthStore st E.Pk E.f E.BkTie E.RD E.authMode E.RW) ∗
    (∃ le : GoInterface, structFieldRef authApplierV3 go!"lessor" p ↦□ le ∗
      isApplyLessor le E.γ E.mt E.Pk E.f E.BkTie E.legacyRO E.RW) ∗
    (∃ γm, sync.isMutex γm (structFieldRef authApplierV3 go!"mu" p) (authInfoIdle p)))

instance authIs_persistent (E : AEnv GF) (p : Loc) (inner : GoInterface) :
    Persistent (authIs E p inner) := by
  unfold authIs; infer_instance

/-- **The shape of `newApplierV3`'s applier** `a` (the auth plan's E2m, 2026-10-26): an auth
applier over a quota applier over a backend applier with the options `opts`, their fields
read-only (what `applierAdmin`'s layers, `AdminChain.lean`, need of the chain's values). -/
def baseShape (opts : ApplierOptions) (a : GoInterface) : IProp GF :=
  iprop(∃ pa pq pb : Loc, ⌜a = interface.mkOk (go.GoType.PointerType authApplierV3.ty) #pa⌝ ∗
    structFieldRef authApplierV3 go!"applierV3" pa ↦□
      (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #pq : GoInterface) ∗
    structFieldRef quotaApplierV3 go!"applierV3" pq ↦□
      (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb : GoInterface) ∗
    structFieldRef applierV3backend go!"options" pb ↦□ opts ∗
    quotaIs pq (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb))

instance baseShape_persistent (opts : ApplierOptions) (a : GoInterface) :
    Persistent (baseShape (GF := GF) opts a) := by
  unfold baseShape; infer_instance

/-- **The shape of `restoreAlarms`' applier** `a` over the base applier `base` (the auth plan's
E2o, 2026-10-26): `newApplierV3Capped` of `base` if a `NOSPACE` alarm is set (`ns`), then
`newApplierV3Corrupt` of that if a `CORRUPT` alarm is (`cr`), their fields read-only (what
`applierAdmin_alarm`, `AdminChain.lean`, needs to lift the base's admin triples). -/
def cappedShape : Bool → GoInterface → GoInterface → IProp GF
  | true, base, a => iprop(∃ pc : Loc,
      ⌜a = interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #pc⌝ ∗ cappedIs pc base)
  | false, base, a => iprop(⌜a = base⌝)

/-- The corrupt wrapper's part of `alarmShape`. -/
def corruptShape : Bool → GoInterface → GoInterface → IProp GF
  | true, inner, a => iprop(∃ pr : Loc,
      ⌜a = interface.mkOk (go.GoType.PointerType applierV3Corrupt.ty) #pr⌝ ∗ corruptIs pr inner)
  | false, inner, a => iprop(⌜a = inner⌝)

def alarmShape (ns cr : Bool) (base a : GoInterface) : IProp GF :=
  iprop(∃ a1 : GoInterface, cappedShape ns base a1 ∗ corruptShape cr a1 a)

instance alarmShape_persistent (ns cr : Bool) (base a : GoInterface) :
    Persistent (alarmShape (GF := GF) ns cr base a) := by
  unfold alarmShape
  cases ns <;> cases cr <;> simp only [cappedShape, corruptShape, cappedIs, corruptIs] <;> infer_instance

end defs

end apply
end EtcdGrove
end Perennial
