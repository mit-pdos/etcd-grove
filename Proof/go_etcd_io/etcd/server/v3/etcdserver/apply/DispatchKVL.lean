/-
**`dispatch` on a KV request with the verdict at the latest state** (the auth plan's E2y,
2026-10-26; `notes/decisions.md`, "E2y of the auth plan"). Lean-first (no Rocq counterpart).

A second triple of `apply.uberApplier.dispatch` (`uber_applier.go`), beside its spec
(`Spec/.../apply/uberApplier__dispatch.lean`) and the admin one (`DispatchAdmin.lean`), for the KV
requests (`isKVKind`: `Range`, `Put`, `DeleteRange`, `Txn`) on the apply thread, which holds the
latest-state resource `L hs` of the store's checks (E2s). Besides `dispatch.spec`'s
postcondition, the outcome is decided at the latest state (`kvOutL`): the auth applier's methods
at the latest state (`authApplierV3.X.specL`, `AuthApplyLatest*.lean`), packaged as the current
applier's persistent KV triples (`applierKVL`, of the auth applier `applierKVL_auth`, over its
store at the latest state and the premise that the lessor finds no lease, `lessorNil`). The proof
walks the same code as the spec's: every other request kind is ruled out by `isKVKind` at its
branch.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__dispatch
public import Spec.errors.Is
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.ApplySecObserve
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthApplyLatestTxn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RevokeEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CapOut

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

namespace apply

section pure
variable [GooseExts]

/-- **A KV request's outcome `oc` decided at the latest state of `hs`** for the principal `ai`
(the inner chain `ci` of the auth applier): the verdict of the auth applier's method for the
request's operation (`authApplierV3.X.specL`), the checked permissions as the checks saw them;
(auth-lease S2) a put's and a transaction's puts' leases and a revocation's lease at the owner's item
map of the log's state included. -/
def kvOutL (M : auth.AuthMode) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : Chain)
    (rq : IRRModel) (log : mvcc.Log) (oc : Outcome) : Prop :=
  match dispatchKind rq with
  | .range => ∃ o, rq.range = some o ∧ ∃ e, e = o.base.rangeEnd ∧
      authOutL M hs ai ci rq log [(o.key, e, .read)] oc
  | .put => ∃ o, rq.put = some o ∧
      authOutLL M hs ai ci rq log (putPerms o) (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID] oc
  | .deleteRange => ∃ o, rq.deleteRange = some o ∧ ∃ e, e = o.base.rangeEnd ∧
      authOutL M hs ai ci rq log
        ((o.key, e, .write) :: if o.base.prevKV then [(o.key, e, .read)] else []) oc
  | .txn => ∃ t, rq.txnW = some t ∧
      txnOutLL M hs ai ci rq log t (mvcc.leaseItemsOf (mvcc.stateAfter log)) oc
  | .leaseRevoke => ∃ id, rq.leaseRevoke = some id ∧
      authOutLL M hs ai ci rq log [] (mvcc.leaseItemsOf (mvcc.stateAfter log)) [id] oc
  | _ => False

/-- (Lease timing S5 stage B, ledger 2026-12-08, ruling (2)) **A KV request's outcome decided at the latest state, at
the apply thread's claim `cl`**: a revocation the claim skips (`claimSkips`, `uber_applier.go`'s `ErrNotPrimary` ahead
of the chain) is `.rejected .notPrimary`; anything else `kvOutL`'s verdict. Equal to `kvOutL` on every client's
request (`kvOutLCl_claim0`). -/
def kvOutLCl (M : auth.AuthMode) (cl : w64) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : Chain)
    (rq : IRRModel) (log : mvcc.Log) (oc : Outcome) : Prop :=
  if claimSkips cl rq true then oc = .rejected .notPrimary else kvOutL M hs ai ci rq log oc

theorem kvOutLCl_of {M : auth.AuthMode} {cl : w64} {hs : List auth.AuthState} {ai : auth.AuthInfoM} {ci : Chain}
    {rq : IRRModel} {log : mvcc.Log} {oc : Outcome} (hns : ¬ claimSkips cl rq true)
    (h : kvOutL M hs ai ci rq log oc) : kvOutLCl M cl hs ai ci rq log oc := by
  unfold kvOutLCl; rw [if_neg hns]; exact h

theorem kvOutL_of_Cl {M : auth.AuthMode} {cl : w64} {hs : List auth.AuthState} {ai : auth.AuthInfoM} {ci : Chain}
    {rq : IRRModel} {log : mvcc.Log} {oc : Outcome} (hns : ¬ claimSkips cl rq true)
    (h : kvOutLCl M cl hs ai ci rq log oc) : kvOutL M hs ai ci rq log oc := by
  unfold kvOutLCl at h; rw [if_neg hns] at h; exact h

theorem kvOutLCl_skip {M : auth.AuthMode} {cl : w64} {hs : List auth.AuthState} {ai : auth.AuthInfoM} {ci : Chain}
    {rq : IRRModel} {log : mvcc.Log} (hsk : claimSkips cl rq true) :
    kvOutLCl M cl hs ai ci rq log (.rejected .notPrimary) := by
  unfold kvOutLCl; rw [if_pos hsk]

/-- **On every client's request (`LeaseRevokeClaim` `0`) the claim-aware verdict is the claim-free one**
(ledger 2026-12-08). -/
theorem kvOutLCl_claim0 (M : auth.AuthMode) (cl : w64) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : Chain)
    (rq : IRRModel) (log : mvcc.Log) (h : rq.leaseRevokeClaim = W64 0) :
    kvOutLCl M cl hs ai ci rq log = kvOutL M hs ai ci rq log := by
  funext oc; unfold kvOutLCl; rw [if_neg (not_claimSkips_claim0 h)]

/-- **`kvOutL` with the outcome lease-exact at the live set `T`** in a cluster that grants leases (auth-lease S3a2,
Draft §3): the certificate the latest triples take. When `lg = false` the live set is not tied to `T` (`ltHalf` is
`True`), so the guard lets the dispatch pass the certificate on at the method's real live set. -/
def kvOutLT (M : auth.AuthMode) (lg : Bool) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : Chain)
    (rq : IRRModel) (log : mvcc.Log) (T : List w64) (oc : Outcome) : Prop :=
  kvOutL M hs ai ci rq log oc ∧ (lg = true → leaseExactL T rq log oc)

/-- **The lessor window's target, asked when the auth layer may pass** (auth-lease S4 item 7b, 2026-11-17): `winTgt`
for `rq` at `log` whenever an outcome the latest-state verdict admits is not the auth layer's rejection (a request
the auth layer refuses reaches no backend). -/
def winTgtL (M : auth.AuthMode) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : Chain) (rq : IRRModel)
    (log : mvcc.Log) (w : Option lease.LWin) (T : List w64) : Prop :=
  (∃ oc, kvOutL M hs ai ci rq log oc ∧ oc ≠ .rejected .auth) → winTgt w rq log T

/-- **The kinds the auth layer checks with a verdict that changes the KV state** (auth-lease S2): the
KV kinds and the revocation (`authChecks` without the two reads `UserGet`/`RoleGet`); the kinds of the
latest-state triples. -/
def authKVKind (k : ReqKind) : Bool := isKVKind k || k == .leaseRevoke

theorem authKVKind_of_isKVKind (k : ReqKind) (h : isKVKind k = true) : authKVKind k = true := by
  unfold authKVKind; rw [h]

/-- At a KV kind `rqOk` does not depend on the lease mode. -/
theorem rqOk_kv (lm lm' : lease.Mode) (log : mvcc.Log) (rq : IRRModel)
    (hk : isKVKind (dispatchKind rq) = true) (h : rqOk lm log rq) : rqOk lm' log rq := by
  unfold rqOk at h ⊢
  cases hd : dispatchKind rq <;> rw [hd] at h hk <;> simp_all [isKVKind]

theorem authKVKind_cases (k : ReqKind) (h : authKVKind k = true) :
    isKVKind k = true ∨ k = .leaseRevoke := by
  unfold authKVKind at h
  cases hk : isKVKind k
  · rw [hk] at h; right; simpa using h
  · left; rfl

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The applier `a` of the chain `c`'s KV triples at the latest state** (persistent;
`applierTriples`' KV clauses with the latest-state resource family `L` and the verdict at its
history, `authOutL` of the auth applier's inner chain `ci`). (Strict M1, 2026-11-06: as the auth
applier's `X.specL`, the thread's token in and back, the floors `kvLogLb`.) -/
def applierKVL (E : AEnv GF) (Ch : apply.KChan GF) (c ci : Chain) (a : GoInterface)
    (L : List auth.AuthState → IProp GF) (tracked : Bool := false) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (hs : List auth.AuthState),
      {{ putPreW E Ch c (.ok ai) info r rq o log Pre Q Post
            (authOutLL E.authMode hs (auth.authInfoM info) ci rq log (putPerms o)
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID]) ∗
          srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"Put" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostFL E c (.ok ai) info rq log F (fun oc => iprop(putAnswerIs log o resp err oc ∗
              putRejWhy E.authMode hs (auth.authInfoM info) o err oc)) Pre Post
            (authOutLL E.authMode hs (auth.authInfoM info) ci rq log (putPerms o)
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID]) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (hs : List auth.AuthState),
      {{ deletePreW E Ch c (.ok ai) info r rq o log Pre Q Post
            (fun oc => ∃ e, e = o.base.rangeEnd ∧
              authOutL E.authMode hs (auth.authInfoM info) ci rq log
                ((o.key, e, .write) :: if o.base.prevKV then [(o.key, e, .read)] else []) oc) ∗
          srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"DeleteRange" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostFL E c (.ok ai) info rq log F (deleteAnswerIs log o resp err) Pre Post
            (fun oc => ∃ e, e = o.base.rangeEnd ∧
              authOutL E.authMode hs (auth.authInfoM info) ci rq log
                ((o.key, e, .write) :: if o.base.prevKV then [(o.key, e, .read)] else []) oc) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (hs : List auth.AuthState),
      {{ rangePre E c (.ok ai) info r rq o log ∗ L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"Range" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          rangePostL E c (.ok ai) info rq o log resp err
            (fun oc => ∃ e, e = o.base.rangeEnd ∧
              authOutL E.authMode hs (auth.authInfoM info) ci rq log [(o.key, e, .read)] oc) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (skip : Bool) (rq : IRRModel) (t : TxnModel) (tw : txn.TxnModelW)
        (log F : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
        (hs : List auth.AuthState),
      {{ txnPreW E Ch c (.ok ai) info r rq t log Pre Q Post
            (txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
              (mvcc.leaseItemsOf (mvcc.stateAfter log))) ∗
          txn.txnRequestIsW r tw ∗ ⌜rq.txnW = some tw⌝ ∗
          srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
        (App (App (Val #(methods ai.ty go!"Txn" ai.v)) (Val #r)) (Val #skip))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostFL E c (.ok ai) info rq log F (txnAnswerIs log t skip resp err) Pre Post
            (txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
              (mvcc.leaseItemsOf (mvcc.stateAfter log))) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log) (T : List w64) (rs : RestM)
        (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
        (hs : List auth.AuthState),
      {{ revokePreWAt tracked E Ch c (.ok ai) info r rq id log T rs Pre Q Post
            (authOutLL E.authMode hs (auth.authInfoM info) ci rq log []
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [id]) ∗
          L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"LeaseRevoke" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          apply.applyTok E ∗ L hs ∗
          kvPostFL E c (.ok ai) info rq log []
            (fun o => iprop(revokeOutcomeIs resp err o ∗ revokeResAfter E rq T rs resp err o)) Pre Post
            (authOutLL E.authMode hs (auth.authInfoM info) ci rq log []
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [id]) (revokeNoEff rq T rs) }}))

instance applierKVL_persistent (E : AEnv GF) (Ch : apply.KChan GF) (c ci : Chain) (a : GoInterface)
    (L : List auth.AuthState → IProp GF) (tracked : Bool) : Persistent (applierKVL E Ch c ci a L tracked) := by
  unfold applierKVL; infer_instance

/-- **`applierKVL` of the current applier, a `NOSPACE` alarm raised or not** (`cap`; #89 piece E): a put and a transaction
answered by `capOut cap`'s verdict (the capped applier refuses ahead of the auth layer), their window asked only of a request
it lets through; the other methods as `applierKVL`'s, the capped applier only promoting them. -/
def applierKVLC (cap : Bool) (E : AEnv GF) (Ch : apply.KChan GF) (c ci : Chain) (a : GoInterface)
    (L : List auth.AuthState → IProp GF) (tracked : Bool := false) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (hs : List auth.AuthState),
      {{ putPreWC E Ch c (.ok ai) info r rq o log Pre Q Post
            (capOut cap rq (authOutLL E.authMode hs (auth.authInfoM info) ci rq log (putPerms o)
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID]))
            (capFree cap rq ∧ ∃ oc, authOutLL E.authMode hs (auth.authInfoM info) ci rq log (putPerms o)
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID] oc ∧ oc ≠ .rejected .auth) ∗
          srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"Put" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostFL E c (.ok ai) info rq log F (fun oc => iprop(putAnswerIs log o resp err oc ∗
              putRejWhy E.authMode hs (auth.authInfoM info) o err oc)) Pre Post
            (capOut cap rq (authOutLL E.authMode hs (auth.authInfoM info) ci rq log (putPerms o)
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID])) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (hs : List auth.AuthState),
      {{ deletePreW E Ch c (.ok ai) info r rq o log Pre Q Post
            (fun oc => ∃ e, e = o.base.rangeEnd ∧
              authOutL E.authMode hs (auth.authInfoM info) ci rq log
                ((o.key, e, .write) :: if o.base.prevKV then [(o.key, e, .read)] else []) oc) ∗
          srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"DeleteRange" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostFL E c (.ok ai) info rq log F (deleteAnswerIs log o resp err) Pre Post
            (fun oc => ∃ e, e = o.base.rangeEnd ∧
              authOutL E.authMode hs (auth.authInfoM info) ci rq log
                ((o.key, e, .write) :: if o.base.prevKV then [(o.key, e, .read)] else []) oc) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (hs : List auth.AuthState),
      {{ rangePre E c (.ok ai) info r rq o log ∗ L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"Range" ai.v)) (Val #r))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          rangePostL E c (.ok ai) info rq o log resp err
            (fun oc => ∃ e, e = o.base.rangeEnd ∧
              authOutL E.authMode hs (auth.authInfoM info) ci rq log [(o.key, e, .read)] oc) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (skip : Bool) (rq : IRRModel) (t : TxnModel) (tw : txn.TxnModelW)
        (log F : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
        (hs : List auth.AuthState),
      {{ txnPreWC E Ch c (.ok ai) info r rq t log Pre Q Post
            (capOut cap rq (txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
              (mvcc.leaseItemsOf (mvcc.stateAfter log))))
            (capFree cap rq ∧ ∃ oc, txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) oc ∧ oc ≠ .rejected .auth) ∗
          ⌜rqTxnFits rq⌝ ∗ txn.txnRequestIsW r tw ∗ ⌜rq.txnW = some tw⌝ ∗
          srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
        (App (App (Val #(methods ai.ty go!"Txn" ai.v)) (Val #r)) (Val #skip))
      {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
          kvPostFL E c (.ok ai) info rq log F (txnAnswerIs log t skip resp err) Pre Post
            (capOut cap rq (txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
              (mvcc.leaseItemsOf (mvcc.stateAfter log)))) ∗
          L hs ∗ traceRes trace ∗ apply.applyTok E }}) ∗
    □ (∀ (r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log) (T : List w64) (rs : RestM)
        (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
        (hs : List auth.AuthState),
      {{ revokePreWAt tracked E Ch c (.ok ai) info r rq id log T rs Pre Q Post
            (authOutLL E.authMode hs (auth.authInfoM info) ci rq log []
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [id]) ∗
          L hs ∗ apply.applyTok E }}
        (App (Val #(methods ai.ty go!"LeaseRevoke" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          apply.applyTok E ∗ L hs ∗
          kvPostFL E c (.ok ai) info rq log []
            (fun o => iprop(revokeOutcomeIs resp err o ∗ revokeResAfter E rq T rs resp err o)) Pre Post
            (authOutLL E.authMode hs (auth.authInfoM info) ci rq log []
              (mvcc.leaseItemsOf (mvcc.stateAfter log)) [id]) (revokeNoEff rq T rs) }}))

instance applierKVLC_persistent (cap : Bool) (E : AEnv GF) (Ch : apply.KChan GF) (c ci : Chain) (a : GoInterface)
    (L : List auth.AuthState → IProp GF) (tracked : Bool) : Persistent (applierKVLC cap E Ch c ci a L tracked) := by
  unfold applierKVLC; infer_instance

end defs

end apply

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

open Iris.ProofMode in
/-- (Lease timing S5 stage B, ledger 2026-12-07, the skip guard) **The certificates the KV triples ask, guarded by
the claim**: a certificate of the outcomes `X` admits is one of those it admits when the claim `cl` does not skip
`rq` (the triples' premise: a revocation `dispatch` skips at `cl` never reaches the chain). -/
theorem apply.certPreVW_guard (cl : w64) (v3 : Bool) (E : apply.AEnv GF) (c : apply.Chain) (rq : IRRModel)
    (log : mvcc.Log) (X : apply.Outcome → Prop) :
    apply.certPreVW v3 E c rq log X ⊢
      apply.certPreVW v3 E c rq log (fun oc => And (Not (apply.claimSkips cl rq v3)) (X oc)) := by
  cases v3
  · simp only [apply.certPreVW, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [apply.certPreVW, ↓reduceIte]
    exact apply.certPreW_mono E c rq log _ _ (fun oc hx => hx.2)

/-- The guarded certificate at a request the claim does not skip is the unguarded one. -/
theorem apply.certPreW_unguard {cl : w64} {v3 : Bool} (E : apply.AEnv GF) (c : apply.Chain) (rq : IRRModel)
    (log : mvcc.Log) (X : apply.Outcome → Prop) (h : ¬ apply.claimSkips cl rq v3) :
    apply.certPreW E c rq log (fun oc => And (Not (apply.claimSkips cl rq v3)) (X oc)) ⊢
      apply.certPreW E c rq log X :=
  apply.certPreW_mono E c rq log _ _ (fun oc hx => ⟨h, hx⟩)

/-- **`a.dispatch(r, shouldApplyV3)` on a KV request, the verdict at the latest state** (see the
file header): `dispatch.spec`'s triple for a KV request or a revocation (`authKVKind`, auth-lease S2: with
the revocation's resources as `dispatch.spec` threads them, the live set's half `T`, `revokeOwn`, the
rest after `revokeRest`, its answer `opAnsR`; until then `isKVKind`) with the current applier's
KV triples at the latest state (`applierKVL`) and the latest-state resource `L hs` (N1b-1: no
shape of the checked permissions, Go's verdict being exact for every request); besides `dispatch.spec`'s postcondition, `L hs` back and, when
applied, the outcome decided at the latest state (`kvOutL`); a put the auth layer rejected, why (`putWhyAr`). (Strict M1, 2026-11-06: over
`dispatch.spec`'s restated resources, `kvOwnPre` in place of `kvOwn ∗ storeWT ∗ cPre`, the floor
`kvLogLb`, the thread's token in and back with a reader token of the backend.) -/
abbrev apply.uberApplier.dispatch.kvSpecL (tracked : Bool := false) : Prop :=
  ∀ (E : apply.AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : ApplierOptions) (c : apply.Chain) (a : GoInterface)
    (r : Loc) (rq : IRRModel) (skip v3 : Bool) (log F : mvcc.Log) (Pre Q Post : IProp GF)
    (rs : apply.RestM) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (T : List w64) (cl : w64) (cap : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.chainRes c a info ∗
      structFieldRef uberApplier go!"applyV3" p ↦ a ∗ apply.applierSpec E Ch c a ∗
      apply.kvOwnPreRev tracked v3 E Ch c rq log T (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM info) ci rq log T)) Pre Q Post cl apply.bkRd ∗
      apply.certPreVW v3 E c rq log (fun oc => And (Not (apply.claimSkips cl rq v3))
        (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM info) ci rq log T) oc)) ∗
      ⌜apply.rqOk E.lm log rq ∧ apply.dispatchOk E.authOn rq⌝ ∗
      ⌜(E.lg = true → ¬ apply.claimSkips cl rq v3 → apply.capFree cap rq → apply.winTgtL E.authMode hs (auth.authInfoM info) ci rq log E.win T) ∧
        (E.lg = false → E.win = none)⌝ ∗ ⌜c.authOn = E.authOn⌝ ∗
      srvApi.kvLogLb E.γs F ∗ apply.applyTok E ∗ E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
      apply.ltHalf E T ∗ apply.revokeOwn E rq ∗
      apply.applierKVLC cap E Ch c ci a L tracked ∗ L hs ∗
      ⌜apply.authKVKind (apply.dispatchKind rq) = true ∧
        apply.revokeGate tracked v3 E rq cl⌝ ∗ apply.claimHalf E cl ∗ apply.lrOwn E }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"dispatch")) (Val #r)) (Val #v3))
  {{ (ar : Loc), RET #ar; apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ apply.chainResAny c a ∗
      E.FS ∗ apply.revokeOwn E rq ∗ apply.opAnsR E rq T rs ar ∗
      ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
        structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.applierSpec E Ch c' a' ∗
        apply.kvOwn E (o.logAfter log) ∗
        apply.ltHalf E (apply.revokeIds rq v3 o T) ∗
        E.RO (apply.revokeRest T rq v3 o (apply.restAfter rq v3 rs)) ∗
        apply.cPost v3 Pre Post (o.logAfter log = log ∧ apply.revokeIds rq v3 o T = T ∧
          apply.revokeRest T rq v3 o (apply.restAfter rq v3 rs) = rs) ∗
        ⌜apply.dispatchStepCl cl c rq v3 log o ∧ apply.chainAfter rq v3 c c' ∧
          apply.kvFloorOk rq v3 F log o ∧ a' = a ∧ c' = c⌝ ∗
        (∀ _ : v3 = true, apply.chainClass E.authMode info c rq o) ∗
        apply.resTrace ar ∗ L hs ∗
        ⌜v3 = true → apply.capOut cap rq (apply.kvOutLCl E.authMode cl hs (auth.authInfoM info) ci rq log) o⌝ ∗
        ⌜v3 = true → E.lg = true → apply.leaseExactL T rq log o⌝ ∗
        apply.putWhyAr E.authMode hs (auth.authInfoM info) rq ar (.dispatched o skip) ∗
        apply.dispatchResult rq v3 log skip ar o }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The auth applier's KV triples at the latest state** (`applierKVL`), from its methods'
latest-state specs (E2s), over its store at the latest state (`authIsL`; auth-lease S2: until then also
the lessor finding no lease, `lessorNil`). -/
theorem apply.applierKVL_auth
    (hRange : apply.authApplierV3.Range.specL (GF := GF) (hG := hG))
    (hDel : apply.authApplierV3.DeleteRange.specL (GF := GF) (hG := hG))
    (hPut : apply.authApplierV3.Put.specL (GF := GF) (hG := hG))
    (hTxn : apply.authApplierV3.Txn.specL (GF := GF) (hG := hG))
    (hRev : apply.authApplierV3.LeaseRevoke.specL (GF := GF) (hG := hG))
    (E : apply.AEnv GF) {Ch : apply.KChan GF} (ci : apply.Chain) (inner : GoInterface) (p : Loc)
    (L : List auth.AuthState → IProp GF) (hLh : apply.lendsHeld E L) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.authIs E p inner ∗ apply.authIsL E p L ∗ apply.applierSpec E Ch ci inner ⊢
      apply.applierKVL E Ch (.auth E.authOn ci) ci
        (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p) L := by
  iintro ⟨#Hpkg, #Ha, #HaL, #Hin⟩
  iunfold apply.applierKVL
  iexists ⟨go.GoType.PointerType authApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · -- Put
    imodintro
    iintro %r %rq %o %log %F %Pre %Q %Post %info %hs
    imodintro
    iintro %Φ' ⟨Hpre, #HF, HL, Htt⟩ HΦ'
    iapply (hPut E Ch ci inner p r rq o log F Pre Q Post info L hs hLh) $$ [Hpre HL Htt] HΦ'
    iframe Hpre HL Htt
    iframe #
  isplitr
  · -- DeleteRange
    imodintro
    iintro %r %rq %o %log %F %Pre %Q %Post %info %hs
    imodintro
    iintro %Φ' ⟨Hpre, #HF, HL, Htt⟩ HΦ'
    iapply (hDel E Ch ci inner p r rq o log F Pre Q Post info L hs hLh) $$ [Hpre HL Htt] HΦ'
    iframe Hpre HL Htt
    iframe #
  isplitr
  · -- Range
    imodintro
    iintro %r %rq %o %log %info %hs
    imodintro
    iintro %Φ' ⟨Hpre, HL, Htt⟩ HΦ'
    iapply (hRange E Ch ci inner p r rq o log info L hs hLh) $$ [Hpre HL Htt] HΦ'
    iframe Hpre HL Htt
    iframe #
  isplitr
  · -- Txn
    imodintro
    iintro %r %skip %rq %t %tw %log %F %Pre %Q %Post %info %hs
    imodintro
    iintro %Φ' ⟨Hpre, #HRW, %Htw, #HF, HL, Htt⟩ HΦ'
    iapply (hTxn E Ch ci inner p r skip rq t tw log F Pre Q Post info L hs hLh) $$ [Hpre HL Htt] HΦ'
    iframe Hpre HL Htt
    iframe #
    ipureintro; exact Htw
  · -- LeaseRevoke (auth-lease S2)
    imodintro
    iintro %r %rq %id %log %T %rs %Pre %Q %Post %info %hs
    imodintro
    iintro %Φ' ⟨Hpre, HL, Htt⟩ HΦ'
    iapply (hRev E Ch ci inner p r rq id log T rs Pre Q Post info L hs hLh) $$ [Hpre HL Htt] HΦ'
    iframe Hpre HL Htt
    iframe #
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hin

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
  · ipureintro; simp [apply.kvFloorOk, apply.isFloorKind, apply.dispatchStepCl, apply.claimSkips, apply.dispatchStep, apply.chainAfter, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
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
    refine ⟨?_, Or.inl rfl, ?_, rfl, rfl⟩
    · refine apply.dispatchStepCl_of (apply.not_claimSkips_kind (by simp [hk])) ?_; simp only [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind,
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
/-- The postcondition for a request whose outcome `oc` is the chain's (`Hst`). -/
local macro "fin_kvL" : tactic => `(tactic| (
  (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
  iframe Htt Hrt Hres Hrv
  isplitl []
  · iapply apply.opAnsR_other <;> simp [hk]
  iexists (GoInterface.ok ai), c, oc
  iframe Ha Hs Hkv
  isplitl [HLt]
  · rw [apply.revokeIds_nonRevoke _ _ _ _ (by simp [hk])]; iexact HLt
  isplitl [HRO]
  · rw [apply.revokeRest_nonRevoke _ _ _ _ _ (by simp [hk])]; iexact HRO
  isplitl [HPP]
  · simp only [apply.cPost, ↓reduceIte]
    icases HPP with (HP | ⟨HP, %hN⟩)
    · ileft; iexact HP
    · iright; iframe HP; ipureintro
      refine ⟨hN.1, apply.revokeIds_nonRevoke _ _ _ _ (by simp [hk]), ?_⟩
      rw [apply.revokeRest_nonRevoke _ _ _ _ _ (by simp [hk])]
      exact apply.restAfter_other _ _ _ (by first | assumption | simp_all) (by first | assumption | simp_all) (by first | (intro h; simp [h] at hk) | (rw [hk]; decide) | assumption | simp_all)
  isplitr
  · ipureintro
    refine ⟨?_, Or.inl rfl, ?_, rfl, rfl⟩
    · refine apply.dispatchStepCl_of (apply.not_claimSkips_kind (by simp [hk])) ?_; simp only [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind,
        Bool.false_eq_true, _root_.or_self, ↓reduceIte]
      first | exact Hst.1 | exact Hst
    · first | exact fun _ _ => Hst.2 | simp [apply.kvFloorOk, apply.isFloorKind, hk]
  isplitl []
  · iintro %_; iexact Hcls
  first | isplitl [Htrc] | isplitl []
  · iapply apply.resTrace_of $$ H0
    first | iexact Htrc | iapply apply.traceRes_null
  isplitl [HL]
  · iexact HL
  isplitr
  · ipureintro; intro _; exact apply.capOut_mono (fun _ h => apply.kvOutLCl_of (apply.not_claimSkips_kind (by simp [hk])) h) HXo
  isplitr
  · ipureintro; intro _; exact HXe
  isplitl []
  · first
    | iapply (apply.putWhyAr_of E.authMode hh (auth.authInfoM info) rq _ x oc skip _ hs) $$ H0 HpR0
    | iapply (apply.putWhyAr_nonPut _ _ _ _ _ _ (by simp [hk]))
  simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
  iframe %hn
  iexists _
  iframe H0
  isplitl; rotate_left
  · first | iexact HeI | iapply applyErrIs_nil
  simp only [apply.dispatchAnswer, hk]))

set_option hygiene false in
/-- (Lease timing S5 stage B, the claim tie's ghost) The apply thread's claim, unchanged by a request other than
`LeasePrimary` (`claimNext_other`, from `hk`) or without `v3` (`claimNext_false`), and its lease-primary resource, given
back. -/
local macro "claim_fin" : tactic => `(tactic| (
  (try rw [apply.claimNext_other (by simp [hk])])
  (try rw [apply.claimNext_false])
  iframe Hcl Hlr))

set_option hygiene false in
/-- A case of the second `switch` at the join point (`R` of the `wp_join` below): `ar` (made
read-only) and `op` as computed, then the postcondition of `dispatch` at `ar`. -/
local macro "join_ar" : tactic => `(tactic| (
  wp_join_done
  persist_ar
  imodintro
  iexists _, _, _, _, _
  iframe a r ar op H0 HeI
  -- (prove-etcdserver, 2026-11-20) `op` is a literal operation name: valid UTF-8, for the metrics
  isplitr
  · ipureintro; decide
  claim_fin))


set_option linter.unusedVariables false in
set_option maxHeartbeats 10000000 in
/-- **`dispatch` on a KV request, the verdict at the latest state** (see the file header). -/
theorem apply.uberApplier.dispatch.wp_proofKvLAt (tracked : Bool) [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG)) :
    apply.uberApplier.dispatch.kvSpecL (GF := GF) (hG := hG) tracked := by
  intro E Ch p opts c a r rq skip v3 log F Pre Q Post rs info ci L hh T cl cap
  wp_start as ⟨#Hu, #Hw, Hres, Ha, #Hs, Hkv, #Hcp, %Hok, %Hwin, %HcE, #HF, Htt, HFS, HSp, HRO, HLt, Hrv, #HKV, HL, %Hx, Hcl, Hlr⟩
  imod machineClockLb_min with #Hmclk
  have hwL : ∀ L' : List w64, ¬ apply.claimSkips cl rq v3 → apply.capFree cap rq → (E.lg = true → L' = T) →
      (∃ oc, apply.kvOutL E.authMode hh (auth.authInfoM info) ci rq log oc ∧ oc ≠ .rejected .auth) →
      apply.winTgt E.win rq log L' := fun L' hns hf h hx => by
    cases hlg : E.lg
    · rw [Hwin.2 hlg]; exact apply.winTgt_none _ _ _
    · rw [h hlg]; exact Hwin.1 hlg hns hf hx
  obtain ⟨Hkk, Hraw⟩ := Hx
  ihave #Hu' := Hu
  iunfold apply.uberIs at Hu'
  icases Hu' with ⟨%Hpn, #Hopts, #Hlg, #Has, #Hwad, %base, #Hbase, #Hbs, -, -, #Hlpf, #Hlp⟩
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
  ihave #HTxW := HTx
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
  iunfold apply.applierKVLC at HKV
  icases HKV with ⟨%ai', %Hai', #HPutL, #HDelL, #HRangeL, #HTxnL, #HRevL⟩
  injection Hai' with Hai'
  subst Hai'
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
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zClusterVersionSet : rq.clusterVersionSet = none := nCV.1 (by simpa using Hif)
  wp_if_destruct
  · -- ClusterMemberAttrSet
    have hl : lCM ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCM.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HCM
    have hk : dispatchKind rq = .clusterMemberAttrSet := by simp [dispatchKind, zClusterVersionSet, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zClusterMemberAttrSet : rq.clusterMemberAttrSet = none := nCM.1 (by simpa using Hif)
  -- (D22, 2026-10-23) no other request changes the rest buckets
  ihave HRO : iprop(E.RO (apply.restAfter rq v3 rs)) $$ [HRO]
  · rw [apply.restAfter_other rq v3 rs zClusterVersionSet zClusterMemberAttrSet
      (fun h => absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, h]))]; iexact HRO
  wp_if_destruct
  · -- DowngradeInfoSet (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lDI ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDI.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HDI
    have hk : dispatchKind rq = .downgradeInfoSet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zDowngradeInfoSet : rq.downgradeInfoSet = none := nDI.1 (by simpa using Hif)
  wp_if_destruct
  · -- DowngradeVersionTest: nothing
    have hl : lDT ≠ null := by simpa using Hif
    have hs : rq.downgradeVersionTest = true := by
      cases h : rq.downgradeVersionTest
      · exact absurd (nDT.2 h) hl
      · rfl
    have hk : dispatchKind rq = .downgradeVersionTest := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zDowngradeVersionTest : rq.downgradeVersionTest = false := nDT.1 (by simpa using Hif)
  have hpre : apply.preV3Kind (dispatchKind rq) = false :=
    apply.preV3Kind_dispatchKind rq zClusterVersionSet zClusterMemberAttrSet zDowngradeInfoSet zDowngradeVersionTest
  cases v3
  · -- not `shouldApplyV3`: nil
    (try wp_auto)
    ok_path_nil
    iapply HΦ
    rw [apply.claimNext_false]
    iframe Hcl Hlr
    iframe HFS Hrv
    ihave ⟨Hkv, Hrt, Hc⟩ := apply.kvOwnPreRev_kvOwn tracked false E _ _ _ log _ Pre Q Post $$ Hkv
    ihave Hres := apply.chainResAny_of _ _ _ $$ Hres
    iframe Htt Hrt Hres
    isplitl []
    · iapply apply.opAnsR_null
    iexists (GoInterface.ok ai), c, (Outcome.applied log false)
    simp only [apply.Outcome.logAfter]
    iframe Ha Hs Hkv
    isplitl [HLt]
    · rw [apply.revokeIds_noV3]; iexact HLt
    isplitl [HRO]
    · rw [apply.revokeRest_noV3]; iexact HRO
    isplitl [Hc]
    · simp only [apply.cPost, Bool.false_eq_true, ↓reduceIte]; iexact Hc
    isplitr
    · ipureintro; simp [apply.kvFloorOk, apply.dispatchStepCl, apply.claimSkips, apply.dispatchStep, apply.chainAfter, hpre]
    isplitl []
    · iintro %h; cases h
    isplitl []
    · iapply apply.resTrace_null
    iframe HL
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · ipureintro; intro h; cases h
    isplitl []
    · iapply (apply.putWhyAr_ne _ _ _ _ _ _ (fun _ h => by cases h))
    simp only [apply.dispatchResult, hpre, Bool.false_eq_true, _root_.or_self, ↓reduceIte]
    ipureintro; trivial
  (try wp_auto)
  ihave #HSp : apply.ciSplit E Pre $$ [HSp]
  · simp only [↓reduceIte]; iexact HSp
  ihave #Hcp := apply.certPreVW_true E c rq log _ $$ Hcp
  -- the second `switch`: each case computes `ar` and `op` and establishes the postcondition
  -- at `ar`; the `return` and the deferred metrics, after the join, are verified once (not
  -- once per request kind)
  wp_join iprop(|==> ∃ (resp : google_golang_org.protobuf.reflect.protoreflect.ProtoMessage)
      (err : GoError) (physc : GoChan) (trace : Loc) (opS : GoString),
      a_ptr ↦ p ∗ r_ptr ↦ r ∗ ar_ptr ↦ «$r0_ptr» ∗ op_ptr ↦ opS ∗ ⌜utf8Valid opS⌝ ∗
      «$r0_ptr» ↦□ Result.mk resp err physc trace ∗ applyErrIs err ∗
      (apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.chainResAny c (GoInterface.ok ai) ∗ apply.revokeOwn E rq ∗ apply.opAnsR E rq T rs «$r0_ptr» ∗
        ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
          structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.applierSpec E Ch c' a' ∗
          apply.kvOwn E (o.logAfter log) ∗
          apply.ltHalf E (apply.revokeIds rq true o T) ∗
          E.RO (apply.revokeRest T rq true o (apply.restAfter rq true rs)) ∗
          apply.cPost true Pre Post (o.logAfter log = log ∧ apply.revokeIds rq true o T = T ∧
            apply.revokeRest T rq true o (apply.restAfter rq true rs) = rs) ∗
          ⌜apply.dispatchStepCl cl c rq true log o ∧ apply.chainAfter rq true c c' ∧
            apply.kvFloorOk rq true F log o ∧ a' = GoInterface.ok ai ∧ c' = c⌝ ∗
          (∀ _ : true = true, apply.chainClass E.authMode info c rq o) ∗
          apply.resTrace «$r0_ptr» ∗ L hh ∗
          ⌜true = true → apply.capOut cap rq (apply.kvOutLCl E.authMode cl hh (auth.authInfoM info) ci rq log) o⌝ ∗
          ⌜true = true → E.lg = true → apply.leaseExactL T rq log o⌝ ∗
          apply.putWhyAr E.authMode hh (auth.authInfoM info) rq «$r0_ptr» (.dispatched o skip) ∗
          apply.dispatchResult rq true log skip «$r0_ptr» o))
    with [a r ar op «$r0» Hres Ha Hkv Htt HL HRO HLt Hrv Hcl Hlr]
  · -- Range
    have hl : lRa ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRa.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRa
    have hk : dispatchKind rq = .range := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPreRev_kvOwn tracked true E _ _ _ log _ Pre Q Post $$ Hkv
    wp_apply HRangeL $$ %lRa %rq %x %log %info %hh [Hkv Hres HL Htt] as %resp %trace %err ⟨Hpost, HL, Htrc, Htt⟩
    · isplitl [Hkv Hres]
      · iunfold apply.rangePre
        isplitr
        · ipureintro; exact ⟨hs, hk, hok x hs⟩
        iframe HR
        iframe
      iframe HL Htt
    iunfold apply.rangePostL at Hpost
    icases Hpost with ⟨%oc, %Hst0, Hans, Hkv, Hres, #Hcls⟩
    have Hst := Hst0.1
    have HXe : E.lg = true → apply.leaseExactL T rq log oc := fun _ =>
      apply.leaseExactL_other T rq log oc (by rw [hk]; decide) (by rw [hk]; decide)
    have hfr : apply.capFree cap rq := fun _ => apply.cappedRefuses_eq_false rq (Or.inl hk)
    have hcE : ∀ X, apply.capOut cap rq X = X := fun X => apply.capOut_of_free X hfr
    have HXo : apply.capOut cap rq (apply.kvOutL E.authMode hh (auth.authInfoM info) ci rq log) oc := by
      rw [hcE]; simp only [apply.kvOutL, hk]; exact ⟨x, hs, Hst0.2⟩
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.rangeOutcomeIs_errIs _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    ihave HPP : iprop(Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ True⌝)) $$ [HPre]
    · iright; iframe HPre; ipureintro
      refine ⟨apply.chainStep_logAfter_of rq log (fun o h => ?_) c oc Hst, trivial⟩
      simp only [apply.backendStep, hk] at h; subst h; rfl
    fin_kvL
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zRange : rq.range = none := nRa.1 (by simpa using Hif)
  wp_if_destruct
  · -- Put
    have hl : lPu ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nPu.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HPu
    have hk : dispatchKind rq = .put := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, hs]
    have hns : ¬ apply.claimSkips cl rq true := apply.not_claimSkips_kind (by rw [hk]; decide)
    ihave #Hcp := apply.certPreW_unguard E c rq log _ hns $$ Hcp
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    ihave Hkv := apply.kvOwnPreRev_other tracked E _ c rq log T Pre Q Post Hraw (by rw [hk]; decide) $$ Hkv
    ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    ihave ⟨%Lm, %HLm, Hmp, HLt⟩ := apply.mPreKL_at_ltHalf E _ c _ info _ log T Pre Q Post $$ [$Hmp $HLt]
    ihave Hmp := apply.mPreAt_monoX _ _ _ _ _ _ _ _
      (X' := apply.capOut cap rq (apply.authOutLL E.authMode hh (auth.authInfoM info) ci rq log (apply.putPerms x)
        (mvcc.leaseItemsOf (mvcc.stateAfter log)) [x.leaseID])) Pre Q Post
      (fun oc _ hx he => apply.capOut_mono (fun _ hx => ⟨by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hx⟩, fun hlg => HLm hlg ▸ he⟩) hx) $$ Hmp
    wp_apply HPutL $$ %lPu %rq %x %log %F %Pre %Q %Post %info %hh [Hmp HL Htt] as %resp %trace %err ⟨Hpost, HL, Htrc, Htt⟩
    · iframe HF HL Htt
      iunfold apply.putPreWC
      isplitr
      · ipureintro; exact ⟨hs, hk, hok.1, hok.2 x hs⟩
      ihave #HcpK := apply.certPreW_mono E c rq log _ _
        (fun oc (h : _ ∧ apply.leaseExactL Lm rq log oc) => apply.capOut_mono (fun _ hx => ⟨by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hx⟩,
          fun hlg => HLm hlg ▸ h.2⟩) h.1) $$ Hcp
      iframe HR
      iexists Lm
      isplitr
      · ipureintro; exact fun ⟨hf, oc, hX, hne⟩ => hwL Lm hns hf HLm ⟨oc, by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hX⟩, hne⟩
      iframe HcpK Hmp
    iunfold apply.kvPostFL at Hpost
    icases Hpost with ⟨%oc, %Hst0, ⟨Hans, #HpR0⟩, ⟨%Lk, %Hex, Hkv⟩, Hres, HPP, #Hcls, -⟩
    ihave ⟨%HLk, Hkv, HLt⟩ := apply.kvOwnAt_ltHalf E _ Lk T $$ [$Hkv $HLt]
    ihave Hkv := apply.kvOwn_of_at E _ Lk $$ Hkv
    have HXe : E.lg = true → apply.leaseExactL T rq log oc := fun hlg => HLk hlg ▸ Hex
    have Hst := And.intro Hst0.1 Hst0.2.1
    have HXo : apply.capOut cap rq (apply.kvOutL E.authMode hh (auth.authInfoM info) ci rq log) oc :=
      apply.capOut_mono (fun _ hx => by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hx⟩) Hst0.2.2
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.putAnswerIs_errIs _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    fin_kvL
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zPut : rq.put = none := nPu.1 (by simpa using Hif)
  wp_if_destruct
  · -- DeleteRange
    have hl : lDe ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDe.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HDe
    have hk : dispatchKind rq = .deleteRange := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, hs]
    have hfr : apply.capFree cap rq := fun _ => apply.cappedRefuses_eq_false rq (Or.inr (Or.inl hk))
    have hcE : ∀ X, apply.capOut cap rq X = X := fun X => apply.capOut_of_free X hfr
    have hns : ¬ apply.claimSkips cl rq true := apply.not_claimSkips_kind (by rw [hk]; decide)
    ihave #Hcp := apply.certPreW_unguard E c rq log _ hns $$ Hcp
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    ihave Hkv := apply.kvOwnPreRev_other tracked E _ c rq log T Pre Q Post Hraw (by rw [hk]; decide) $$ Hkv
    ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    ihave Hmp := apply.mPreKL_mPreK _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide) $$ Hmp
    ihave Hmp := apply.mPreK_monoX _ _ _ _ _ _ _
      (X' := fun oc => ∃ e, e = x.base.rangeEnd ∧ apply.authOutL E.authMode hh (auth.authInfoM info) ci rq log
        ((x.key, e, .write) :: if x.base.prevKV then [(x.key, e, .read)] else []) oc) Pre Q Post
      (fun oc _ hx => by rw [hcE]; exact ⟨by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hx⟩, fun _ =>
        apply.leaseExactL_other T rq log oc (by rw [hk]; decide) (by rw [hk]; decide)⟩) $$ Hmp
    wp_apply HDelL $$ %lDe %rq %x %log %F %Pre %Q %Post %info %hh [Hmp HL Htt] as %resp %trace %err ⟨Hpost, HL, Htrc, Htt⟩
    · iframe HF HL Htt
      iunfold apply.deletePreW
      isplitr
      · ipureintro; exact ⟨hs, hk, hok x hs⟩
      ihave #HcpK := apply.certPreW_mono E c rq log _ _
        (fun oc h => by rw [hcE]; exact ⟨by simp only [apply.kvOutL, hk]; exact ⟨x, hs, h⟩, fun _ =>
          apply.leaseExactL_other T rq log oc (by rw [hk]; decide) (by rw [hk]; decide)⟩) $$ Hcp
      iframe HR HcpK Hmp
      iexists T; ipureintro
      exact fun ⟨oc, hX, hne⟩ => hwL T hns hfr (fun _ => rfl) ⟨oc, by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hX⟩, hne⟩
    iunfold apply.kvPostFL at Hpost
    icases Hpost with ⟨%oc, %Hst0, Hans, ⟨%Lk, %Hex, Hkv⟩, Hres, HPP, #Hcls, -⟩
    ihave ⟨%HLk, Hkv, HLt⟩ := apply.kvOwnAt_ltHalf E _ Lk T $$ [$Hkv $HLt]
    ihave Hkv := apply.kvOwn_of_at E _ Lk $$ Hkv
    have HXe : E.lg = true → apply.leaseExactL T rq log oc := fun hlg => HLk hlg ▸ Hex
    have Hst := And.intro Hst0.1 Hst0.2.1
    have HXo : apply.capOut cap rq (apply.kvOutL E.authMode hh (auth.authInfoM info) ci rq log) oc := by
      rw [hcE]; simp only [apply.kvOutL, hk]; exact ⟨x, hs, Hst0.2.2⟩
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.deleteAnswerIs_errIs _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    fin_kvL
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zDeleteRange : rq.deleteRange = none := nDe.1 (by simpa using Hif)
  wp_if_destruct
  · -- Txn
    have hl : lTx ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nTx.2 h))
    have hk : dispatchKind rq = .txn := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, hs]
    have hns : ¬ apply.claimSkips cl rq true := apply.not_claimSkips_kind (by rw [hk]; decide)
    ihave #Hcp := apply.certPreW_unguard E c rq log _ hns $$ Hcp
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    obtain ⟨hok, hz⟩ := hok
    ihave #HTx := apply.optReqIs_txnW lTx rq (fun tw h => (hz tw h).1) $$ HTx
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HTx
    obtain ⟨tw, htw⟩ : ∃ tw, rq.txnW = some tw := by
      have h := hs; rw [← apply.IRRModel.txnW_map] at h
      cases h' : rq.txnW with
      | none => rw [h'] at h; cases h
      | some tw => exact ⟨tw, rfl⟩
    ihave #HRW := apply.optReqIs_some _ _ _ _ htw $$ HTxW
    ihave Hkv := apply.kvOwnPreRev_other tracked E _ c rq log T Pre Q Post Hraw (by rw [hk]; decide) $$ Hkv
    ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    ihave ⟨%Lm, %HLm, Hmp, HLt⟩ := apply.mPreKL_at_ltHalf E _ c _ info _ log T Pre Q Post $$ [$Hmp $HLt]
    ihave Hmp := apply.mPreAt_monoX _ _ _ _ _ _ _ _
      (X' := apply.capOut cap rq (apply.txnOutLL E.authMode hh (auth.authInfoM info) ci rq log tw
        (mvcc.leaseItemsOf (mvcc.stateAfter log)))) Pre Q Post
      (fun oc _ hx he => apply.capOut_mono (fun _ hx => ⟨by simp only [apply.kvOutL, hk]; exact ⟨tw, htw, hx⟩, fun hlg => HLm hlg ▸ he⟩) hx) $$ Hmp
    wp_apply HTxnL $$ %lTx %skip %rq %x %tw %log %F %Pre %Q %Post %info %hh [Hmp HL Htt] as %resp %trace %err ⟨Hpost, HL, Htrc, Htt⟩
    · iframe HF HL HRW Htt
      isplitl [Hmp]
      · iunfold apply.txnPreWC
        isplitr
        · ipureintro; exact ⟨hs, hk, (hok x hs).1, (hok x hs).2.1, (hok x hs).2.2.2⟩
        ihave #HcpK := apply.certPreW_mono E c rq log _ _
          (fun oc (h : _ ∧ apply.leaseExactL Lm rq log oc) => apply.capOut_mono (fun _ hx => ⟨by simp only [apply.kvOutL, hk]; exact ⟨tw, htw, hx⟩,
            fun hlg => HLm hlg ▸ h.2⟩) h.1) $$ Hcp
        iframe HR
        iexists Lm
        isplitr
        · ipureintro
          exact ⟨fun ⟨hf, oc, hX, hne⟩ => hwL Lm hns hf HLm ⟨oc, by simp only [apply.kvOutL, hk]; exact ⟨tw, htw, hX⟩, hne⟩,
            (hok x hs).2.2.1⟩
        iframe HcpK Hmp
      isplitr
      · ipureintro; exact fun tw' h => (hz tw' h).2
      ipureintro; exact htw
    iunfold apply.kvPostFL at Hpost
    icases Hpost with ⟨%oc, %Hst0, Hans, ⟨%Lk, %Hex, Hkv⟩, Hres, HPP, #Hcls, -⟩
    ihave ⟨%HLk, Hkv, HLt⟩ := apply.kvOwnAt_ltHalf E _ Lk T $$ [$Hkv $HLt]
    ihave Hkv := apply.kvOwn_of_at E _ Lk $$ Hkv
    have HXe : E.lg = true → apply.leaseExactL T rq log oc := fun hlg => HLk hlg ▸ Hex
    have Hst := And.intro Hst0.1 Hst0.2.1
    have HXo : apply.capOut cap rq (apply.kvOutL E.authMode hh (auth.authInfoM info) ci rq log) oc :=
      apply.capOut_mono (fun _ hx => by simp only [apply.kvOutL, hk]; exact ⟨tw, htw, hx⟩) Hst0.2.2
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.txnAnswerIs_errIs _ _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    fin_kvL
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zTxn : rq.txn = none := nTx.1 (by simpa using Hif)
  wp_if_destruct
  · -- Compaction: not a KV request (`isKVKind`)
    have hl : lCo ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCo.2 h))
    have hk : dispatchKind rq = .compaction := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zCompaction : rq.compaction = none := nCo.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseGrant
    have hl : lLG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLG
    have hk : dispatchKind rq = .leaseGrant := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zLeaseGrant : rq.leaseGrant = none := nLG.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseRevoke (auth-lease S2): the auth applier's revocation at the latest state
    have hl : lLR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLR.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLR
    have hk : dispatchKind rq = .leaseRevoke := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, hs]
    have hfr : apply.capFree cap rq := fun _ => apply.cappedRefuses_eq_false rq (Or.inr (Or.inr hk))
    have hcE : ∀ X, apply.capOut cap rq X = X := fun X => apply.capOut_of_free X hfr
    have hok : E.lm = .revocable ∧ putOk log ∧ (mvcc.stateAfter log).length ≤ 2 ^ 62 := by
      have h := (apply.rqOk_leaseRevoke _ _ _ hk).1 Hok.1
      exact ⟨h.1, h.2.2.1, h.2.2.2⟩
    iunfold apply.revokeOwn at Hrv
    rw [if_pos hk] at *
    icases Hrv with ⟨Hrdat, #Hrev⟩
    -- (lease timing S5) the claim check: `LeaseClaimCurrent` asked only of a claimed revocation
    by_cases hcl : rq.leaseRevokeClaim ≠ W64 0
    case' pos =>
      -- (lease timing S5 stage B, the claim tie's ghost) a primary's claimed revocation: `dispatch` asks
      -- `a.leasePrimary.LeaseClaimCurrent(claim)` (`lpOk`, at the apply thread's claim `cl`) and skips it
      -- unless the claim is `cl` (`claimSkips`)
      iunfold apply.lpOk at Hlp
      icases Hlp with ⟨%li, %Hli, #HLCC, -⟩
      have hd : decide (rq.leaseRevokeClaim = W64 0) = false := decide_eq_false (fun h => hcl h)
      simp only [hd, Bool.not_false]
      wp_auto
      rw [Hli]
      wp_auto
      wp_apply HLCC $$ [$Hcl $Hlr] as %b ⟨%Hb, Hcl, Hlr⟩
      have hb := Hb hcl
      cases b
      · -- skipped: `ErrNotPrimary`, no response, nothing changed (`.rejected .notPrimary`, the claim-aware verdict
        -- `kvOutLCl`'s, ledger 2026-12-08)
        have hne : rq.leaseRevokeClaim ≠ cl := fun h => by simp [h] at hb
        have hsk : apply.claimSkips cl rq true := ⟨rfl, hk, hcl, hne⟩
        ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPreRev_kvOwn tracked true E _ _ _ log _ Pre Q Post $$ Hkv
        icases apply.applyErrVars_notPrimary $$ Hev with ⟨%eP, #HeP, #HeI⟩
        wp_auto
        join_ar
        (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
        iframe Htt Hrt Hres
        isplitl [Hrdat]
        · iunfold apply.revokeOwn; rw [if_pos hk]; iframe Hrdat Hrev
        isplitl []
        · iunfold apply.opAnsR
          rw [if_pos ⟨hk, hn⟩]
          iexists _
          iframe H0
          iright
          isplitr
          · ipureintro; exact ⟨hcl, by first | rfl | trivial⟩
          iunfold txn.errVarIs
          iexists eP
          iframe HeP
          ipureintro; rfl
        iexists (GoInterface.ok ai), c, (Outcome.rejected .notPrimary)
        simp only [apply.Outcome.logAfter]
        iframe Ha Hs Hkv
        isplitl [HLt]
        · rw [apply.revokeIds_rejected]; iexact HLt
        isplitl [HRO]
        · rw [apply.restAfter_other rq true rs (by first | assumption | simp_all) (by first | assumption | simp_all) (by first | (intro h; simp [h] at hk) | (rw [hk]; decide) | assumption | simp_all), apply.revokeRest_rejected]
          iexact HRO
        isplitl [HPre]
        · simp only [apply.cPost, ↓reduceIte]
          iright; iframe HPre; ipureintro
          exact ⟨by first | rfl | trivial, by rw [apply.revokeIds_rejected],
            by rw [apply.restAfter_other rq true rs (by first | assumption | simp_all) (by first | assumption | simp_all) (by first | (intro h; simp [h] at hk) | (rw [hk]; decide) | assumption | simp_all), apply.revokeRest_rejected]⟩
        isplitr
        · ipureintro
          refine ⟨?_, Or.inl rfl, by simp [apply.kvFloorOk, apply.isFloorKind, hk], by first | rfl | trivial,
            by first | rfl | trivial⟩
          unfold apply.dispatchStepCl; rw [if_pos hsk]
        isplitl []
        · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
        isplitl []
        · iapply apply.resTrace_of $$ H0; iapply apply.traceRes_null
        isplitl [HL]
        · iexact HL
        isplitr
        · ipureintro; intro _; rw [hcE]; exact apply.kvOutLCl_skip hsk
        isplitr
        · ipureintro; intro _ _
          exact apply.leaseExactL_other T rq log _ (by rw [hk]; decide) (by rw [hk]; decide)
        isplitl []
        · iapply (apply.putWhyAr_nonPut _ _ _ _ _ _ (by simp [hk]))
        simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
        iframe %hn
        iexists _
        iframe H0
        isplitl; rotate_left
        · iexact HeI
        simp only [apply.dispatchAnswer, hk]
        ileft
        isplitr
        · ipureintro; exact ⟨by first | rfl | trivial, by first | rfl | trivial⟩
        iunfold txn.errVarIs
        iexists eP
        iframe HeP
        ipureintro; rfl
      -- the latest claim: the revocation goes on, as an unclaimed one
      have hns : ¬ apply.claimSkips cl rq true := fun h => h.2.2.2 (by simpa using hb)
      ihave #Hcp := apply.certPreW_unguard E c rq log _ hns $$ Hcp
    case' neg =>
      have hc0 : rq.leaseRevokeClaim = W64 0 := Classical.byContradiction hcl
      have hns : ¬ apply.claimSkips cl rq true := apply.not_claimSkips_claim0 hc0
      ihave #Hcp := apply.certPreW_unguard E c rq log _ hns $$ Hcp
      have hd : decide (rq.leaseRevokeClaim = W64 0) = true := decide_eq_true hc0
      simp only [hd, Bool.not_true]
    all_goals
      ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPreRev_revokePreWAt tracked E _ c _ info lLR rq x log T
        (apply.restAfter rq true rs) Pre Q Post cl
        (apply.authOutLL E.authMode hh (auth.authInfoM info) ci rq log []
          (mvcc.leaseItemsOf (mvcc.stateAfter log)) [x])
        hs hk hok Hraw hns
        (fun oc hx => by rw [hcE]; exact ⟨by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hx⟩, fun _ =>
          apply.leaseExactL_other T rq log oc (by rw [hk]; decide) (by rw [hk]; decide)⟩)
        (fun ⟨oc, hX, hne⟩ => hwL T hns hfr (fun _ => rfl)
          ⟨oc, by simp only [apply.kvOutL, hk]; exact ⟨x, hs, hX⟩, hne⟩)
        $$ [$Hkv $Hres $Hcp $HR $Hrdat $Hrev $HLt $HRO]
      wp_auto
      wp_apply HRevL $$ %lLR %rq %x %log %T %(apply.restAfter rq true rs) %Pre %Q %Post %info %hh
        [$Hmp $HL $Htt] as %resp %err ⟨Htt, HL, Hpost⟩
      iunfold apply.kvPostFL at Hpost
      icases Hpost with ⟨%oc, %Hst0, ⟨Hans, HRa⟩, Hkv, Hres, HPP, #Hcls, -⟩
      ihave Hkv := apply.kvOwn_of_atP E _ _ $$ Hkv
      iunfold apply.revokeResAfter at HRa
      icases HRa with ⟨Hrdat, -, HLt, HRO, Hra⟩
      have Hst := Hst0.1
      have HXo : apply.capOut cap rq (apply.kvOutL E.authMode hh (auth.authInfoM info) ci rq log) oc := by
        rw [hcE]; simp only [apply.kvOutL, hk]; exact ⟨x, hs, Hst0.2.2⟩
      ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.revokeOutcomeIs_errIs _ _ _) $$ [$Hev $Hans]
      join_ar
      (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
      iframe Htt Hrt Hres
      isplitl [Hrdat]
      · iunfold apply.revokeOwn; rw [if_pos hk]; iframe Hrdat Hrev
      isplitl [Hra]
      · iunfold apply.opAnsR
        rw [if_pos ⟨hk, hn⟩]
        iexists _
        iframe H0
        ileft; iexact Hra
      iexists (GoInterface.ok ai), c, oc
      iframe Ha Hs Hkv HLt HRO
      isplitl [HPP]
      · simp only [apply.cPost, ↓reduceIte]
        icases HPP with (HP | ⟨HP, %hN⟩)
        · ileft; iexact HP
        · iright; iframe HP; ipureintro
          have hra := apply.restAfter_other rq true rs (by first | assumption | simp_all) (by first | assumption | simp_all) (by first | (intro h; simp [h] at hk) | (rw [hk]; decide) | assumption | simp_all)
          obtain ⟨h1, h2, h3⟩ := hN
          rw [hra] at h3 ⊢
          exact ⟨h1, h2, h3⟩
      isplitr
      · ipureintro
        refine ⟨?_, Or.inl rfl, by simp [apply.kvFloorOk, apply.isFloorKind, hk], rfl, rfl⟩
        refine apply.dispatchStepCl_of hns ?_
        simp only [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind,
          Bool.false_eq_true, _root_.or_self, ↓reduceIte]
        exact Hst
      isplitl []
      · iintro %_; iexact Hcls
      isplitl []
      · iapply apply.resTrace_of $$ H0; iapply apply.traceRes_null
      isplitl [HL]
      · iexact HL
      isplitr
      · ipureintro; intro _; exact apply.capOut_mono (fun _ h => apply.kvOutLCl_of hns h) HXo
      isplitr
      · ipureintro; intro _ _
        exact apply.leaseExactL_other T rq log oc (by rw [hk]; decide) (by rw [hk]; decide)
      isplitl []
      · iapply (apply.putWhyAr_nonPut _ _ _ _ _ _ (by simp [hk]))
      simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      iright; iexists resp; iframe Hans; ipureintro; rfl
  have zLeaseRevoke : rq.leaseRevoke = none := nLR.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeasePrimary: not a KV kind (`authKVKind`), excluded by the premise
    have hl : lLP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLP.2 h))
    have hk : dispatchKind rq = .leasePrimary := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zLeasePrimary : rq.leasePrimary = none := nLP.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseCheckpoint
    have hl : lLC ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLC.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLC
    have hk : dispatchKind rq = .leaseCheckpoint := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zLeaseCheckpoint : rq.leaseCheckpoint = none := nLC.1 (by simpa using Hif)
  wp_if_destruct
  · -- Alarm: not admitted (`rqOk`; D22, 2026-10-23: its writer takes `AEnv.RW`)
    have hl : lAl ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nAl.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HAl
    have hk : dispatchKind rq = .alarm := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAlarm : rq.alarm = none := nAl.1 (by simpa using Hif)
  wp_if_destruct
  · -- Authenticate (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lAu ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nAu.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HAu
    have hk : dispatchKind rq = .authenticate := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthenticate : rq.authenticate = none := nAu.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthEnable (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lAE ≠ null := by simpa using Hif
    have hs : rq.authEnable = true := by
      cases h : rq.authEnable
      · exact absurd (nAE.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authEnable := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthEnable : rq.authEnable = false := nAE.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthDisable (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lAD ≠ null := by simpa using Hif
    have hs : rq.authDisable = true := by
      cases h : rq.authDisable
      · exact absurd (nAD.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authDisable := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthDisable : rq.authDisable = false := nAD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthStatus
    have hl : lAS ≠ null := by simpa using Hif
    have hs : rq.authStatus = true := by
      cases h : rq.authStatus
      · exact absurd (nAS.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authStatus := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthStatus : rq.authStatus = false := nAS.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserAdd (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUA ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUA.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUA
    have hk : dispatchKind rq = .authUserAdd := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthUserAdd : rq.authUserAdd = none := nUA.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserDelete (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUD ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUD.2 h))
    have hk : dispatchKind rq = .authUserDelete := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthUserDelete : rq.authUserDelete = none := nUD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserChangePassword (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUC ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUC.2 h))
    have hk : dispatchKind rq = .authUserChangePassword := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthUserChangePassword : rq.authUserChangePassword = none := nUC.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserGrantRole (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUGR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUGR.2 h))
    have hk : dispatchKind rq = .authUserGrantRole := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthUserGrantRole : rq.authUserGrantRole = none := nUGR.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserGet (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUG
    have hk : dispatchKind rq = .authUserGet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthUserGet : rq.authUserGet = none := nUG.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserRevokeRole (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lURR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nURR.2 h))
    have hk : dispatchKind rq = .authUserRevokeRole := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthUserRevokeRole : rq.authUserRevokeRole = none := nURR.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleAdd (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRA ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRA.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRA
    have hk : dispatchKind rq = .authRoleAdd := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthRoleAdd : rq.authRoleAdd = none := nRA.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleGrantPermission (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRGP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRGP.2 h))
    have hk : dispatchKind rq = .authRoleGrantPermission := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthRoleGrantPermission : rq.authRoleGrantPermission = none := nRGP.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleGet (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRG
    have hk : dispatchKind rq = .authRoleGet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthRoleGet : rq.authRoleGet = none := nRG.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleRevokePermission (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRRP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRRP.2 h))
    have hk : dispatchKind rq = .authRoleRevokePermission := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthRoleRevokePermission : rq.authRoleRevokePermission = none := nRRP.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleDelete (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRD ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRD.2 h))
    have hk : dispatchKind rq = .authRoleDelete := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthRoleDelete : rq.authRoleDelete = none := nRD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserList (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUL ≠ null := by simpa using Hif
    have hs : rq.authUserList = true := by
      cases h : rq.authUserList
      · exact absurd (nUL.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authUserList := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthUserList : rq.authUserList = false := nUL.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleList (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRL ≠ null := by simpa using Hif
    have hs : rq.authRoleList = true := by
      cases h : rq.authRoleList
      · exact absurd (nRL.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authRoleList := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, zAuthUserList, hs]
    exact absurd Hkk (by simp [apply.authKVKind, apply.isKVKind, hk])
  have zAuthRoleList : rq.authRoleList = false := nRL.1 (by simpa using Hif)
  -- `default`: `lg.Panic`: no field set, ruled out by the premise `dispatchOk`
  exfalso
  exact Hok.2.1 (by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, zAuthUserList, zAuthRoleList])
  -- after the join: `return ar` and the deferred metrics
  iintro Hj
  imod Hj with ⟨%resp, %err, %physc, %trace, %opS, a, r, ar, op, %Hop, #H0, #HeI, Hpost⟩
  -- (#81 F1) the reply lent to the warnings (`apply.warnLend_ans`), and back
  icases Hpost with ⟨Hqc, Hql, Hq1, Hq2, Hq3, Hq4, Hrv, %a', %c', %o, Hq5, Hq6, Hq7, Hq8, Hq9, Hq10, Hq11, Hq12,
    Hq13, Hq14, Hq15, Hq16, Hq17, Hdr⟩
  icases apply.warnLend_ans (T := T) hWL E rq log skip «$r0_ptr» o _
      (apply.warnKind_of_kv _ (apply.authKVKind_cases _ Hkk)) $$ [$H0 $Hrv $Hdr]
    with ⟨%Pw, HPw, #Hdw, Hbw⟩
  ihave #H0' := H0
  iStructNamed H0'
  dtail
  all_goals
    ihave ⟨Hrv, Hdr⟩ := Hbw $$ HPw
    iapply HΦ
    iframe HFS
    iframe Hqc Hql Hq1 Hq2 Hq3 Hq4 Hrv
    iexists a', c', o
    iframe


theorem apply.uberApplier.dispatch.wp_kvL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG)) :
    apply.uberApplier.dispatch.kvSpecL (GF := GF) (hG := hG) :=
  apply.uberApplier.dispatch.wp_proofKvLAt false hIs hASO hWER hWFR hWL

end proof

end EtcdGrove
end Perennial
