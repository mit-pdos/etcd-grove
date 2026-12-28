/-
The results of the server's apply package (`server/v3/etcdserver/apply`), restated at top level,
with the trust base of each printed in the build log (`#print axioms`). Each unit's results are
in a section of their own, in unit order (plan: `notes/decisions.md`, "The server's apply").

Unit 0 (translation and scaffolding) proved no function of the package; its `Link.lean` links
the trust-boundary axioms (`pbutil.MustUnmarshalMessage` per message type, semver, zap, the
txn package's loggers, prometheus, `context.WithValue`, the quota's constructor and `Cost`) and
imports the txn package's and mvcc's results the package calls (`Put`, `DeleteRange`, `Range`,
`Txn`; the KV's `Rev`, `Range` and `Compact` through mvcc's API, `shapes.law`).

(The mvcc merge, 2026-11-06) The chain's triples take and give the thread's token `threadTok`, and
the writing ones a floor `kvLogLb E.γs F` (strict M1): `chain_put`, `chain_deleteRange`,
`chain_txn` take both, `chain_range` and `chain_revoke` the token. (The reader tokens, 2026-11-06:
the token is `applyTok E`, `threadTok` with a reader token of the store, `mvccReaders E.γ 1`; R12,
2026-11-07: the reader token alone.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyAdminL

@[expose] public section

-- `#print axioms` prints the axioms by their full names: shortening each name to the
-- shortest unambiguous one in this environment took most of this module's build (25s of
-- 31s for the server's `txn/Results.lean`).
set_option pp.fullNames true

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode

/-! ## Unit 1: the layers (`backend.go`, `quota.go`, `capped.go`, `corrupt.go`, `auth.go`)

Every function of the five files but the backend's `Compaction` (out of the model) has a
`Spec`/`Proof` pair and a linked result (`Link.lean`); the constructors package each layer's
triples into `applierSpec E Ch c a` (`Chain.lean`), over the inner applier's. Restated here for the
chains the uber-applier builds (`alarmChain E.authOn ns cr`: `baseChain` is `alarmChain E.authOn false false`),
with the outcome relation `chainStep backendStep` computed in the txn package's terms:

* **A put** (`chain_put`): with a `CORRUPT` alarm `ErrCorrupt`; else with a `NOSPACE` alarm
  `ErrNoSpace`; else an auth error, or the backend's (`putModel`: the lease not found, or the
  ignore flag's key missing; else the one change `putChangeOf` committed, the client's put on
  `log`'s state: `txn.stateAfter_put`), after which the quota may answer `ErrNoSpace` (the put
  committed: `quotaAfter`).
* **A delete** (`chain_deleteRange`): the client's filter committed (`delChanges`), or the range
  read's error; no quota.
* **A range** (`chain_range`): `rangeResult` at `log`; nothing written.
* **A transaction** (`chain_txn`): `checkTxn`'s error, or the server's run `srvRunTxn`
  committed; with a `NOSPACE` alarm `ErrNoSpace` if it costs; the quota after it.
-/

/-- The quota's answer after the inner outcome `o'`: the same, or `ErrNoSpace` after a success
(the write committed). -/
def quotaAfter (o' o : Outcome) : Prop :=
  o = o' ∨ ∃ log', o' = .applied log' false ∧ o = .applied log' true

/-- **The backend's put** of `op` at the sole writer's log `log` (`txn.Put`, `put_soleWriter`):
the lease not found or the ignore flag's key missing (rejected, nothing written), or the one
change `putChangeOf` committed. -/
def putModel (op : OpFull) (log : mvcc.Log) (o : Outcome) : Prop :=
  (op.leaseID ≠ W64 0 ∧ o = .rejected .backend) ∨
  (txn.needsPrev op = true ∧ mvcc.findKey op.key (mvcc.stateAfter log) = none ∧
    o = .rejected .backend) ∨
  o = .applied (log ++ [[txn.putChangeOf op (mvcc.findKey op.key (mvcc.stateAfter log))]]) false

/-- **The backend's delete** (`txn.DeleteRange`, `deleteRange_soleWriter`): the client's filter
committed, or (with `PrevKv`) the range read's error. -/
def deleteModel (op : OpFull) (log : mvcc.Log) (o : Outcome) : Prop :=
  o = .applied (mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) op)) false ∨
  (op.base.prevKV = true ∧ o = .rejected .backend)

/-- **The backend's transaction** (`txn.Txn`, `txn_runTxn`): `checkTxn`'s error, or the server's
run `srvRunTxn` committed (nothing for a read-only request). -/
def txnModel (t : TxnModel) (log : mvcc.Log) (o : Outcome) : Prop :=
  o = .rejected .backend ∨
  (o = .applied (mvcc.commitLog log
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.1) false ∧
    (txn.txnReadonly t = true →
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.1 = []))

/-- A put through `alarmChain E.authOn ns cr`. -/
def alarmPut (ns cr : Bool) (op : OpFull) (log : mvcc.Log) (o : Outcome) : Prop :=
  if cr then o = .rejected .corrupt
  else if ns then o = .rejected .noSpace
  else o = .rejected .auth ∨ ∃ o', putModel op log o' ∧ quotaAfter o' o

/-- A delete through `alarmChain E.authOn ns cr`. -/
def alarmDelete (cr : Bool) (op : OpFull) (log : mvcc.Log) (o : Outcome) : Prop :=
  if cr then o = .rejected .corrupt
  else o = .rejected .auth ∨ deleteModel op log o

/-- A range through `alarmChain E.authOn ns cr`. -/
def alarmRange (cr : Bool) (log : mvcc.Log) (o : Outcome) : Prop :=
  if cr then o = .rejected .corrupt
  else o = .rejected .auth ∨ o = .applied log false

/-- A transaction through `alarmChain E.authOn ns cr`. -/
def alarmTxn (ns cr : Bool) (t : TxnModel) (log : mvcc.Log) (o : Outcome) : Prop :=
  if cr then o = .rejected .corrupt
  else (ns = true ∧ o = .rejected .noSpace) ∨ o = .rejected .auth ∨
    ∃ o', txnModel t log o' ∧ quotaAfter o' o

theorem chainStep_alarm_put (on ns cr : Bool) (rq : IRRModel) (op : OpFull) (log : mvcc.Log)
    (o : Outcome) (hk : dispatchKind rq = .put) (hp : rq.put = some op)
    (h : chainStep backendStep (alarmChain on ns cr) rq log o) : alarmPut ns cr op log o := by
  have hb : ∀ o', backendStep rq log o' → putModel op log o' := by
    intro o' h'
    unfold backendStep at h'
    rw [hk] at h'
    obtain ⟨op', hp', h'⟩ := h'
    rw [hp] at hp'; cases hp'
    rcases h' with h' | h' | ⟨-, h'⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  have hbase : chainStep backendStep (baseChain on) rq log o →
      o = .rejected .auth ∨ ∃ o', putModel op log o' ∧ quotaAfter o' o := by
    intro h
    simp only [baseChain, chainStep, authChecks, hk, _root_.true_or, ↓reduceIte] at h
    rcases h with ⟨-, h⟩ | h' | ⟨-, l, h', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨o, hb o h', Or.inl rfl⟩
    · exact Or.inr ⟨_, hb _ h', Or.inr ⟨l, rfl, h⟩⟩
  unfold alarmPut
  cases cr <;> cases ns <;>
    simp only [alarmChain, chainStep, corruptRejects, cappedRejects, hk, Bool.false_eq_true,
      ↓reduceIte] at h ⊢ <;> first | exact h | exact hbase h

theorem chainStep_alarm_delete (on ns cr : Bool) (rq : IRRModel) (op : OpFull) (log : mvcc.Log)
    (o : Outcome) (hk : dispatchKind rq = .deleteRange) (hp : rq.deleteRange = some op)
    (h : chainStep backendStep (alarmChain on ns cr) rq log o) : alarmDelete cr op log o := by
  have hb : backendStep rq log o → deleteModel op log o := by
    intro h'
    unfold backendStep at h'
    rw [hk] at h'
    obtain ⟨op', hp', h'⟩ := h'
    rw [hp] at hp'; cases hp'
    exact Or.inl h'
  have hbase : chainStep backendStep (baseChain on) rq log o →
      o = .rejected .auth ∨ deleteModel op log o := by
    intro h
    simp only [baseChain, chainStep, authChecks, quotaMay, quotaChecks, Bool.false_and, _root_.false_and, _root_.or_false, hk, _root_.true_or, ↓reduceIte,
      Bool.false_eq_true] at h
    rcases h with ⟨-, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (hb h)
  unfold alarmDelete
  cases cr <;> cases ns <;>
    simp only [alarmChain, chainStep, corruptRejects, cappedRejects, hk, Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq] at h ⊢ <;> first | exact h | exact hbase h

theorem chainStep_alarm_range (on ns cr : Bool) (rq : IRRModel) (log : mvcc.Log)
    (o : Outcome) (hk : dispatchKind rq = .range)
    (h : chainStep backendStep (alarmChain on ns cr) rq log o) : alarmRange cr log o := by
  have hbase : chainStep backendStep (baseChain on) rq log o →
      o = .rejected .auth ∨ o = .applied log false := by
    intro h
    simp only [baseChain, chainStep, authChecks, quotaMay, quotaChecks, Bool.false_and, _root_.false_and, _root_.or_false, hk, _root_.true_or, ↓reduceIte,
      Bool.false_eq_true, backendStep] at h
    rcases h with ⟨-, h⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  unfold alarmRange
  cases cr <;> cases ns <;>
    simp only [alarmChain, chainStep, corruptRejects, cappedRejects, hk, Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq] at h ⊢ <;> first | exact h | exact hbase h

theorem chainStep_alarm_txn (on ns cr : Bool) (rq : IRRModel) (t : TxnModel) (log : mvcc.Log)
    (o : Outcome) (hk : dispatchKind rq = .txn) (hp : rq.txn = some t)
    (h : chainStep backendStep (alarmChain on ns cr) rq log o) : alarmTxn ns cr t log o := by
  have hb : ∀ o', backendStep rq log o' → txnModel t log o' := by
    intro o' h'
    unfold backendStep at h'
    rw [hk] at h'
    obtain ⟨t', hp', h'⟩ := h'
    rw [hp] at hp'; cases hp'
    rcases h' with ⟨h', -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h1, h2⟩
  have hbase : chainStep backendStep (baseChain on) rq log o →
      o = .rejected .auth ∨ ∃ o', txnModel t log o' ∧ quotaAfter o' o := by
    intro h
    simp only [baseChain, chainStep, authChecks, hk, _root_.true_or, ↓reduceIte] at h
    rcases h with ⟨-, h⟩ | h' | ⟨-, l, h', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨o, hb o h', Or.inl rfl⟩
    · exact Or.inr ⟨_, hb _ h', Or.inr ⟨l, rfl, h⟩⟩
  unfold alarmTxn
  cases cr <;> cases ns <;>
    simp only [alarmChain, chainStep, corruptRejects, cappedRejects, hk, Bool.false_eq_true,
      ↓reduceIte, _root_.true_and, _root_.false_and, _root_.false_or] at h ⊢
  all_goals first
    | exact h
    | exact Or.inr (hbase h)
    | exact hbase h
    | (rcases h with h | h
       · exact Or.inl h
       · exact Or.inr (hbase h))

section triples
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **A put through the uber-applier's chain** (`alarmChain E.authOn ns cr`; `baseChain` at
`ns = cr = false`): the outcome `alarmPut` (the txn package's `putModel`), its answer, the log it
commits; an outcome that passed the auth layer has the request's class and its lease's (the keys
the lease held before the put writable by the principal, `reqLeaseClass`). (#102 item 6) `applyTokC` is
the apply thread's token and, in the mode `on`, its write token on the auth store, which the apply thread holds
(`auth.latestResC`) and gets back: with it the store is not closed, whose checks answer `ErrStopped`. -/
theorem chain_put (E : AEnv GF) {Ch : apply.KChan GF} (ns cr : Bool) (a : GoInterface) :
    applierSpec E Ch (alarmChain E.authOn ns cr) a ⊢
      ∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
      □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
          (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
        {{ apply.applyTokC E γc ∗ putPre E Ch (alarmChain E.authOn ns cr) (.ok ai) info r rq o log Pre Q Post ∗
            srvApi.kvLogLb E.γs F }}
          (App (Val #(methods ai.ty go!"Put" ai.v)) (Val #r))
        {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
            ∃ oc : Outcome, ⌜alarmPut ns cr o log oc⌝ ∗ putAnswerIs log o resp err oc ∗
              kvOwn E (oc.logAfter log) ∗ chainRes (alarmChain E.authOn ns cr) (.ok ai) info ∗
                (Post ∨ (Pre ∗ ⌜oc.logAfter log = log⌝)) ∗ traceRes trace ∗ apply.applyTokC E γc ∗
              (∀ _ : authPassed oc, reqClass E.authMode info rq ∗
                reqLeaseClass E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) rq) }}) := by
  iintro #Hs
  iunfold applierSpec at Hs
  icases Hs with ⟨%ai, %Ha, #Ht⟩
  iexists ai
  isplitr
  · ipureintro; exact Ha
  iunfold applierTriples at Ht
  icases Ht with ⟨#HPut, -⟩
  imodintro
  iintro %r %rq %o %log %F %Pre %Q %Post %info %γh
  imodintro
  iintro %Φ ⟨Htt, Hpre, #HF⟩ HΦ
  iunfold putPre at Hpre
  icases Hpre with ⟨%Hk, Hpre⟩
  iapply HPut $$ %r %rq %o %log %F %Pre %Q %Post %info %γh [Htt Hpre]
  · iframe Htt HF
    iunfold putPre
    iframe Hpre
    ipureintro; exact Hk
  inext
  iintro %resp %trace %err ⟨Hpost, Htr, Htt⟩
  iapply HΦ
  iunfold kvPostF at Hpost
  icases Hpost with ⟨%oc, %Hst0, HR⟩
  have Hst := Hst0.1
  iexists oc
  icases HR with ⟨H1, H2, H3, H4, #Hcls, #Hlc⟩
  ihave H2 := kvOwn_of_atP E _ _ $$ H2
  ihave H4 : iprop(Post ∨ (Pre ∗ ⌜oc.logAfter log = log⌝)) $$ [H4]
  · icases H4 with (HP | ⟨HP, %h⟩)
    · ileft; iexact HP
    · iright; iframe HP; ipureintro; exact h.1
  iframe H1 H2 H3 H4 Htr Htt
  isplitr
  · ipureintro
    exact chainStep_alarm_put E.authOn ns cr rq o log oc Hk.2.1 Hk.1 Hst
  iintro %hp
  isplitl
  · iapply (chainClass_alarm _ _ _ _ _ _ _ hp) $$ Hcls
  · iapply (chainLeaseClass_alarm _ _ _ _ _ _ _ _ hp) $$ Hlc
/-- **A delete through the uber-applier's chain** (`alarmChain E.authOn ns cr`; `baseChain` at
`ns = cr = false`): the outcome `alarmDelete` (the txn package's `deleteModel`), its answer, the log it
commits. (#102 item 6) `applyTokC` is
the apply thread's token and, in the mode `on`, its write token on the auth store, which the apply thread holds
(`auth.latestResC`) and gets back: with it the store is not closed, whose checks answer `ErrStopped`. -/
theorem chain_deleteRange (E : AEnv GF) {Ch : apply.KChan GF} (ns cr : Bool) (a : GoInterface) :
    applierSpec E Ch (alarmChain E.authOn ns cr) a ⊢
      ∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
      □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
          (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
        {{ apply.applyTokC E γc ∗ deletePre E Ch (alarmChain E.authOn ns cr) (.ok ai) info r rq o log Pre Q Post ∗
            srvApi.kvLogLb E.γs F }}
          (App (Val #(methods ai.ty go!"DeleteRange" ai.v)) (Val #r))
        {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
            ∃ oc : Outcome, ⌜alarmDelete cr o log oc⌝ ∗ deleteAnswerIs log o resp err oc ∗
              kvOwn E (oc.logAfter log) ∗ chainRes (alarmChain E.authOn ns cr) (.ok ai) info ∗
                (Post ∨ (Pre ∗ ⌜oc.logAfter log = log⌝)) ∗ traceRes trace ∗ apply.applyTokC E γc ∗
              (∀ _ : authPassed oc, reqClass E.authMode info rq) }}) := by
  iintro #Hs
  iunfold applierSpec at Hs
  icases Hs with ⟨%ai, %Ha, #Ht⟩
  iexists ai
  isplitr
  · ipureintro; exact Ha
  iunfold applierTriples at Ht
  icases Ht with ⟨-, #HDel, -⟩
  imodintro
  iintro %r %rq %o %log %F %Pre %Q %Post %info %γh
  imodintro
  iintro %Φ ⟨Htt, Hpre, #HF⟩ HΦ
  iunfold deletePre at Hpre
  icases Hpre with ⟨%Hk, Hpre⟩
  iapply HDel $$ %r %rq %o %log %F %Pre %Q %Post %info %γh [Htt Hpre]
  · iframe Htt HF
    iunfold deletePre
    iframe Hpre
    ipureintro; exact Hk
  inext
  iintro %resp %trace %err ⟨Hpost, Htr, Htt⟩
  iapply HΦ
  iunfold kvPostF at Hpost
  icases Hpost with ⟨%oc, %Hst0, HR⟩
  have Hst := Hst0.1
  iexists oc
  icases HR with ⟨H1, H2, H3, H4, #Hcls, -⟩
  ihave H2 := kvOwn_of_atP E _ _ $$ H2
  ihave H4 : iprop(Post ∨ (Pre ∗ ⌜oc.logAfter log = log⌝)) $$ [H4]
  · icases H4 with (HP | ⟨HP, %h⟩)
    · ileft; iexact HP
    · iright; iframe HP; ipureintro; exact h.1
  iframe H1 H2 H3 H4 Htr Htt
  isplitr
  · ipureintro
    exact chainStep_alarm_delete E.authOn ns cr rq o log oc Hk.2.1 Hk.1 Hst
  iintro %hp
  iapply (chainClass_alarm _ _ _ _ _ _ _ hp) $$ Hcls
/-- **A range through the uber-applier's chain**: the outcome `alarmRange` (`rangeResult` at
`log` unless rejected), its answer; the log as it is. (#102 item 6) `applyTokC` is
the apply thread's token and, in the mode `on`, its write token on the auth store, which the apply thread holds
(`auth.latestResC`) and gets back: with it the store is not closed, whose checks answer `ErrStopped`. -/
theorem chain_range (E : AEnv GF) {Ch : apply.KChan GF} (ns cr : Bool) (a : GoInterface) :
    applierSpec E Ch (alarmChain E.authOn ns cr) a ⊢
      ∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
      □ (∀ (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log)
          (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
        {{ apply.applyTokC E γc ∗ rangePre E (alarmChain E.authOn ns cr) (.ok ai) info r rq o log }}
          (App (Val #(methods ai.ty go!"Range" ai.v)) (Val #r))
        {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
            ∃ oc : Outcome, ⌜alarmRange cr log oc⌝ ∗ rangeOutcomeIs log o resp err oc ∗
              kvOwn E (oc.logAfter log) ∗ chainRes (alarmChain E.authOn ns cr) (.ok ai) info ∗ traceRes trace ∗ apply.applyTokC E γc ∗
              (∀ _ : authPassed oc, reqClass E.authMode info rq) }}) := by
  iintro #Hs
  iunfold applierSpec at Hs
  icases Hs with ⟨%ai, %Ha, #Ht⟩
  iexists ai
  isplitr
  · ipureintro; exact Ha
  iunfold applierTriples at Ht
  icases Ht with ⟨-, -, #HRange, -⟩
  imodintro
  iintro %r %rq %o %log %info %γh
  imodintro
  iintro %Φ ⟨Htt, Hpre⟩ HΦ
  iunfold rangePre at Hpre
  icases Hpre with ⟨%Hk, #Hr, Hm⟩
  iapply HRange $$ %r %rq %o %log %info %γh [Htt Hm]
  · iframe Htt
    iunfold rangePre
    iframe Hm Hr
    ipureintro; exact Hk
  inext
  iintro %resp %trace %err ⟨Hpost, Htr, Htt⟩
  iapply HΦ
  iunfold rangePost at Hpost
  icases Hpost with ⟨%oc, %Hst, HR⟩
  iexists oc
  icases HR with ⟨H1, H2, H3, #Hcls⟩
  iframe H1 H2 H3 Htr Htt
  isplitr
  · ipureintro
    exact chainStep_alarm_range E.authOn ns cr rq log oc Hk.2.1 Hst
  iintro %hp
  iapply (chainClass_alarm _ _ _ _ _ _ _ hp) $$ Hcls

/-- **A transaction through the uber-applier's chain**: the outcome `alarmTxn` (the txn
package's `txnModel`: `checkTxn`'s error or the server's run `srvRunTxn`), its answer, the log it
commits; an outcome that passed the auth layer has the request's class and its puts' leases'
(`reqLeaseClass`, at the item map before the transaction). (#102 item 6) `applyTokC` is
the apply thread's token and, in the mode `on`, its write token on the auth store, which the apply thread holds
(`auth.latestResC`) and gets back: with it the store is not closed, whose checks answer `ErrStopped`. -/
theorem chain_txn (E : AEnv GF) {Ch : apply.KChan GF} (ns cr : Bool) (a : GoInterface) :
    applierSpec E Ch (alarmChain E.authOn ns cr) a ⊢
      ∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
      □ (∀ (r : Loc) (skip : Bool) (rq : IRRModel) (t : TxnModel) (log F : mvcc.Log)
          (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
        {{ apply.applyTokC E γc ∗ txnPre E Ch (alarmChain E.authOn ns cr) (.ok ai) info r rq t log Pre Q Post ∗
            srvApi.kvLogLb E.γs F }}
          (App (App (Val #(methods ai.ty go!"Txn" ai.v)) (Val #r)) (Val #skip))
        {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
            ∃ oc : Outcome, ⌜alarmTxn ns cr t log oc⌝ ∗ txnAnswerIs log t skip resp err oc ∗
              kvOwn E (oc.logAfter log) ∗ chainRes (alarmChain E.authOn ns cr) (.ok ai) info ∗
                (Post ∨ (Pre ∗ ⌜oc.logAfter log = log⌝)) ∗ traceRes trace ∗ apply.applyTokC E γc ∗
              (∀ _ : authPassed oc, reqClass E.authMode info rq ∗
                reqLeaseClass E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) rq) }}) := by
  iintro #Hs
  iunfold applierSpec at Hs
  icases Hs with ⟨%ai, %Ha, #Ht⟩
  iexists ai
  isplitr
  · ipureintro; exact Ha
  iunfold applierTriples at Ht
  icases Ht with ⟨-, -, -, #HTxn, -⟩
  imodintro
  iintro %r %skip %rq %t %log %F %Pre %Q %Post %info %γh
  imodintro
  iintro %Φ ⟨Htt, Hpre, #HF⟩ HΦ
  iunfold txnPre at Hpre
  icases Hpre with ⟨%Hk, Hpre⟩
  iapply HTxn $$ %r %skip %rq %t %log %F %Pre %Q %Post %info %γh [Htt Hpre]
  · iframe Htt HF
    iunfold txnPre
    iframe Hpre
    ipureintro; exact Hk
  inext
  iintro %resp %trace %err ⟨Hpost, Htr, Htt⟩
  iapply HΦ
  iunfold kvPostF at Hpost
  icases Hpost with ⟨%oc, %Hst0, HR⟩
  have Hst := Hst0.1
  iexists oc
  icases HR with ⟨H1, H2, H3, H4, #Hcls, #Hlc⟩
  ihave H2 := kvOwn_of_atP E _ _ $$ H2
  ihave H4 : iprop(Post ∨ (Pre ∗ ⌜oc.logAfter log = log⌝)) $$ [H4]
  · icases H4 with (HP | ⟨HP, %h⟩)
    · ileft; iexact HP
    · iright; iframe HP; ipureintro; exact h.1
  iframe H1 H2 H3 H4 Htr Htt
  isplitr
  · ipureintro
    exact chainStep_alarm_txn E.authOn ns cr rq t log oc Hk.2.1 Hk.1 Hst
  iintro %hp
  isplitl
  · iapply (chainClass_alarm _ _ _ _ _ _ _ hp) $$ Hcls
  · iapply (chainLeaseClass_alarm _ _ _ _ _ _ _ _ hp) $$ Hlc

/-- **A revocation through the uber-applier's chain** (the lease-revoke plan, D5): an outcome of the
chain over the backend (corrupt, the auth layer's rejection, or the backend's: the lease's keys'
deletions committed, `revokeLog`), its answer, the log it commits, the rest after it
(`revokeResAfter`); an outcome that passed the auth layer has the request's class and its lease's
(`reqLeaseClass`'s `.leaseRevoke` case, `leaseKeysClass`: in the mode `on`, the principal an admin
or allowed to write every key the item map put on the lease before the revocation, the keys it
deletes). (#102 item 6) `applyTokC` is
the apply thread's token and, in the mode `on`, its write token on the auth store, which the apply thread holds
(`auth.latestResC`) and gets back: with it the store is not closed, whose checks answer `ErrStopped`. -/
theorem chain_revoke (E : AEnv GF) {Ch : apply.KChan GF} (ns cr : Bool) (a : GoInterface) :
    applierSpec E Ch (alarmChain E.authOn ns cr) a ⊢
      ∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
      □ (∀ (r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log) (T : List w64) (rs : RestM)
          (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
        {{ apply.applyTokC E γc ∗ revokePre E Ch (alarmChain E.authOn ns cr) (.ok ai) info r rq id log T rs Pre Q
            Post }}
          (App (Val #(methods ai.ty go!"LeaseRevoke" ai.v)) (Val #r))
        {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
            ∃ oc : Outcome, ⌜chainStep backendStep (alarmChain E.authOn ns cr) rq log oc⌝ ∗
              revokeOutcomeIs resp err oc ∗ kvOwn E (oc.logAfter log) ∗
              chainRes (alarmChain E.authOn ns cr) (.ok ai) info ∗
              (Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ revokeNoEff rq T rs oc⌝)) ∗
              revokeResAfter E rq T rs resp err oc ∗ apply.applyTokC E γc ∗
              (∀ _ : authPassed oc, reqClass E.authMode info rq ∗
                reqLeaseClass E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) rq) }}) := by
  iintro #Hs
  iunfold applierSpec at Hs
  icases Hs with ⟨%ai, %Ha, #Ht⟩
  iexists ai
  isplitr
  · ipureintro; exact Ha
  iunfold applierTriples at Ht
  icases Ht with ⟨-, -, -, -, #HRev, -⟩
  imodintro
  iintro %r %rq %id %log %T %rs %Pre %Q %Post %info %γh
  imodintro
  iintro %Φ Hpre HΦ
  iapply HRev $$ %r %rq %id %log %T %rs %Pre %Q %Post %info %γh [Hpre]
  · iexact Hpre
  inext
  iintro %resp %err ⟨Hpost, Htt⟩
  iapply HΦ
  iunfold kvPost at Hpost
  icases Hpost with ⟨%oc, %Hst, ⟨H1, Hra⟩, H2, H3, H4, #Hcls, #Hlc⟩
  iexists oc
  iframe H1 H2 H3 H4 Hra Htt
  isplitr
  · ipureintro; exact Hst
  iintro %hp
  isplitl
  · iapply (chainClass_alarm _ _ _ _ _ _ _ hp) $$ Hcls
  · iapply (chainLeaseClass_alarm _ _ _ _ _ _ _ _ hp) $$ Hlc

end triples

#print axioms Perennial.EtcdGrove.apply.chain_put
#print axioms Perennial.EtcdGrove.apply.chain_deleteRange
#print axioms Perennial.EtcdGrove.apply.chain_range
#print axioms Perennial.EtcdGrove.apply.chain_txn
#print axioms Perennial.EtcdGrove.apply.wp_newApplierV3Backend
#print axioms Perennial.EtcdGrove.apply.wp_newQuotaApplierV3
#print axioms Perennial.EtcdGrove.apply.wp_newApplierV3Capped
#print axioms Perennial.EtcdGrove.apply.wp_newApplierV3Corrupt
#print axioms Perennial.EtcdGrove.apply.wp_newAuthApplierV3

/-! ## Unit 2: the uber-applier and `Apply` (`uber_applier.go`, `apply.go`)

Every function of the two files has a `Spec`/`Proof` pair and a linked result: `NewUberApplier`
(`uberIs`, and the chain the alarms ask for, `alarmChain E.authOn ns cr`), `newApplierV3` (`baseChain`),
`restoreAlarms`, `uberApplier.Apply`, `dispatch`, `uberApplier.Alarm`, `noSideEffect` and
`apply.Apply` (`wp_Apply : apply.Apply.spec`): the server's contract (one critical section of the
batch lock after the hook, or none; nothing without `v3`) with the KV: the apply thread's
`applyKV E Ch ua x` goes to `x'` by `applyStep rq v3 x x' out` (`InvUber.lean`). What that relation
says, at the chains the uber-applier builds:

* **A KV entry** (`apply_kv`): skipped (a range no one waits for) or rejected by the admin check,
  the state as it is; or dispatched, its outcome the chain's (`alarmPut`, `alarmDelete`,
  `alarmRange`, `alarmTxn`: the txn package's `putModel`, `deleteModel`, `txnModel`, or a
  rejection), the log the outcome commits, the chain as it was.
* **A read** (`apply_readonly_no_write`): a range, or a read-only transaction, leaves the log.
* **A rejection** (`apply_rejected_no_write`): rejected by the admin check or by a layer
  (corrupt, capped, auth, the backend's checks), the log as it is.
* **Without `v3`** (`apply_no_v3_no_write`): the state as it is (a replayed entry).
-/

/-- A chain whose backend leaves the log leaves it (the quota's `ErrNoSpace` reports after the
backend's write, it does not write). -/
theorem chainStep_log_same (B : IRRModel → mvcc.Log → Outcome → Prop) (rq : IRRModel)
    (log : mvcc.Log) (hB : ∀ o, B rq log o → o.logAfter log = log) :
    ∀ (c : Chain) (o : Outcome), chainStep B c rq log o → o.logAfter log = log := by
  intro c
  induction c with
  | backend => intro o h; exact hB o h
  | auth _ c ih =>
    intro o h
    simp only [chainStep] at h
    split at h
    · rcases h with ⟨-, rfl⟩ | h
      · rfl
      · exact ih o h
    · exact ih o h
  | quota c ih =>
    intro o h
    rcases h with h | ⟨-, l, h, rfl⟩
    · exact ih o h
    · exact ih (.applied l false) h
  | capped c ih =>
    intro o h
    simp only [chainStep] at h
    split at h
    · subst h; rfl
    · split at h
      · rcases h with rfl | h
        · rfl
        · exact ih o h
      · exact ih o h
  | corrupt c ih =>
    intro o h
    simp only [chainStep] at h
    split at h
    · subst h; rfl
    · exact ih o h

theorem dispatchKind_put (rq : IRRModel) (h : dispatchKind rq = .put) : rq.put.isSome = true := by
  simp only [dispatchKind, ite_eq_iff', reduceCtorEq, and_false, false_or, or_false] at h
  exact h.2.2.2.2.2.1

theorem dispatchKind_deleteRange (rq : IRRModel) (h : dispatchKind rq = .deleteRange) :
    rq.deleteRange.isSome = true := by
  simp only [dispatchKind, ite_eq_iff', reduceCtorEq, and_false, false_or, or_false] at h
  exact h.2.2.2.2.2.2.1

theorem dispatchKind_txn (rq : IRRModel) (h : dispatchKind rq = .txn) : rq.txn.isSome = true := by
  simp only [dispatchKind, ite_eq_iff', reduceCtorEq, and_false, false_or, or_false] at h
  exact h.2.2.2.2.2.2.2.1

/-- **A KV entry through `apply.Apply`** (with `v3`, the uber-applier at `alarmChain E.authOn ns cr`):
skipped or rejected by the admin check (the state as it is), or dispatched: the outcome of the
chain in the txn package's terms, the log it commits, the chain as it was. -/
theorem apply_kv (rq : IRRModel) (x x' : ApplyKV) (out : ApplyOut) (on ns cr : Bool)
    (hc : x.chain = alarmChain on ns cr) (hk : isKVKind (dispatchKind rq) = true)
    (h : applyStep rq true x x' out) :
    ((out = .skipped ∨ out = .rejected) ∧ x' = x) ∨
    ∃ o sk, out = .dispatched o sk ∧ x'.log = o.logAfter x.log ∧ x'.chain = x.chain ∧
      ((∃ op, rq.put = some op ∧ dispatchKind rq = .put ∧ alarmPut ns cr op x.log o) ∨
       (∃ op, rq.deleteRange = some op ∧ dispatchKind rq = .deleteRange ∧
          alarmDelete cr op x.log o) ∨
       (dispatchKind rq = .range ∧ alarmRange cr x.log o) ∨
       (∃ t, rq.txn = some t ∧ dispatchKind rq = .txn ∧ alarmTxn ns cr t x.log o)) := by
  cases out with
  | skipped => exact Or.inl ⟨Or.inl rfl, h.2⟩
  | rejected => exact Or.inl ⟨Or.inr rfl, h.2⟩
  | dispatched o sk =>
    obtain ⟨-, hd, hl, hch⟩ := h
    have hpre : preV3Kind (dispatchKind rq) = false := by
      revert hk; cases dispatchKind rq <;> simp [isKVKind, preV3Kind]
    have hst : storeKind (dispatchKind rq) = true := by
      revert hk; cases dispatchKind rq <;> simp [isKVKind, storeKind]
    have hcs : chainStep backendStep x.chain rq x.log o := by
      simpa [dispatchStep, hpre, hst] using hd
    have hch' : x'.chain = x.chain := by
      rcases hch with h | ⟨-, hal, -⟩
      · exact h
      · rw [hal] at hk; simp [isKVKind] at hk
    rw [hc] at hcs
    refine Or.inr ⟨o, sk, rfl, hl, hch', ?_⟩
    cases hdk : dispatchKind rq <;> rw [hdk] at hk <;> simp [isKVKind] at hk
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, chainStep_alarm_range on ns cr rq x.log o hdk hcs⟩))
    · obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp (dispatchKind_put rq hdk)
      exact Or.inl ⟨op, hop, rfl, chainStep_alarm_put on ns cr rq op x.log o hdk hop hcs⟩
    · obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp (dispatchKind_deleteRange rq hdk)
      exact Or.inr (Or.inl ⟨op, hop, rfl, chainStep_alarm_delete on ns cr rq op x.log o hdk hop hcs⟩)
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (dispatchKind_txn rq hdk)
      exact Or.inr (Or.inr (Or.inr ⟨t, ht, rfl, chainStep_alarm_txn on ns cr rq t x.log o hdk ht hcs⟩))

/-- **A read writes nothing**: a range, or a read-only transaction, through `apply.Apply` leaves
the log. -/
theorem apply_readonly_no_write (rq : IRRModel) (v3 : Bool) (x x' : ApplyKV) (out : ApplyOut)
    (hk : dispatchKind rq = .range ∨
      (dispatchKind rq = .txn ∧ ∃ t, rq.txn = some t ∧ txn.txnReadonly t = true))
    (h : applyStep rq v3 x x' out) : x'.log = x.log := by
  cases out with
  | skipped => rw [h.2]
  | rejected => rw [h.2]
  | dispatched o sk =>
    obtain ⟨-, hd, hl, -⟩ := h
    rw [hl]
    have hB : ∀ o', backendStep rq x.log o' → o'.logAfter x.log = x.log := by
      intro o' hb
      unfold backendStep at hb
      rcases hk with hk | ⟨hk, t, ht, hro⟩
      · rw [hk] at hb; subst hb; rfl
      · rw [hk] at hb
        obtain ⟨t', ht', hb⟩ := hb
        rw [ht] at ht'; cases ht'
        rcases hb with ⟨rfl, -⟩ | ⟨rfl, hnil, -⟩
        · rfl
        · simp only [Outcome.logAfter, mvcc.commitLog]; rw [if_pos (hnil hro)]
    unfold dispatchStep at hd
    split at hd
    · subst hd; rfl
    · split at hd
      · exact chainStep_log_same backendStep rq x.log hB x.chain o hd
      · exact hd

/-- **A rejection writes nothing**: rejected by the admin check, or dispatched to a rejection
(a layer's or the backend's checks), the log as it is. -/
theorem apply_rejected_no_write (rq : IRRModel) (v3 : Bool) (x x' : ApplyKV) (out : ApplyOut)
    (hr : out = .rejected ∨ ∃ k sk, out = .dispatched (.rejected k) sk)
    (h : applyStep rq v3 x x' out) : x'.log = x.log := by
  rcases hr with rfl | ⟨k, sk, rfl⟩
  · rw [h.2]
  · rw [h.2.2.1]; rfl

#print axioms Perennial.EtcdGrove.apply.wp_Apply
#print axioms Perennial.EtcdGrove.apply.wp_NewUberApplier
#print axioms Perennial.EtcdGrove.apply.uberApplier.wp_dispatch
#print axioms Perennial.EtcdGrove.apply.apply_kv
#print axioms Perennial.EtcdGrove.apply.apply_readonly_no_write
#print axioms Perennial.EtcdGrove.apply.apply_rejected_no_write
#print axioms Perennial.EtcdGrove.apply.apply_no_v3_no_write

/-! ## Why the apply layer refused (auth-guard-completeness G4, 2026-11-14)

The apply thread's checks are exact at the latest state of the admin side's history `hs`
(`authOutL`, `adminRejL`: the auth plan's E2s, E3c). Restated in the reason form the guards' specs
use (`notes/auth-guard-scope.md`, §2.5): a refusal names a refusing state, here the latest one, so
no lower bound is needed. -/

/-- **An admin request refused at apply names why** (`authApplierV3.Apply`'s `needAdminPermission`
check, `apply_apply_admin_latest`'s `adminRejL`): at the latest state auth is enabled and the
request's principal is unnamed, absent, or not root (`auth.adminRefused`, the guards' admin
reason, at that state for both reads). -/
theorem admin_rejected_why [GooseExts] (M : auth.AuthMode) (hs : List auth.AuthState) (rq : IRRModel)
    (h : adminRejL M hs rq) :
    latestOk M hs (fun stl => auth.adminRefused stl stl (some (auth.authInfoM (principalOf rq)))) := by
  refine latestOk_mono M hs _ _ (fun stl hn => ?_) h
  unfold auth.adminOk at hn
  unfold auth.adminRefused
  refine ⟨?_, fun a u ha hu hsu hr => hn (Or.inr ⟨a, u, ha, hu, hsu, hr⟩)⟩
  cases he : stl.enabled
  · exact absurd (Or.inl he) hn
  · rfl

/-- **A KV request refused by the auth layer at apply names why** (`authOutL`, the auth applier's
KV methods at the latest state, `apply_put_latest` and its siblings): with an inner chain that never
answers the auth layer's rejection (`hc`; the quota applier over the backend's,
`kv_rejected_why_quota`), a `.rejected .auth` outcome has one of the checked permissions refused at
the latest state (`refusedL`). -/
theorem kv_rejected_why [GooseExts] (M : auth.AuthMode) (hs : List auth.AuthState) (ai : auth.AuthInfoM)
    (c : Chain) (rq : IRRModel) (log : mvcc.Log) (perms : List Perm3)
    (hc : ¬ chainStep backendStep c rq log (.rejected .auth))
    (h : authOutL M hs ai c rq log perms (.rejected .auth)) : refusedL M hs ai perms := by
  rcases h with ⟨-, hr⟩ | ⟨hch, -⟩
  · exact hr
  · exact absurd hch hc

theorem kv_rejected_why_quota [GooseExts] (M : auth.AuthMode) (hs : List auth.AuthState) (ai : auth.AuthInfoM)
    (rq : IRRModel) (log : mvcc.Log) (perms : List Perm3)
    (h : authOutL M hs ai (.quota .backend) rq log perms (.rejected .auth)) : refusedL M hs ai perms := by
  refine kv_rejected_why M hs ai _ rq log perms ?_ h
  intro hs'
  rcases hs' with hs' | ⟨-, l, -, hs'⟩
  · simp only [chainStep, backendStep] at hs'
    split at hs' <;> simp_all
  · cases hs'

#print axioms Perennial.EtcdGrove.apply.admin_rejected_why
#print axioms Perennial.EtcdGrove.apply.kv_rejected_why
#print axioms Perennial.EtcdGrove.apply.kv_rejected_why_quota

/-! ## Unit 0: the trust boundary and the callees linked elsewhere -/

#print axioms Perennial.EtcdGrove.apply.pbutil.wp_MustUnmarshalMessageIRR
#print axioms Perennial.EtcdGrove.apply.semver.wp_MustParse
#print axioms Perennial.EtcdGrove.txn.wp_Txn

end apply
end EtcdGrove
end Perennial
