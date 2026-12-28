/-
**What an answered `ErrNoSpace` says** (#89 piece F, 2026-12-24): the outcome it stands for is one the space limit
caused, of a request that costs space (`quotaMay`: a put, a grant, or a transaction with a put). What the KV handlers
provide of their error arms (`EtcdServer.{Put,DeleteRange,Txn,Compact}.spec`: `appliedErr` or `propFailIs`,
`cmpErrIs`), so that a client can read `etcdserver: mvcc: database space exceeded` (`togRPCError`'s of `ErrNoSpace`) as
such an outcome, and need not expect it of a delete, a compaction or a transaction without a put.

Every other error of these arms is another variable or type: `errors.New` errors are told apart by the message in their
cell (`errVarCell`), as `PutWhy.lean` does for the auth package's; the backend's four (`applyErrVars`) by `errVarApart`.
A range is not proposed (`v3_server.go`, `Range`), so it has no such arm.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.NoSpaceKind
public import Proof.go_etcd_io.raft.v3.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `err` is the value of `etcdserver/errors`' `ErrNoSpace`. -/
abbrev noSpaceErr (err : GoInterface) : IProp GF :=
  txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace err

theorem noSpaceErr_ne_nil (err : GoInterface) : noSpaceErr (GF := GF) err ⊢ ⌜err ≠ GoInterface.nil⌝ := by
  iintro H
  iunfold noSpaceErr, txn.errVarIs at H
  icases H with ⟨%e, -, %h⟩
  ipureintro; rw [h]; nofun

/-- `ErrNoSpace`'s cell. -/
theorem noSpaceErr_cell (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢ noSpaceErr err -∗
      ∃ x : Loc, ⌜err = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x⌝ ∗
        EtcdGrove.errStrCell x go!"etcdserver: no space" := by
  iintro #Pe #Hx
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  ihave #CX := EtcdGrove.errVarCells_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace)
    (m := go!"etcdserver: no space")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
  iunfold noSpaceErr, txn.errVarIs at Hx
  icases Hx with ⟨%e, #He, %Hee⟩
  iunfold EtcdGrove.errVarCell at CX
  icases CX with ⟨%x, #Hy, #Hc⟩
  icombine He Hy gives %Heq
  iexists x
  iframe Hc
  ipureintro
  rw [Hee]; exact Heq

/-- **Another `errors.New` variable is not `ErrNoSpace`**, by the messages. -/
theorem errVarCell_noSpaceErr (X m : GoString) (err : GoInterface) (hm : m ≠ go!"etcdserver: no space") :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      EtcdGrove.errVarCell X m -∗ globalAddr X ↦□ err -∗ noSpaceErr err -∗ False := by
  iintro #Pe #HcX #HX #Hn
  ihave ⟨%x, %Hx, #Hcell⟩ := noSpaceErr_cell err $$ Pe Hn
  iunfold EtcdGrove.errVarCell at HcX
  icases HcX with ⟨%y, #Hy, #Hcy⟩
  icombine HX Hy gives %Heq
  rw [Hx] at Heq
  injection Heq with Heq
  injection Heq with _ Hv
  have hxy : x = y := go.intoVal_inj (V := Loc) Hv
  subst hxy
  iunfold EtcdGrove.errStrCell at Hcell Hcy
  icombine Hcell Hcy gives %Hmm
  exact absurd Hmm.symm hm

/-- Another variable of `etcdserver/errors` is not `ErrNoSpace`. -/
theorem errorsVar_noSpaceErr (X m : GoString)
    (hX : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs) (hm : m ≠ go!"etcdserver: no space")
    (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      txn.errVarIs X err -∗ noSpaceErr err -∗ False := by
  iintro #Pe #Hx #Hn
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  ihave #CX := EtcdGrove.errVarCells_mem hX $$ Hcells
  iunfold txn.errVarIs at Hx
  icases Hx with ⟨%e, #He, %Hee⟩
  subst Hee
  iapply errVarCell_noSpaceErr X m _ hm $$ Pe CX He Hn

/-- A variable known apart from `ErrNoSpace` (`applyErrVars`) is not it. -/
theorem errVarApart_noSpaceErr (g : GoString) (err : GoInterface) :
    errVarApart (GF := GF) go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace g ⊢
      txn.errVarIs g err -∗ noSpaceErr err -∗ False := by
  unfold errVarApart noSpaceErr txn.errVarIs
  iintro ⟨%e1, %e2, #H1, #H2, %hne⟩ ⟨%e, #He, %h⟩ ⟨%e', #He', %h'⟩
  icombine H2 He gives %h1
  icombine H1 He' gives %h2
  cases h1; cases h2
  rw [h] at h'; cases h'
  exact absurd rfl hne

/-- The auth package's errors are not `ErrNoSpace`. -/
theorem authErrVarIs_noSpaceErr (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      authErrVarIs err -∗ noSpaceErr err -∗ False := by
  iintro #Pa #Pe #Ha #Hn
  ihave #Ha := authErrVarAnyIs_of_authErrVarIs err $$ Ha
  iapply errorsVar_authErrVarAnyIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace go!"etcdserver: no space"
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pa Pe Hn Ha

/-- **A proposal's own failure is not `ErrNoSpace`** (`v3_server.go`, `processInternalRaftRequestOnce`): the request did
not reach the appliers, or its answer did not come back in time. -/
theorem propFailIs_noSpaceErr (M : auth.AuthMode) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      propFailIs M err -∗ noSpaceErr err -∗ False := by
  iintro #Pr #Pa #Pe #H #Hn
  iunfold propFailIs at H
  icases H with (#H | ⟨#H, -, -⟩ | #H | #H | #H | #H | #H)
  · iapply errorsVar_noSpaceErr _ go!"etcdserver: too many requests"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn
  · iapply authErrVarIs_noSpaceErr err $$ Pa Pe H Hn
  · iunfold marshalErrIs at H
    icases H with ⟨-, -, %Hm, -⟩
    ihave ⟨%x, %Hx, -⟩ := noSpaceErr_cell err $$ Pe Hn
    exfalso
    subst Hx
    rcases Hm with h | ⟨t, l, h, ht⟩
    · injection h with h; injection h with h
      unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty at h; cases h
    · injection h with h; injection h with h
      injection h with h; exact ht h.symm
  · iapply errorsVar_noSpaceErr _ go!"etcdserver: request is too large"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn
  · -- raft's `Propose`
    ihave #Hrinit := go_etcd_io.raft.v3.isInitialized_access $$ Pr
    unfold go_etcd_io.raft.v3.isInitialized
    icases Hrinit with ⟨%e1, %e2, %e3, %e4, %e5, %_, %_, %_, %_, %_, #Hrinit⟩
    iNamed Hrinit
    iunfold raftPropErrIs at H
    icases H with (%Hnil | #Hs | #Hd | #Hc)
    · ihave %h := noSpaceErr_ne_nil err $$ Hn
      exact absurd Hnil h
    · iapply errVarCell_noSpaceErr _ _ err (by decide) $$ Pe ErrStoppedCell Hs Hn
    · iapply errVarCell_noSpaceErr _ _ err (by decide) $$ Pe ErrPropDroppedCell Hd Hn
    · ihave ⟨%x, %Hx, #Hcell⟩ := noSpaceErr_cell err $$ Pe Hn
      iunfold context.isCtxErr at Hc
      icases Hc with (⟨-, %y, %hy, #Hs⟩ | ⟨-, %hv⟩)
      · rw [Hx] at hy
        injection hy with hy
        injection hy with _ Hv
        have hxy : x = y := go.intoVal_inj (V := Loc) Hv
        subst hxy
        iunfold EtcdGrove.errStrCell at Hcell
        icombine Hcell Hs gives %Hmm
        exact absurd Hmm (by decide)
      · rw [Hx] at hv
        injection hv with hv
        injection hv with hty
        simp [context.deadlineExceededError.ty] at hty
  · iunfold ctxPropErrIs at H
    icases H with (#H | #H | #H | #H)
    · iapply errorsVar_noSpaceErr _ go!"etcdserver: request cancelled"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn
    · iapply errorsVar_noSpaceErr _ go!"etcdserver: request timed out"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn
    · iapply errorsVar_noSpaceErr _ go!"etcdserver: request timed out, possibly due to previous leader failure"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn
    · iapply errorsVar_noSpaceErr _ go!"etcdserver: request timed out, possibly due to connection lost"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn
  · iapply errorsVar_noSpaceErr _ go!"etcdserver: server stopped"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **A compaction is never answered `ErrNoSpace`** (`Compact`'s error arm). -/
theorem cmpErrIs_noSpaceErr (M : auth.AuthMode) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply -∗
      cmpErrIs M err -∗ noSpaceErr err -∗ False := by
  iintro #Pr #Pa #Pe #Pap #H #Hn
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pap
  icases Hai with ⟨-, -, #Hev⟩
  icases Hev with ⟨-, -, -, -, -, -, #AK, #AL, #AF, #AC, -⟩
  iunfold cmpErrIs at H
  icases H with (#H | #H | #H | #H)
  · iapply propFailIs_noSpaceErr M err $$ Pr Pa Pe H Hn
  · iapply errVarApart_noSpaceErr _ err $$ AC H Hn
  · iapply errVarApart_noSpaceErr _ err $$ AF H Hn
  · iapply errorsVar_noSpaceErr _ go!"etcdserver: corrupt cluster"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn

/-- A rejection whose error is `ErrNoSpace`'s is the capped applier's. -/
theorem rejErrIs_noSpaceErr (bk : GoInterface → IProp GF) (k : apply.RejectKind) (err : GoInterface)
    (hnp : k ≠ .notPrimary) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      □ (bk err -∗ False) -∗ apply.rejErrIs bk k err -∗ noSpaceErr err -∗ ⌜k = .noSpace⌝ := by
  iintro #Pa #Pe #Hbk H #Hn
  cases k <;> simp only [apply.rejErrIs]
  · iexfalso
    iapply errorsVar_noSpaceErr _ go!"etcdserver: corrupt cluster"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) err $$ Pe H Hn
  · ipureintro; trivial
  · iexfalso
    icases H with ⟨-, #H⟩
    iunfold authApplyErrIs at H
    icases H with ⟨-, #H⟩
    iapply authErrVarIs_noSpaceErr err $$ Pa Pe H Hn
  · iexfalso
    iapply Hbk $$ H
  · exact absurd rfl hnp

theorem noSpaceErrIs_noSpaceErr (ns : Bool) (err : GoInterface) :
    apply.noSpaceErrIs (GF := GF) ns err ⊢ noSpaceErr err -∗ ⌜ns = true⌝ := by
  iintro H #Hn
  cases ns
  · simp only [apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    icases H with %h
    ihave %h' := noSpaceErr_ne_nil err $$ Hn
    exact absurd h h'
  · ipureintro; rfl

/-- **A KV write answered `ErrNoSpace` has a no-space outcome** (`appliedErr`: the error arm of `Put`, `DeleteRange` and
`Txn` once the write was applied): it costs space, and the outcome `o` at the log `y` it met is the capped applier's
refusal, nothing applied, or the quota applier's applied write (`Outcome.isNoSpace`). -/
theorem appliedErr_noSpaceErr (E : apply.AEnv GF) (rq : apply.IRRModel) (hm : apply.HeaderModel) (hrq : kvWriteIrr rq)
    (F : mvcc.Log) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply -∗
      appliedErr E (apply.withHeader rq hm) F err -∗ noSpaceErr err -∗
      ⌜apply.quotaMay (apply.withHeader rq hm) = true ∧ ∃ (y y' : apply.ApplyKV) (o : apply.Outcome) (skip : Bool),
        apply.applyStep (apply.withHeader rq hm) true y y' (.dispatched o skip) ∧ o.isNoSpace = true⌝ := by
  obtain ⟨hna, hkd⟩ := needAdminPermission_withHeader_kv rq hm hrq
  iintro #Pa #Pe #Pap H #Hn
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pap
  icases Hai with ⟨-, -, #Hev⟩
  icases Hev with ⟨-, -, -, -, -, -, #AK, #AL, #AF, #AC, -⟩
  iunfold appliedErr at H
  icases H with ⟨%ar, %v, #Hv, %He, Hr⟩
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, -, Hres, -, -⟩
  subst He
  rcases out with _ | _ | ⟨o, skip⟩
  · simp only [apply.applyResultIs]
    icases Hres with %h
    exact absurd h Hnn
  · exfalso
    have h1 : apply.needAdminPermission (apply.withHeader rq hm) = true := Hs.1.1
    rw [hna] at h1; cases h1
  have hds := Hs.1.2.1
  have hst : apply.chainStep apply.backendStep y.chain (apply.withHeader rq hm) y.log o := by
    unfold apply.dispatchStep at hds
    rcases hkd with h | h | h <;> simpa [h, apply.preV3Kind, apply.storeKind] using hds
  have hnp : ∀ k, o = .rejected k → k ≠ .notPrimary := fun k h hk => chainStep_noNotPrimary _ _ _ (hk ▸ h ▸ hst)
  -- enough: the outcome is a no-space one
  suffices hsuff : (iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
      errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ∗
      errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ∗
      errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ∗
      errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ∗
      noSpaceErr v.Err' ∗ apply.dispatchAnswer (apply.withHeader rq hm) y.log skip v.Resp' v.Err' v.Trace' o) ⊢
        (⌜o.isNoSpace = true⌝ : IProp GF)) by
    simp only [apply.applyResultIs, apply.dispatchResult, or_true, ↓reduceIte]
    icases Hres with ⟨-, %v', #Hv', Hans, -⟩
    icombine Hv Hv' gives %Hvv
    subst Hvv
    ihave %ho := hsuff $$ [Hans]
    · iframe Pa Pe AK AL AF AC Hn Hans
    ipureintro
    exact ⟨apply.chainStep_noSpace_kind _ hst ho, y, y', o, skip, Hs.1, ho⟩
  clear hds hst
  iintro ⟨#Pa, #Pe, #AK, #AL, #AF, #AC, #Hn, Hans⟩
  rcases hkd with h | h | h
  · isimp only [apply.dispatchAnswer, h] at Hans
    icases Hans with ⟨%op, %r, -, Hans⟩
    cases o with
    | rejected k =>
      isimp only [apply.putAnswerIs, apply.putOutcomeIs] at Hans
      icases Hans with ⟨-, Hans⟩
      ihave %hk := rejErrIs_noSpaceErr _ k v.Err' (hnp k rfl) $$ Pa Pe [] Hans Hn
      · iintro !> H
        icases H with (#H | #H)
        · iapply errVarApart_noSpaceErr _ _ $$ AL H Hn
        · iapply errVarApart_noSpaceErr _ _ $$ AK H Hn
      ipureintro; rw [hk]; rfl
    | applied l ns =>
      isimp only [apply.putAnswerIs, apply.putOutcomeIs] at Hans
      icases Hans with ⟨⟨-, Hans⟩, -⟩
      ihave %hk := noSpaceErrIs_noSpaceErr ns _ $$ Hans Hn
      ipureintro; rw [hk]; rfl
  · isimp only [apply.dispatchAnswer, h] at Hans
    icases Hans with ⟨%op, %r, -, Hans⟩
    cases o with
    | rejected k =>
      isimp only [apply.deleteAnswerIs, apply.deleteOutcomeIs] at Hans
      icases Hans with ⟨-, Hans⟩
      ihave %hk := rejErrIs_noSpaceErr _ k v.Err' (hnp k rfl) $$ Pa Pe [] Hans Hn
      · iintro !> H
        icases H with %H
        exact H.elim
      ipureintro; rw [hk]; rfl
    | applied l ns =>
      isimp only [apply.deleteAnswerIs, apply.deleteOutcomeIs] at Hans
      icases Hans with ⟨⟨-, Hans⟩, -⟩
      ihave %hk := noSpaceErrIs_noSpaceErr ns _ $$ Hans Hn
      ipureintro; rw [hk]; rfl
  · isimp only [apply.dispatchAnswer, h] at Hans
    icases Hans with ⟨%t, %r, -, Hans⟩
    cases o with
    | rejected k =>
      isimp only [apply.txnAnswerIs, apply.txnOutcomeIs] at Hans
      icases Hans with ⟨-, Hans⟩
      ihave %hk := rejErrIs_noSpaceErr _ k v.Err' (hnp k rfl) $$ Pa Pe [] Hans Hn
      · iintro !> H
        ihave #H := txn.checkErrIsAt_checkErrIs _ _ _ $$ H
        iunfold txn.checkErrIs at H
        icases H with (#H | #H | #H | #H)
        · iapply errVarApart_noSpaceErr _ _ $$ AL H Hn
        · iapply errVarApart_noSpaceErr _ _ $$ AK H Hn
        · ihave #H' : txn.errVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev v.Err' $$ []
          · iunfold txn.errVarIs; iexact H
          iapply errVarApart_noSpaceErr _ _ $$ AF H' Hn
        · ihave #H' : txn.errVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted v.Err' $$ []
          · iunfold txn.errVarIs; iexact H
          iapply errVarApart_noSpaceErr _ _ $$ AC H' Hn
      ipureintro; rw [hk]; rfl
    | applied l ns =>
      isimp only [apply.txnAnswerIs, apply.txnOutcomeIs] at Hans
      icases Hans with ⟨⟨-, Hans⟩, -⟩
      ihave %hk := noSpaceErrIs_noSpaceErr ns _ $$ Hans Hn
      ipureintro; rw [hk]; rfl

/-- **A delete is never answered `ErrNoSpace`** (`DeleteRange`'s error arms). -/
theorem deleteErr_noSpaceErr (E : apply.AEnv GF) (op : OpFull) (hm : apply.HeaderModel) (F : mvcc.Log)
    (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply -∗
      appliedErr E (apply.withHeader (irrDeleteRange op) hm) F err -∗ noSpaceErr err -∗ False := by
  iintro #Pa #Pe #Pap H #Hn
  ihave %h := appliedErr_noSpaceErr E _ hm (Or.inr (Or.inl ⟨op, rfl⟩)) F err $$ Pa Pe Pap H Hn
  exfalso
  have h1 : apply.quotaChecks (apply.dispatchKind (apply.withHeader (irrDeleteRange op) hm)) = false := by
    simp [apply.dispatchKind, apply.withHeader, irrDeleteRange, apply.irrEmpty, apply.quotaChecks]
  rw [apply.quotaMay_of_free h1] at h
  exact absurd h.1 (by decide)

/-- **A transaction answered `ErrNoSpace` has a put** (in either branch, at any depth), if it fits the quota's `int`. -/
theorem txnErr_noSpaceErr (E : apply.AEnv GF) (tw : txn.TxnModelW) (hm : apply.HeaderModel) (F : mvcc.Log)
    (err : GoInterface) (hfit : storage.txnCostFits tw) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply -∗
      appliedErr E (apply.withHeader (irrTxn tw) hm) F err -∗ noSpaceErr err -∗
      ⌜apply.cappedRefuses (apply.withHeader (irrTxn tw) hm) = true⌝ := by
  iintro #Pa #Pe #Pap H #Hn
  ihave %h := appliedErr_noSpaceErr E _ hm (Or.inr (Or.inr ⟨tw, rfl⟩)) F err $$ Pa Pe Pap H Hn
  ipureintro
  refine apply.cappedRefuses_of_quotaMay (fun tw' h' => ?_) h.1
  have : tw = tw' := by simpa [apply.withHeader, irrTxn] using h'
  exact this ▸ hfit

end defs

end EtcdGrove
end Perennial
