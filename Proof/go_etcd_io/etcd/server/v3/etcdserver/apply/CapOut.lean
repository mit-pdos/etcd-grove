/-
**The latest-state verdict under the capped layer** (#89 piece D; coordinator-E #89 8013361439): a request the capped
applier refuses is answered `ErrNoSpace` before the auth layer checks anything (Go: `apply/capped.go:33-46` runs outside
`apply/auth.go`, `apply/uber_applier.go:74-84`), so its verdict is not `kvOutL`'s, which asks the permissions passed.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthApplyLatestTxn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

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

/-- **An outcome's verdict under the capped layer** (`cap`: a `NOSPACE` alarm is raised): a request the capped
applier refuses is `ErrNoSpace`, whoever asks (it is refused before the auth layer checks anything); any other has
the verdict `X`. -/
def capOut (cap : Bool) (rq : IRRModel) (X : Outcome → Prop) (oc : Outcome) : Prop :=
  if cap = true ∧ cappedRefuses rq = true then oc = .rejected .noSpace else X oc

theorem capOut_false (rq : IRRModel) (X : Outcome → Prop) : capOut false rq X = X := by
  funext oc; simp [capOut]

theorem capOut_of_not_refuses (cap : Bool) (rq : IRRModel) (X : Outcome → Prop) (h : cappedRefuses rq = false) :
    capOut cap rq X = X := by
  funext oc; simp [capOut, h]

theorem capOut_refused (rq : IRRModel) (X : Outcome → Prop) (oc : Outcome) (h : cappedRefuses rq = true) :
    capOut true rq X oc ↔ oc = .rejected .noSpace := by
  simp [capOut, h]

/-- The refused outcome keeps the log. -/
theorem capOut_refused_log (rq : IRRModel) (X : Outcome → Prop) (oc : Outcome) (log : mvcc.Log)
    (h : cappedRefuses rq = true) (ho : capOut true rq X oc) : oc.logAfter log = log := by
  rw [(capOut_refused rq X oc h).1 ho]; rfl

/-- **The capped layer lets `rq` through** (`cap`: a `NOSPACE` alarm is raised). -/
def capFree (cap : Bool) (rq : IRRModel) : Prop := cap = true → cappedRefuses rq = false

theorem capOut_of_free {cap : Bool} {rq : IRRModel} (X : Outcome → Prop) (h : capFree cap rq) : capOut cap rq X = X := by
  funext oc; unfold capOut
  rw [if_neg (fun hc => by have h' := h hc.1; rw [hc.2] at h'; cases h')]

/-- A verdict under the cap, weakened where the request is let through. -/
theorem capOut_mono {cap : Bool} {rq : IRRModel} {X Y : Outcome → Prop} {oc : Outcome} (h : capFree cap rq → X oc → Y oc)
    (hx : capOut cap rq X oc) : capOut cap rq Y oc := by
  by_cases hf : capFree cap rq
  · rw [capOut_of_free _ hf] at hx ⊢; exact h hf hx
  · unfold capOut at hx ⊢
    have hc : cap = true ∧ cappedRefuses rq = true := by
      unfold capFree at hf
      cases cap <;> cases hr : cappedRefuses rq <;> simp_all
    rw [if_pos hc] at hx ⊢; exact hx

/-- A revocation, a range and a delete are never refused, so their clauses keep their text. -/
theorem cappedRefuses_eq_false (rq : IRRModel)
    (h : dispatchKind rq = .range ∨ dispatchKind rq = .deleteRange ∨ dispatchKind rq = .leaseRevoke) :
    cappedRefuses rq = false := by
  cases hc : cappedRefuses rq
  · rfl
  · have := cappedRejectsRq_of_refuses hc
    unfold cappedRejectsRq cappedRejects at this
    rcases h with h | h | h <;> simp [h] at this

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `putPreW` with its window condition `W` a parameter (today's text: `W := ∃ oc, X oc ∧ oc ≠ .rejected .auth`). -/
def putPreWC (E : AEnv GF) (Ch : apply.KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (X : Outcome → Prop) (W : Prop) : IProp GF :=
  iprop(⌜rq.put = some o ∧ dispatchKind rq = .put ∧ putOk log ∧
      o.key.length ≤ etcdKeyMax ∧ o.val.length ≤ etcdKeyMax⌝ ∗ txn.putRequestIs r o ∗
    ∃ T : List w64, ⌜W → winTgt E.win rq log T⌝ ∗
      certPreW E c rq log (fun oc => X oc ∧ leaseExactL T rq log oc) ∗ mPreAt E Ch c a info rq log T X Pre Q Post)

theorem putPreWC_base (E : AEnv GF) (Ch : apply.KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (Pre Q Post : IProp GF) (X : Outcome → Prop) :
    putPreWC E Ch c a info r rq o log Pre Q Post X (∃ oc, X oc ∧ oc ≠ .rejected .auth) =
      putPreW E Ch c a info r rq o log Pre Q Post X := rfl

/-- `txnPreW` with its window condition `W` a parameter (as `putPreWC`). -/
def txnPreWC (E : AEnv GF) (Ch : apply.KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (t : TxnModel) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (X : Outcome → Prop) (W : Prop) : IProp GF :=
  iprop(⌜rq.txn = some t ∧ dispatchKind rq = .txn ∧ txn.TxnPreA log t ∧ putOk log ∧
      t.putsLe etcdKeyMax⌝ ∗
    txn.txnRequestIs r t ∗ ∃ T : List w64, ⌜(W → winTgt E.win rq log T) ∧ txn.txnKeysNodup t⌝ ∗
      certPreW E c rq log (fun oc => X oc ∧ leaseExactL T rq log oc) ∗ mPreAt E Ch c a info rq log T X Pre Q Post)

theorem txnPreWC_base (E : AEnv GF) (Ch : apply.KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (t : TxnModel) (log : mvcc.Log) (Pre Q Post : IProp GF) (X : Outcome → Prop) :
    txnPreWC E Ch c a info r rq t log Pre Q Post X (∃ oc, X oc ∧ oc ≠ .rejected .auth) =
      txnPreW E Ch c a info r rq t log Pre Q Post X := rfl

/-- **The certificates past the capped layer**, for a request it does not refuse. -/
theorem certPreW_capped (E : AEnv GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (X : Outcome → Prop)
    (hk : cappedRejects (dispatchKind rq) = false) (hq : rqTxnFits rq → cappedRejectsRq rq = false) :
    certPreW E (.capped c) rq log X ⊢ certPreW E c rq log X := by
  iintro #H
  iunfold certPreW at H
  iunfold certPreW
  iintro !> %oc %h
  iapply H $$ %oc %(⟨chainStep_capped_inner c rq log oc hk hq h.1, h.2⟩)

end defs
end apply

end EtcdGrove
end Perennial
