/-
**The cluster's right to disarm, and what a write says of the alarms when it fires** (#89, #102 item 16: the quota
workload). Lean-first (no Rocq counterpart).

The definitions are in `InvRequest.lean` (`kvInv` and `reqPropOk` carry them); here what follows from them.

- The right is a one-shot. `disarmPend γk`: it is not spent, held by one client machine (or by nobody). `disarmSent γk`
  (persistent): it is spent. A client spends it before its first `AlarmDisarm`, whose request may be sent again.
- `disarmLogOk` is the KV invariant's clause: no `DEACTIVATE` was committed while the right was unspent.
- `disarmPropOk` is the proposal's: a `DEACTIVATE` is proposed only once the right is spent.
- `spaceOffAt` is what a write that costs space hands its client when its update fires: at its log, no `NOSPACE` alarm.
- `alarmListed` is what an `AlarmList` that listed a `NOSPACE` alarm leaves its client (persistent).

Together (`alarmListed_noWrite`): after such an `AlarmList`, and while the client holds the unspent right, no write that
costs space fires at a state whose revision is at least the listed log's.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

theorem kvOpCosts_refuses (rq : apply.IRRModel) (op : KVOp) (h : reqKVOp rq = some op) (hf : apply.rqTxnFits rq)
    (hc : kvOpCosts op = true) : apply.cappedRefuses rq = true := by
  have hf' := (apply.rqTxnFitsB_iff rq).2 hf
  unfold reqKVOp at h
  unfold apply.cappedRefuses apply.cappedRejectsRq
  split at h <;> rename_i hk <;> (try cases h) <;> rw [hk]
  · simp [apply.cappedRejects]
  · rcases hq : rq.range with _ | o <;> rw [hq] at h <;> cases h; cases hc
  · rcases hq : rq.deleteRange with _ | o <;> rw [hq] at h <;> cases h; cases hc
  · rcases hq : rq.txn with _ | t <;> rw [hq] at h <;> cases h
    have hc' : apply.txnHasPut t = true := hc
    simp [hc', hf']
  · simp [apply.cappedRejects]
  · rcases hq : rq.leaseRevoke with _ | o <;> rw [hq] at h <;> cases h; cases hc

/-- A write's request is no alarm request. -/
theorem reqKVOp_notAlarm {rq : apply.IRRModel} {op : KVOp} (h : reqKVOp rq = some op) :
    apply.dispatchKind rq ≠ .alarm := by
  intro hk
  unfold reqKVOp at h
  rw [hk] at h
  cases h

theorem putgetKind_notAlarm {k : apply.ReqKind} (h : putgetKind k) : k ≠ .alarm := by
  rintro rfl; simp [putgetKind] at h

theorem adminKindOk_notAlarm {rq : apply.IRRModel} (h : apply.adminKindOk rq) : apply.dispatchKind rq ≠ .alarm := by
  intro hk
  unfold apply.adminKindOk at h
  rw [hk] at h
  exact h

theorem authQueryOk_notAlarm {rq : apply.IRRModel} (h : apply.authQueryOk rq) : apply.dispatchKind rq ≠ .alarm := by
  intro hk
  have h := h.1
  unfold apply.authQueryOf at h
  rw [hk] at h
  simp at h

/-- A set with a `NOSPACE` alarm keeps one after an entry that is no `DEACTIVATE`. -/
theorem alarmEntryStep_noSpace (c₀ : w64) (al : AlarmSet) (m : EntryModel)
    (h : alarmHas al alarmTyNoSpace = true)
    (hm : ∀ rq, m.typ = W32 0 → m.data ≠ [] → apply.irrDecode m.data = some rq →
      uint.Z c₀ < uint.Z m.index → ¬ isDisarm rq) :
    alarmHas (alarmEntryStep c₀ al m) alarmTyNoSpace = true := by
  unfold alarmEntryStep
  split
  · rename_i hc
    split
    · rename_i rq hdec
      split
      · rename_i hk
        split
        · rename_i a ha
          have hna : a.action ≠ alarmActDeactivate :=
            fun hd => hm rq hc.1 hc.2.1 hdec hc.2.2 ⟨hk, a, ha, hd⟩
          unfold alarmReqApply
          split
          · split
            · exact h
            · unfold alarmRaise
              split
              · exact h
              · unfold alarmHas at h ⊢
                rw [List.any_append, h, Bool.true_or]
          · exact h
        · exact h
      · exact h
    · exact h
  · exact h

/-- **A `NOSPACE` alarm on at a log is on at every longer one without a `DEACTIVATE`.** -/
theorem kvAlarms_noSpace_prefix (c₀ : w64) (A B : List EntryModel) (h : A <+: B) (hB : noDisarmAbove c₀ B)
    (hon : alarmHas (kvAlarms c₀ A) alarmTyNoSpace = true) :
    alarmHas (kvAlarms c₀ B) alarmTyNoSpace = true := by
  obtain ⟨T, rfl⟩ := h
  unfold kvAlarms at hon ⊢
  rw [alarmsAfter_append]
  have hT : noDisarmAbove c₀ T := fun m hm => hB m (List.mem_append_right _ hm)
  clear hB
  revert hon
  generalize alarmsAfter c₀ [] A = al
  intro hon
  induction T generalizing al with
  | nil => exact hon
  | cons m T ih =>
    exact ih (fun m' hm' => hT m' (List.mem_cons_of_mem _ hm')) _
      (alarmEntryStep_noSpace c₀ al m hon (hT m (List.mem_cons_self ..)))

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem disarmPend_spend (γk : KVNames) : disarmPend (GF := GF) γk ⊢ |==> disarmSent γk := by
  unfold disarmPend disarmSent
  iintro H
  imod (monoListAuthOwn_update (GF := GF) (γ := γk.dar) ([()] : List Unit) (List.nil_prefix)) $$ H with ⟨-, H⟩
  imodintro; iexact H

theorem disarmPend_sent (γk : KVNames) : ⊢ disarmPend (GF := GF) γk -∗ disarmSent γk -∗ False := by
  unfold disarmPend disarmSent
  iintro H1 H2
  ihave %h := mono_list_auth_lb_valid γk.dar _ _ _ $$ H1 H2
  exact absurd (List.prefix_nil.1 h.2) (by simp)

/-- **What the commit of a write that is not refused for lack of space tells it** (`spaceOffAt`): its entry `e`, whose
transaction fits the quota's `int` (`rqTxnFits`: every admitted entry's, `entryPutsOk_fits`), was not capped at the log
`L` before it. -/
theorem spaceOffAt_of_commit (γk : KVNames) (rq : apply.IRRModel) (op : KVOp) (L : List EntryModel) (e : EntryModel)
    (hop : reqKVOp rq = some op) (hf : apply.rqTxnFits rq) (hc : ¬ cappedAt γk rq L)
    (hst : kvModelSt γk (L ++ [e]) = kvOpStep op (kvModelSt γk L)) :
    ⊢ monoListLbOwn (GF := GF) γk.rlog (L ++ [e]) -∗ disarmLogOk γk L -∗ spaceOffAt γk op (kvModelSt γk L) := by
  iintro H1 H2
  unfold spaceOffAt
  iintro %hco
  iexists L, e
  iframe H1 H2
  ipureintro
  refine ⟨rfl, hst, ?_⟩
  cases ha : alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace with
  | false => rfl
  | true => exact absurd ⟨ha, kvOpCosts_refuses rq op hop hf hco⟩ hc

/-- **An `AlarmList` listed a `NOSPACE` alarm, at a log of revision `r`** (persistent). -/
def alarmListed (γk : KVNames) (r : Nat) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, monoListLbOwn γk.rlog L₀ ∗
    ⌜alarmHas (kvAlarms γk.c0 L₀) alarmTyNoSpace = true ∧ (kvModelSt γk L₀).rev = r⌝)

instance alarmListed_persistent (γk : KVNames) (r : Nat) : Persistent (alarmListed (GF := GF) γk r) := by
  unfold alarmListed; infer_instance

/-- **No write that costs space fires while the alarm is on**: once an `AlarmList` listed a `NOSPACE` alarm at revision
`r`, the right unspent, such a write, which raises the revision, cannot fire at a state of revision `r` or later. -/
theorem alarmListed_noWrite (γk : KVNames) (op : KVOp) (σ : KVState) (r : Nat)
    (hc : kvOpCosts op = true) (hw : σ.rev < (kvOpStep op σ).rev) (hr : r ≤ σ.rev) :
    ⊢ alarmListed (GF := GF) γk r -∗ disarmPend γk -∗ spaceOffAt γk op σ -∗ False := by
  iintro H0 Hp Hs
  iunfold alarmListed at H0
  icases H0 with ⟨%L₀, H0, %h0⟩
  iunfold spaceOffAt at Hs
  ihave Hs := Hs $$ %hc
  icases Hs with ⟨%L, %e, Hl, Hd, %h⟩
  iunfold disarmLogOk at Hd
  icases Hd with (%hn | Hd); rotate_left
  · iapply disarmPend_sent γk $$ Hp Hd
  ihave %hp := mono_list_lb_valid γk.rlog L₀ (L ++ [e]) $$ H0 Hl
  exfalso
  have hlt : (kvModelSt γk L₀).rev < (kvModelSt γk (L ++ [e])).rev := by
    rw [h0.2, h.2.1]; omega
  have key : L₀ <+: L := by
    rcases hp with hp | hp
    · rcases List.prefix_concat_iff.1 (by simpa using hp) with h' | h'
      · subst h'; exact absurd hlt (by simp)
      · exact h'
    · exfalso
      have hl := (kvModel_prefix γk _ _ hp).length_le
      unfold kvModelSt at hlt
      rw [kvStateOf_rev, kvStateOf_rev] at hlt
      omega
  have := kvAlarms_noSpace_prefix γk.c0 L₀ L key hn h0.1
  rw [h.2.2] at this
  exact absurd this (by simp)

end defs

end EtcdGrove
end Perennial
