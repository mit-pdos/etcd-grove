/-
**`Apply`'s step under the capped layer, reduced to the start chain** (#89 piece E, 2026-12-24): while a `NOSPACE`
alarm is raised the apply thread's chain is the start's under the capped applier (`apply/uber_applier.go:74-84`). A
request that applier lets through takes the start chain's step, so the lemmas about the start chain apply to it
(`applyStep_uncap`); one it refuses changes nothing (`applyStep_cap_refused`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CapOut
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CappedRefuse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- The apply thread's state at the start chain with auth on. -/
def onBase (x : apply.ApplyKV) : apply.ApplyKV := { x with chain := apply.alarmChain true false false }

@[simp] theorem onBase_log (x : apply.ApplyKV) : (onBase x).log = x.log := rfl
@[simp] theorem onBase_crev (x : apply.ApplyKV) : (onBase x).crev = x.crev := rfl
@[simp] theorem onBase_chain (x : apply.ApplyKV) : (onBase x).chain = apply.alarmChain true false false := rfl

theorem alarmChain_capped (on : Bool) :
    apply.alarmChain on true false = .capped (apply.alarmChain on false false) := by
  simp [apply.alarmChain]

/-- **A request the capped layer lets through takes the inner chain's step.** -/
theorem chainStep_uncap (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) (oc : apply.Outcome)
    (hf : apply.dispatchKind rq = .txn → apply.rqTxnFits rq) (hr : apply.cappedRefuses rq = false)
    (h : apply.chainStep apply.backendStep (.capped c) rq log oc) :
    apply.chainStep apply.backendStep c rq log oc := by
  have hk : apply.cappedRejects (apply.dispatchKind rq) = false := by
    unfold apply.cappedRefuses at hr; exact (Bool.or_eq_false_iff.1 hr).1
  simp only [apply.chainStep, hk, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i htx
    have hr' : apply.cappedRejectsRq rq = false := (apply.cappedRefuses_of_fits (hf htx)).symm.trans hr
    have h2 := h.2 (hf htx)
    simp only [hr', Bool.false_eq_true, ↓reduceIte] at h2
    exact h2
  · exact h

/-- **`Apply`'s step of a free request that is no alarm, at the start chain.** -/
theorem applyStep_uncap (cap : Bool) (rq : apply.IRRModel) (x x' : apply.ApplyKV) (out : apply.ApplyOut)
    (hka : apply.dispatchKind rq ≠ .alarm) (hf : apply.dispatchKind rq = .txn → apply.rqTxnFits rq) (hfree : apply.capFree cap rq)
    (hch : x.chain = apply.alarmChain true cap false) (h : apply.applyStep rq true x x' out) :
    apply.applyStep rq true (onBase x) (onBase x') out := by
  cases out with
  | skipped => obtain ⟨h1, rfl⟩ := h; exact ⟨h1, rfl⟩
  | rejected => obtain ⟨h1, rfl⟩ := h; exact ⟨h1, rfl⟩
  | dispatched o skip =>
    obtain ⟨h1, hd, hl, hc, hcr⟩ := h
    refine ⟨h1, ?_, hl, Or.inl rfl, ?_⟩
    · cases cap
      · rw [hch] at hd; exact hd
      · rw [hch, alarmChain_capped] at hd
        unfold apply.dispatchStep at hd ⊢
        split
        · rename_i hv; rw [if_pos hv] at hd; exact hd
        · rename_i hv; rw [if_neg hv] at hd
          split
          · rename_i hs; rw [if_pos hs] at hd
            exact chainStep_uncap _ rq _ o hf (hfree rfl) hd
          · rename_i hs; rw [if_neg hs] at hd; exact hd
    · show x'.crev = _
      rw [hcr, hch]
      cases cap
      · rfl
      · rw [alarmChain_capped]; rfl

/-- **The refusal of the capped layer is the outcome**: a dispatched request it refuses is answered `ErrNoSpace`. -/
theorem noSpaceTie_of_step (al : AlarmSet) (rq : apply.IRRModel) (x x' : apply.ApplyKV) (out : apply.ApplyOut)
    (hch : x.chain = apply.alarmChain true (alarmHas al alarmTyNoSpace) false) (h : apply.applyStep rq true x x' out) :
    noSpaceTie al rq out := by
  intro ha hr o skip ho
  subst ho
  have hk : (apply.dispatchKind rq = .put ∨ apply.dispatchKind rq = .leaseGrant) ∨ apply.dispatchKind rq = .txn := by
    have := apply.cappedRejectsRq_of_refuses hr
    unfold apply.cappedRejectsRq apply.cappedRejects at this
    cases hd : apply.dispatchKind rq <;> simp_all
  have hd := h.2.1
  rw [hch, ha, alarmChain_capped] at hd
  unfold apply.dispatchStep at hd
  rw [if_neg (by rcases hk with (h | h) | h <;> simp [h, apply.preV3Kind]),
    if_pos (by rcases hk with (h | h) | h <;> simp [h, apply.storeKind])] at hd
  exact chainStep_capped_refused _ rq _ o hr hd

/-- A request of a kind the capped layer lets through has nothing to answer. -/
theorem noSpaceTie_of_not_refused (al : AlarmSet) (rq : apply.IRRModel) (out : apply.ApplyOut)
    (h : apply.cappedRefuses rq = false) : noSpaceTie al rq out := fun _ hr => by rw [h] at hr; cases hr

/-- **A request the capped layer refuses changes nothing.** -/
theorem applyStep_cap_refused (rq : apply.IRRModel) (x x' : apply.ApplyKV) (out : apply.ApplyOut)
    (hr : apply.cappedRefuses rq = true) (hna : apply.needAdminPermission rq = false)
    (hns : apply.noSideEffect rq = false)
    (hch : x.chain = apply.alarmChain true true false) (h : apply.applyStep rq true x x' out) :
    x' = x ∧ ∃ skip, out = .dispatched (.rejected .noSpace) skip := by
  have hk : (apply.dispatchKind rq = .put ∨ apply.dispatchKind rq = .leaseGrant) ∨ apply.dispatchKind rq = .txn := by
    have := apply.cappedRejectsRq_of_refuses hr
    unfold apply.cappedRejectsRq apply.cappedRejects at this
    cases hd : apply.dispatchKind rq <;> simp_all
  cases out with
  | skipped => exact absurd h.1 (by rw [hns]; decide)
  | rejected => exact absurd h.1 (by rw [hna]; decide)
  | dispatched o skip =>
    obtain ⟨-, hd, hl, hc, hcr⟩ := h
    have ho : o = .rejected .noSpace := by
      rw [hch, alarmChain_capped] at hd
      unfold apply.dispatchStep at hd
      rw [if_neg (by rcases hk with (h | h) | h <;> simp [h, apply.preV3Kind]),
        if_pos (by rcases hk with (h | h) | h <;> simp [h, apply.storeKind])] at hd
      exact chainStep_capped_refused _ rq _ o hr hd
    subst ho
    refine ⟨?_, skip, rfl⟩
    have h2 : x'.chain = x.chain := by
      rcases hc with hc | ⟨-, hk', -⟩
      · exact hc
      · rcases hk with (h | h) | h <;> rw [h] at hk' <;> cases hk'
    have h3 : x'.crev = x.crev := by
      rw [hcr]; unfold apply.dispatchCrev
      rw [if_neg (by rcases hk with (h | h) | h <;> simp [h])]
    have h1 : x'.log = x.log := hl
    cases x; cases x'; simp_all

variable [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- **The model's step of an entry the capped layer lets through, at the chain after `A`,** is the start chain's. -/
theorem kvEntryOn_free (γk : KVNames) (A : List EntryModel) (ch : apply.Chain) (s : OnState) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : ¬ cappedAt γk rq A)
    (hch : ch = apply.alarmChain true (alarmHas (kvAlarms γk.c0 A) alarmTyNoSpace) false) :
    kvEntryOn γk.c0 ch s m = kvEntryOn γk.c0 (apply.alarmChain true false false) s m := by
  rw [hch, kvEntryOn_alarmChain, capEntry_of_not_cappedAt γk rq A m hdec hc]

variable [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- **The model keeps its state at an entry the capped layer refuses.** -/
theorem kvEntryOn_cap_refused (γk : KVNames) (A : List EntryModel) (ch : apply.Chain) (s : OnState) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hi : uint.Z γk.c0 < uint.Z m.index)
    (hdec : apply.irrDecode m.data = some rq) (hc : cappedAt γk rq A)
    (hch : ch = apply.alarmChain true (alarmHas (kvAlarms γk.c0 A) alarmTyNoSpace) false) :
    kvEntryOn γk.c0 ch s m = s := by
  rw [hch, kvEntryOn_alarmChain, capEntry_of_cappedAt γk rq A m ht hd hi hdec hc]
  exact kvEntryOn_noData _ _ _ _ rfl

variable [GooseSemantics] [GooseInterp] [GoGlobalContext] in
theorem capFree_of_not_cappedAt {γk : KVNames} {rq : apply.IRRModel} {A : List EntryModel} (hc : ¬ cappedAt γk rq A) :
    apply.capFree (alarmHas (kvAlarms γk.c0 A) alarmTyNoSpace) rq := fun ha => by
  cases hr : apply.cappedRefuses rq
  · rfl
  · exact absurd ⟨ha, hr⟩ hc

end pure

end EtcdGrove
end Perennial
