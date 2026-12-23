/-
**The rest resource's alarm bucket and the alarm store's tie** (#89 step 3 P2, a8, 2026-12-10): the server's
rest resource `srvRestOwn` lends the alarm bucket's part (`srvRestOwn_alarmLens`), given back at the bucket of
any set (`apply.restAlarmSet`); and two sets with the same bucket (`alarmBk`) have the same members, so the same
`Get` emptiness and the same bucket after a raise or a clear (what `alarmApplyOk_of` needs to answer of the
caller's set from the store's, `srvAlarmTie`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestAlarm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- Sets with the same bucket have the same members. -/
theorem alarmBk_mem_iff {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (p : w64 × w32) :
    p ∈ S ↔ p ∈ S' := by
  have e := congrArg (fun m => m.lookup (alarmKey p)) h
  simp only [alarmBk_lookup_key] at e
  by_cases hp : p ∈ S
  · rw [if_pos hp] at e
    by_cases hp' : p ∈ S'
    · exact ⟨fun _ => hp', fun _ => hp⟩
    · rw [if_neg hp'] at e; cases e
  · rw [if_neg hp] at e
    by_cases hp' : p ∈ S'
    · rw [if_pos hp'] at e; cases e
    · exact ⟨fun h => absurd h hp, fun h => absurd h hp'⟩

/-- Sets with the same bucket answer `Get` emptily together. -/
theorem alarmGetOf_nil_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (at' : w32) :
    alarmGetOf S at' = [] ↔ alarmGetOf S' at' = [] := by
  unfold alarmGetOf
  split
  · constructor
    · intro h0; rw [List.eq_nil_iff_forall_not_mem] at h0 ⊢
      intro p hp; exact h0 p ((alarmBk_mem_iff h p).2 hp)
    · intro h0; rw [List.eq_nil_iff_forall_not_mem] at h0 ⊢
      intro p hp; exact h0 p ((alarmBk_mem_iff h p).1 hp)
  · rw [List.filter_eq_nil_iff, List.filter_eq_nil_iff]
    constructor
    · intro h0 p hp; exact h0 p ((alarmBk_mem_iff h p).2 hp)
    · intro h0 p hp; exact h0 p ((alarmBk_mem_iff h p).1 hp)

/-- Sets with the same bucket have the same bucket after a raise. -/
theorem alarmBk_raise_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (p : w64 × w32) :
    alarmBk (alarmRaise S p) = alarmBk (alarmRaise S' p) := by
  rw [alarmBk_raise, alarmBk_raise, h]

/-- Sets with the same bucket have the same bucket after a clear. -/
theorem alarmBk_clear_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (p : w64 × w32) :
    alarmBk (alarmClear S p) = alarmBk (alarmClear S' p) := by
  rw [alarmBk_clear, alarmBk_clear, h]

/-- The alarm bucket is in the rest part's buckets, in every auth mode. -/
theorem restSet_alarm (M : auth.AuthMode) : restSet M go!"alarm" :=
  restSet_of M _ (by unfold membership.clusterBkts membership.memberBkts; decide)
    (by unfold auth.authBkts; decide)

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The rest resource lends the alarm bucket's part** (present: `restPresent`), given back at a bucket
holding the image of any set `S`, the rest state then `apply.restAlarmSet r S` (the cluster's buckets, the other
parts and the members as they were). The analogue for `srvRestOwn` of the write right's
`srvRestRW_lend`. -/
theorem srvRestOwn_alarmLens (M : auth.AuthMode) (γB : backend.BNames) (c : Loc) (r : apply.RestM) :
    srvRestOwn (GF := GF) M γB c r ⊢
      backend.rbPart γB (· = go!"alarm") r.bk ∗ ⌜(r.bk.lookup go!"alarm").isSome⌝ ∗
      (∀ (bk' : GMap GoString backend.BktData) (S : AlarmSet),
        ⌜bk'.lookup go!"alarm" = some (alarmBk S)⌝ -∗
        backend.rbPart γB (· = go!"alarm") bk' -∗ srvRestOwn M γB c (apply.restAlarmSet r S)) := by
  have hset : ∀ n, restSet M n ↔ (n = go!"alarm" ∨ (restSet M n ∧ n ≠ go!"alarm")) := by
    intro n
    by_cases hn : n = go!"alarm"
    · subst hn; exact ⟨fun _ => Or.inl rfl, fun _ => restSet_alarm M⟩
    · exact ⟨fun h => Or.inr ⟨h, hn⟩, fun h => h.elim (fun h' => absurd h' hn) And.left⟩
  have hd : ∀ n, n = go!"alarm" → (restSet M n ∧ n ≠ go!"alarm") → False :=
    fun _ h1 h2 => h2.2 h1
  iintro Hown
  iunfold srvRestOwn at Hown
  icases Hown with ⟨HC, Hp, Hmem, %Hok⟩
  ihave Hp := (backend.rbPart_set (GF := GF) γB (restSet M)
    (fun n => n = go!"alarm" ∨ (restSet M n ∧ n ≠ go!"alarm")) r.bk hset).1 $$ Hp
  icases (backend.rbPart_split (GF := GF) γB (· = go!"alarm")
    (fun n => restSet M n ∧ n ≠ go!"alarm") r.bk hd).1 $$ Hp with ⟨HA, Ho⟩
  iframe HA
  isplitr
  · ipureintro; exact Hok.2 go!"alarm" (by simp [restBootBk])
  iintro %bk' %S %hbk' HA'
  iunfold srvRestOwn
  isplitl [HC]
  · iapply (backend.rbOwnIn_congr (GF := GF) γB membership.clusterBkts r.bk (apply.restAlarmSet r S).bk
      (fun n hn => (apply.restAlarmSet_lookup_ne r S n (by
        rintro rfl; revert hn; unfold membership.clusterBkts membership.memberBkts; decide)).symm)).1 $$ HC
  isplitl [HA' Ho]
  · iapply (backend.rbPart_set (GF := GF) γB (restSet M)
      (fun n => n = go!"alarm" ∨ (restSet M n ∧ n ≠ go!"alarm")) _ hset).2
    iapply (backend.rbPart_split (GF := GF) γB (· = go!"alarm")
      (fun n => restSet M n ∧ n ≠ go!"alarm") _ hd).2
    isplitl [HA']
    · iapply (backend.rbPart_congr (GF := GF) γB (· = go!"alarm") bk' (apply.restAlarmSet r S).bk
        (fun n hn => by subst hn; rw [hbk', apply.restAlarmSet_lookup])).1 $$ HA'
    · iapply (backend.rbPart_congr (GF := GF) γB (fun n => restSet M n ∧ n ≠ go!"alarm") r.bk
        (apply.restAlarmSet r S).bk (fun n hn => (apply.restAlarmSet_lookup_ne r S n hn.2).symm)).1 $$ Ho
  rw [show (apply.restAlarmSet r S).mem = r.mem from rfl]
  iframe Hmem
  ipureintro
  refine ⟨Hok.1, fun n hn => ?_⟩
  by_cases e : n = go!"alarm"
  · subst e; rw [apply.restAlarmSet_lookup]; rfl
  · rw [apply.restAlarmSet_lookup_ne r S n e]; exact Hok.2 n hn

/-- (#89 step 3 P2, a8, coordinator-E #89 7603320469 T1) **The alarm store `al` on `be` at the rest state `r`**:
the store's user's half at the set `S` whose image `r`'s alarm bucket holds (`alarmBk S`). What the alarm
store's writes (`isAlarmStore … RO`) take from the server's rest resource (`srvRestOwnH`). -/
def srvAlarmTie (al be : Loc) (r : apply.RestM) : IProp GF :=
  iprop(∃ S : AlarmSet, alarmSt al be S ∗ ⌜r.bk.lookup go!"alarm" = some (alarmBk S)⌝)

/-- The tie reads only the rest state's alarm bucket. -/
theorem srvAlarmTie_congr (al be : Loc) {r r' : apply.RestM}
    (h : r'.bk.lookup go!"alarm" = r.bk.lookup go!"alarm") :
    srvAlarmTie (GF := GF) al be r ⊢ srvAlarmTie al be r' := by
  unfold srvAlarmTie
  iintro ⟨%S, HS, %hS⟩
  iexists S; iframe HS; ipureintro; rw [h]; exact hS

/-- **The tie at a rest state whose bucket is the image of `S`**: the store's set has the same bucket. -/
theorem srvAlarmTie_at (al be : Loc) (r : apply.RestM) (S : AlarmSet)
    (h : r.bk.lookup go!"alarm" = some (alarmBk S)) :
    srvAlarmTie (GF := GF) al be r ⊢ ∃ S0 : AlarmSet, alarmSt al be S0 ∗ ⌜alarmBk S0 = alarmBk S⌝ := by
  iintro Ht
  iunfold srvAlarmTie at Ht
  icases Ht with ⟨%S0, HS, %h0⟩
  iexists S0
  iframe HS
  ipureintro
  rw [h] at h0
  exact (Option.some.inj h0).symm

/-- **The tie at the bucket of a set `S'`**, from the store's set `S0` with the same bucket. -/
theorem srvAlarmTie_restAlarmSet (al be : Loc) (r : apply.RestM) (S0 S' : AlarmSet)
    (h : alarmBk S0 = alarmBk S') :
    alarmSt (GF := GF) al be S0 ⊢ srvAlarmTie al be (apply.restAlarmSet r S') := by
  iintro HS
  iunfold srvAlarmTie
  iexists S0
  iframe HS
  ipureintro
  rw [apply.restAlarmSet_lookup, h]

end lemmas

end EtcdGrove
end Perennial
