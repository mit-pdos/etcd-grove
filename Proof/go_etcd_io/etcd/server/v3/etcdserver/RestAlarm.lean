/-
**The rest state's alarm bucket at a set of alarms** (#89 step 3, the pure part, ported 2026-12-23): what an alarm
request writes in the `alarm` bucket (`restAlarmOf`), that at the image `alarmBk S` it is the image of the set's step
(`restAlarmOf_alarmLookup`), so an entry's write follows the log's alarm set (`restAlarmOf_entry`), and that it
leaves the other buckets, the members and what is stated of them; so the log's rest buckets hold the image of the log's
alarm set (`restModel_alarm`). Pure.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVMask
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

namespace apply

/-- **An alarm request's step at the image of a set** is the image of the set's step. -/
theorem restAlarmOf_alarmLookup (rq : IRRModel) (v3 : Bool) (r : RestM) (al : AlarmSet)
    (h : r.bk.lookup go!"alarm" = some (alarmBk al)) :
    (restAlarmOf rq v3 r).bk.lookup go!"alarm" =
      some (alarmBk (if v3 = true ∧ dispatchKind rq = .alarm then
        (match rq.alarm with | some a => alarmReqApply al a | none => al) else al)) := by
  unfold restAlarmOf
  split
  · cases ha : rq.alarm with
    | none => exact h
    | some a => dsimp only; rw [restAlarm_tie a r al h, restAlarmSet_lookup]
  · exact h

end apply

section laws
variable [GooseExts]

/-- **A normal entry's alarm write follows the log's alarm set** (`alarmEntryStep`). -/
theorem restAlarmOf_entry (c0 : w64) (m : EntryModel) (rq : apply.IRRModel) (r : apply.RestM) (al : AlarmSet)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (h : r.bk.lookup go!"alarm" = some (alarmBk al)) :
    (apply.restAlarmOf rq (decide (uint.Z c0 < uint.Z m.index)) r).bk.lookup go!"alarm" =
      some (alarmBk (alarmEntryStep c0 al m)) := by
  rw [apply.restAlarmOf_alarmLookup rq _ r al h]
  unfold alarmEntryStep
  by_cases hi : uint.Z c0 < uint.Z m.index
  · rw [if_pos (show m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z c0 < uint.Z m.index from ⟨ht, hd, hi⟩)]
    by_cases hk : apply.dispatchKind rq = .alarm <;> simp [hk, hi, hdec] <;> cases rq.alarm <;> rfl
  · rw [if_neg (show ¬(m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z c0 < uint.Z m.index) from fun hc => hi hc.2.2)]
    simp [hi]

/-- **A request's effect on the alarm bucket**: an alarm request with `v3` steps it (`alarmReqApply`),
any other leaves it. -/
theorem restAfter_alarmLookup (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM) (al : AlarmSet)
    (h : r.bk.lookup go!"alarm" = some (alarmBk al)) :
    (apply.restAfter rq v3 r).bk.lookup go!"alarm" =
      some (alarmBk (if v3 = true ∧ apply.dispatchKind rq = .alarm then
        (match rq.alarm with | some a => alarmReqApply al a | none => al) else al)) := by
  by_cases hk : v3 = true ∧ apply.dispatchKind rq = .alarm
  · obtain ⟨h1, h2⟩ := apply.dispatchKind_alarm_cluster hk.2
    rw [if_pos hk]
    unfold apply.restAfter
    rw [h1, h2]
    unfold apply.restAlarmOf
    rw [if_pos hk]
    cases ha : rq.alarm with
    | none => exact h
    | some a => dsimp only; rw [apply.restAlarm_tie a r al h, apply.restAlarmSet_lookup]
  · rw [if_neg hk]
    unfold apply.restAfter
    split
    · unfold apply.restSetVersion; split
      · rw [putIn_other _ _ _ _ _ (by decide)]; exact h
      · exact h
    · split
      · unfold apply.restUpdateAttrs; split
        · exact h
        · split
          · rw [putIn_other _ _ _ _ _ (by decide)]; exact h
          · exact h
      · unfold apply.restAlarmOf; rw [if_neg hk]; exact h

/-- **One committed entry's effect on the alarm bucket** is `alarmEntryStep`'s on the alarm set. -/
theorem restEntry_alarm (c0 : w64) (m : EntryModel) (r : apply.RestM) (al : AlarmSet)
    (h : r.bk.lookup go!"alarm" = some (alarmBk al)) :
    (restEntry c0 m r).bk.lookup go!"alarm" = some (alarmBk (alarmEntryStep c0 al m)) := by
  have hcc : ∀ v3 cc r', (ccRest v3 cc r').bk.lookup go!"alarm" = r'.bk.lookup go!"alarm" := by
    intro v3 cc r'; unfold ccRest; split
    · split
      · exact putIn_other _ _ _ _ _ (by decide)
      · split
        · rw [putIn_other _ _ _ _ _ (by decide), delIn_other _ _ _ _ (by decide)]
        · rfl
    · rfl
  unfold restEntry alarmEntryStep
  by_cases ht : m.typ = W32 0
  · rw [if_pos ht]
    by_cases hd : m.data = []
    · rw [if_pos hd, if_neg (fun hc => hc.2.1 hd)]; exact h
    · rw [if_neg hd]
      cases hdec : apply.irrDecode m.data with
      | none =>
        simp only []
        split <;> exact h
      | some rq =>
        simp only []
        rw [restAfter_alarmLookup rq _ r al h]
        by_cases hi : uint.Z c0 < uint.Z m.index
        · rw [if_pos (show m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z c0 < uint.Z m.index from ⟨ht, hd, hi⟩)]
          by_cases hk : apply.dispatchKind rq = .alarm <;> simp [hk, hi] <;> cases rq.alarm <;> rfl
        · rw [if_neg (show ¬(m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z c0 < uint.Z m.index) from
            fun hc => hi hc.2.2)]
          simp [hi]
  · rw [if_neg ht, if_neg (fun hc => ht hc.1)]
    split
    · rw [hcc]; exact h
    · exact h

/-- **The rest model's alarm bucket is the image of the log's alarm set.** -/
theorem restModel_alarm (c0 : w64) (bootLog : List EntryM) (L : List EntryModel) :
    (restModel c0 bootLog L).bk.lookup go!"alarm" = some (alarmBk (kvAlarms c0 L)) := by
  unfold restModel kvAlarms alarmsAfter
  have h0 : (restBoot bootLog).bk.lookup go!"alarm" = some (alarmBk ([] : AlarmSet)) := by
    simp [restBoot, restBootBk, alarmBk_nil]
  generalize restBoot bootLog = r0 at h0
  generalize ([] : AlarmSet) = al at h0
  induction L generalizing r0 al with
  | nil => exact h0
  | cons m L ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (restEntry_alarm c0 m r0 al h0)

/-- (k0) `restModel_alarm` at a start index `k`. -/
theorem restModelAt_alarm (c0 : w64) (bootLog : List EntryM) (k : Nat) (L : List EntryModel) :
    (restModelAt c0 bootLog k L).bk.lookup go!"alarm" = some (alarmBk (kvAlarms c0 L)) :=
  restModel_alarm c0 (bootLog.take k) L

end laws

end EtcdGrove
end Perennial
