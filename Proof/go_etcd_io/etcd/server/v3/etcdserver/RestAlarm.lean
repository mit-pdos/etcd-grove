/-
**The rest state's alarm bucket at a set of alarms** (#89 step 3, the pure part, ported 2026-12-23): what an alarm
request writes in the `alarm` bucket (`restAlarmOf`), that at the image `alarmBk S` it is the image of the set's step
(`restAlarmOf_alarmLookup`), so an entry's write follows the log's alarm set (`restAlarmOf_entry`), and that it
leaves the other buckets, the members and what is stated of them. `restAfter` has no alarm arm yet (the server
admits only alarm `GET`s, which write nothing); with one, `restAlarmOf`, these are its cases. Pure.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVMask
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestReplay
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestConf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

namespace apply

/-- **The alarm bucket after the alarm request `a`** (#89 step 3 P2, a1): `applierV3backend.Alarm`'s
writes, `ACTIVATE` of a type other than `NONE` putting the pair's key with an empty value
(`AlarmStore.Activate`'s `MustPutAlarm`, `schema/alarm.go`), `DEACTIVATE` deleting it (`Deactivate`'s
`MustDeleteAlarm`), `GET` and any other action nothing. An `ACTIVATE` of a pair already raised and a
`DEACTIVATE` of one not raised write nothing in Go; on the image `alarmBk S` the put and the delete are
then the identity (`alarmBkStep_tie`). -/
def alarmBkStep (a : AlarmModel) (b : backend.BktData) : backend.BktData :=
  if a.action = alarmActActivate then
    (if a.alarm = W32 0 then b else b.insert (alarmKey (a.memberID, a.alarm)) [])
  else if a.action = alarmActDeactivate then b.delete (alarmKey (a.memberID, a.alarm))
  else b

/-- On the image of a set, the step is the image of the set's step. -/
theorem alarmBkStep_tie (S : AlarmSet) (a : AlarmModel) :
    alarmBkStep a (alarmBk S) = alarmBk (alarmReqApply S a) := by
  unfold alarmBkStep alarmReqApply
  split
  · split
    · rfl
    · exact (alarmBk_raise S _).symm
  · split
    · exact (alarmBk_clear S _).symm
    · rfl

/-- **The rest state with the alarm bucket the image of `S`** (the alarm store's writes' effect,
`isAlarmStore`). -/
def restAlarmSet (r : RestM) (S : AlarmSet) : RestM :=
  { r with bk := r.bk.insert go!"alarm" (alarmBk S) }

/-- **`applierV3backend.Alarm(a)`'s effect on the rest state** (a1): the alarm bucket stepped. -/
def restAlarm (a : AlarmModel) (r : RestM) : RestM :=
  { r with bk := r.bk.insert go!"alarm" (alarmBkStep a ((r.bk.lookup go!"alarm").getD ∅)) }

theorem restAlarmSet_lookup (r : RestM) (S : AlarmSet) :
    (restAlarmSet r S).bk.lookup go!"alarm" = some (alarmBk S) := by
  unfold restAlarmSet; exact GMap.lookup_insert _ _ _

theorem restAlarmSet_lookup_ne (r : RestM) (S : AlarmSet) (n : GoString) (h : n ≠ go!"alarm") :
    (restAlarmSet r S).bk.lookup n = r.bk.lookup n := by
  unfold restAlarmSet; exact GMap.lookup_insert_ne _ _ (Ne.symm h)

theorem restAlarmSet_mem (r : RestM) (S : AlarmSet) : (restAlarmSet r S).mem = r.mem := rfl

theorem restAlarm_mem (a : AlarmModel) (r : RestM) : (restAlarm a r).mem = r.mem := rfl

theorem restAlarm_lookup_ne (a : AlarmModel) (r : RestM) (n : GoString) (h : n ≠ go!"alarm") :
    (restAlarm a r).bk.lookup n = r.bk.lookup n := by
  unfold restAlarm; exact GMap.lookup_insert_ne _ _ (Ne.symm h)

theorem restAlarm_isSome (a : AlarmModel) (r : RestM) (n : GoString)
    (h : (r.bk.lookup n).isSome) : ((restAlarm a r).bk.lookup n).isSome := by
  by_cases e : n = go!"alarm"
  · subst e; unfold restAlarm; rw [GMap.lookup_insert]; rfl
  · rw [restAlarm_lookup_ne a r n e]; exact h

/-- At an alarm bucket that is the image of `S`, the request's step is the image of the set's step. -/
theorem restAlarm_tie (a : AlarmModel) (r : RestM) (S : AlarmSet)
    (h : r.bk.lookup go!"alarm" = some (alarmBk S)) :
    restAlarm a r = restAlarmSet r (alarmReqApply S a) := by
  unfold restAlarm restAlarmSet; rw [h, Option.getD_some, alarmBkStep_tie]

/-- Putting back the image the alarm bucket already holds changes nothing. -/
theorem restAlarmSet_self (r : RestM) (S : AlarmSet) (h : r.bk.lookup go!"alarm" = some (alarmBk S)) :
    restAlarmSet r S = r := by
  unfold restAlarmSet
  congr 1
  apply GMap.ext; intro n
  by_cases e : n = go!"alarm"
  · subst e; rw [GMap.lookup_insert, h]
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]

/-- `dispatch`'s alarm arm on the rest state (a1): only with `v3` (`dispatch`'s `if !shouldApplyV3
{ return nil }`, `uber_applier.go:130-132`, comes before its second `switch`), for a request
`dispatch` sends to `Alarm` (`dispatchKind`). -/
def restAlarmOf (rq : IRRModel) (v3 : Bool) (r : RestM) : RestM :=
  if v3 = true ∧ dispatchKind rq = .alarm then
    match rq.alarm with
    | some a => restAlarm a r
    | none => r
  else r

theorem restAlarmOf_mem (rq : IRRModel) (v3 : Bool) (r : RestM) : (restAlarmOf rq v3 r).mem = r.mem := by
  unfold restAlarmOf; split
  · split
    · rfl
    · rfl
  · rfl

theorem restAlarmOf_lookup_ne (rq : IRRModel) (v3 : Bool) (r : RestM) (n : GoString) (h : n ≠ go!"alarm") :
    (restAlarmOf rq v3 r).bk.lookup n = r.bk.lookup n := by
  unfold restAlarmOf; split
  · split
    · exact restAlarm_lookup_ne _ _ _ h
    · rfl
  · rfl

theorem restAlarmOf_isSome (rq : IRRModel) (v3 : Bool) (r : RestM) (n : GoString)
    (h : (r.bk.lookup n).isSome) : ((restAlarmOf rq v3 r).bk.lookup n).isSome := by
  unfold restAlarmOf; split
  · split
    · exact restAlarm_isSome _ _ _ h
    · exact h
  · exact h

theorem restAlarmOf_noV3 (rq : IRRModel) (r : RestM) : restAlarmOf rq false r = r := by
  unfold restAlarmOf; simp

theorem restAlarmOf_other (rq : IRRModel) (v3 : Bool) (r : RestM) (h : dispatchKind rq ≠ .alarm) :
    restAlarmOf rq v3 r = r := by
  unfold restAlarmOf; rw [if_neg (fun h' => h h'.2)]

theorem dispatchKind_alarm_cluster {rq : IRRModel} (h : dispatchKind rq = .alarm) :
    rq.clusterVersionSet = none ∧ rq.clusterMemberAttrSet = none := by
  constructor
  · cases e : rq.clusterVersionSet
    · rfl
    · simp [dispatchKind, e] at h
  · cases e : rq.clusterMemberAttrSet
    · rfl
    · cases e' : rq.clusterVersionSet <;> simp [dispatchKind, e, e'] at h

/-- An alarm request's write (to the alarm bucket) commutes with the lease record's put. -/
theorem restAlarm_restGrantT (a : AlarmModel) (id t : w64) (r : RestM) :
    restAlarm a (restGrantT id t r) = restGrantT id t (restAlarm a r) := by
  have hl : go!"alarm" ≠ mvcc.leaseName := by decide
  unfold restAlarm restGrantT RestM.putIn
  simp only [RestM.mk.injEq, and_true]
  rw [GMap.lookup_insert_ne _ _ (Ne.symm hl), GMap.lookup_insert_ne _ _ hl,
    GMap.insert_commute _ _ _ hl]

theorem restAlarmOf_restGrantT (rq : IRRModel) (v3 : Bool) (id t : w64) (r : RestM) :
    restAlarmOf rq v3 (restGrantT id t r) = restGrantT id t (restAlarmOf rq v3 r) := by
  unfold restAlarmOf
  split
  · split
    · exact restAlarm_restGrantT _ _ _ _
    · rfl
  · rfl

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

/-- The cluster's requests leave the alarm bucket (`restAfter`, whose arms today are theirs). -/
theorem restSetVersion_alarmLookup (v3 : Bool) (s : GoString) (r : apply.RestM) :
    (apply.restSetVersion v3 s r).bk.lookup go!"alarm" = r.bk.lookup go!"alarm" := by
  unfold apply.restSetVersion; split
  · exact putIn_other _ _ _ _ _ (by decide)
  · rfl

theorem restUpdateAttrs_alarmLookup (v3 : Bool) (a : apply.MemberAttrModel) (r : apply.RestM) :
    (apply.restUpdateAttrs v3 a r).bk.lookup go!"alarm" = r.bk.lookup go!"alarm" := by
  unfold apply.restUpdateAttrs; split
  · rfl
  · split
    · exact putIn_other _ _ _ _ _ (by decide)
    · rfl

/-- A configuration change leaves the alarm bucket (#89 a1). -/
theorem ccRest_alarmLookup [GooseExts] (v3 : Bool) (cc : ConfChangeM) (r : apply.RestM) :
    (ccRest v3 cc r).bk.lookup go!"alarm" = r.bk.lookup go!"alarm" := by
  unfold ccRest; split
  · split
    · exact putIn_other _ _ _ _ _ (by decide)
    · split
      · rw [putIn_other _ _ _ _ _ (by decide), delIn_other _ _ _ _ (by decide)]
      · rfl
  · rfl

/-- An alarm request's step leaves the member buckets' decoding (#89 a1). -/
theorem membersDecode_restAlarmOf [GooseExts] (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM) :
    membership.membersDecode (apply.restAlarmOf rq v3 r).bk ↔ membership.membersDecode r.bk := by
  unfold membership.membersDecode
  rw [apply.restAlarmOf_lookup_ne rq v3 r go!"members" (by decide),
    apply.restAlarmOf_lookup_ne rq v3 r go!"members_removed" (by decide)]

/-- An alarm request's step leaves the sync (#89 a1): it writes only the alarm bucket. -/
theorem memSync_restAlarmOf (ps : List w64) (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM)
    (hs : memSync ps r) : memSync ps (apply.restAlarmOf rq v3 r) := by
  have hm := apply.restAlarmOf_mem rq v3 r
  have h1 := apply.restAlarmOf_lookup_ne rq v3 r go!"members" (by decide)
  have h2 := apply.restAlarmOf_lookup_ne rq v3 r go!"members_removed" (by decide)
  unfold memSync memBktOf at hs ⊢
  rw [hm, h1, h2]; exact hs

/-- An alarm request's step leaves the voters' records. -/
theorem memVoters_restAlarmOf (ps : List w64) {cov : List w64} (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM)
    (h : memVoters ps cov r) : memVoters ps cov (apply.restAlarmOf rq v3 r) := by
  have hm := apply.restAlarmOf_mem rq v3 r
  have h1 := apply.restAlarmOf_lookup_ne rq v3 r go!"members" (by decide)
  have h2 := apply.restAlarmOf_lookup_ne rq v3 r go!"members_removed" (by decide)
  unfold memVoters memBktOf at h ⊢
  rw [hm, h1, h2]; exact h

end laws

end EtcdGrove
end Perennial
