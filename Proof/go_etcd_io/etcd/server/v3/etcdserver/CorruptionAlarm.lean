/- A checker must justify raising CORRUPT. Hash agreement excludes such
a justification. The log fold then gives the Maintenance GET postcondition
while allowing unrelated alarms (in particular NOSPACE). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmMask

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode

/-- A proposal may read or clear any alarm, or raise a different type. -/
def noCorruptProp (a : apply.AlarmModel) : Prop :=
  a.action = alarmActActivate → a.alarm ≠ alarmTyCorrupt

section checker
variable {GF : BundledGFunctors}

/-- A checker calling TriggerCorruptAlarm owes two incompatible answers
at the same hash revision and compaction revision. -/
def mismatch (H : w64 → w64 → w32 → IProp GF) : IProp GF :=
  iprop(∃ r c x y, H r c x ∗ H r c y ∗ ⌜x ≠ y⌝)

/-- Clause for an alarm proposal by the corruption checker. -/
def checkerProp (H : w64 → w64 → w32 → IProp GF) (a : apply.AlarmModel) : IProp GF :=
  iprop(⌜noCorruptProp a⌝ ∨ mismatch H)

/-- Agreement is the boxed law supplied along with the hash API. -/
theorem checkerProp_noCorrupt (H : w64 → w64 → w32 → IProp GF) (a : apply.AlarmModel) :
    (□ ∀ r c x y, H r c x -∗ H r c y -∗ ⌜x = y⌝) ∗ checkerProp H a ⊢ ⌜noCorruptProp a⌝ := by
  iintro ⟨#Hagree, Hprop⟩
  iunfold checkerProp at Hprop
  icases Hprop with (%hok | Hbad)
  · ipureintro; exact hok
  iunfold mismatch at Hbad
  icases Hbad with ⟨%r, %c, %x, %y, Hx, Hy, %hne⟩
  ihave %heq := Hagree $$ Hx Hy
  exact absurd heq hne

/-- Both the local recheck and a second distinct key in checkPeerHashes
give unequal hashes after their revision checks. -/
theorem mismatch_of_hashes (H : w64 → w64 → w32 → IProp GF)
    (r c : w64) (x y : w32) (hne : x ≠ y) :
    H r c x ∗ H r c y ⊢ mismatch H := by
  iintro ⟨Hx, Hy⟩
  iunfold mismatch
  iexists r, c, x, y
  iframe Hx Hy
  ipureintro; exact hne

/-- In PeriodicCheck the peer answered at the first hash's revision r.
The read barrier and the subsequent HashByRev(0) must bound the peer's
header and compaction revision. The two bounds exclude the first two
calls of mismatch in the peer loop even when the hashes are equal. -/
theorem mismatch_of_periodicPeer (H : w64 → w64 → w32 → IProp GF)
    (r c pc header rev2 c2 : w64) (x y : w32)
    (hr : sint.Z header ≤ sint.Z rev2) (hc : sint.Z pc ≤ sint.Z c2)
    (h : sint.Z rev2 < sint.Z header ∨ sint.Z c2 < sint.Z pc ∨ pc = c ∧ y ≠ x) :
    H r c x ∗ H r pc y ⊢ mismatch H := by
  obtain ⟨rfl, hne⟩ := (h.resolve_left (Int.not_lt.mpr hr)).resolve_left (Int.not_lt.mpr hc)
  exact mismatch_of_hashes H r _ x y (Ne.symm hne)

end checker

section log

/-- No `CORRUPT` alarm is in the set. -/
def clean (al : AlarmSet) : Prop := ∀ p ∈ al, p.2 ≠ alarmTyCorrupt

theorem clean_nil : clean [] := by intro p hp; cases hp

theorem noSpaceOnly.clean {al : AlarmSet} (h : noSpaceOnly al) : clean al := by
  intro p hp
  rw [h p hp]; decide

theorem clean_perm {l al : AlarmSet} (hp : l.Perm al) (h : clean al) : clean l :=
  fun p hm => h p (hp.mem_iff.1 hm)


theorem clean_apply (al : AlarmSet) (a : apply.AlarmModel)
    (ha : noCorruptProp a) (hs : clean al) : clean (alarmReqApply al a) := by
  intro p hp
  unfold alarmReqApply at hp
  split at hp
  · rename_i he
    split at hp
    · exact hs p hp
    rcases (mem_alarmRaise _ _ _).mp hp with h | rfl
    · exact hs p h
    exact ha he
  split at hp
  · exact hs p ((mem_alarmClear _ _ _).mp hp).1
  exact hs p hp

/-- Obligation for a log entry dispatched to Alarm. Non-alarm entries
need no evidence even if later fields in the request contain alarms. -/
def safeEntry (m : EntryModel) : Prop :=
  ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq = .alarm →
    ∀ a, rq.alarm = some a → noCorruptProp a

theorem clean_step (c₀ : w64) (al : AlarmSet) (m : EntryModel)
    (hm : safeEntry m) (hs : clean al) : clean (alarmEntryStep c₀ al m) := by
  unfold alarmEntryStep
  split
  · split
    · rename_i rq he
      split
      · rename_i hd
        split
        · rename_i a ha
          exact clean_apply al a (hm rq he hd a ha) hs
        · exact hs
      · exact hs
    · exact hs
  · exact hs

theorem clean_after (c₀ : w64) (al : AlarmSet) (L : List EntryModel)
    (hs : clean al) (hL : ∀ m ∈ L, safeEntry m) : clean (alarmsAfter c₀ al L) := by
  induction L generalizing al with
  | nil => exact hs
  | cons m ms ih =>
    exact ih _ (clean_step c₀ al m (hL m (List.mem_cons_self ..)) hs)
      (fun n hn => hL n (List.mem_cons_of_mem _ hn))

/-- The Maintenance GET/NONE response can enumerate the alarms in any order. -/
theorem alarmList_noCorrupt (c₀ : w64) (L : List EntryModel)
    (hL : ∀ m ∈ L, safeEntry m) (ms : List EtcdPb.AlarmMemC)
    (hp : ms.Perm ((alarmGetOf (kvAlarms c₀ L) 0).map alarmMemOf)) :
    ∀ a ∈ ms, a.alarm ≠ W32 2 := by
  intro a ha
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
  rw [alarmGetOf, ite_eq_left rfl] at hm
  exact clean_after c₀ [] L (by simp [clean]) hL p hm

end log
end Perennial.EtcdGrove.CorruptionCheck
