/-
**The alarm store's set, its operations and its bucket image** (#89 step 4, i89d4-alarm, 2026-12-10): pure.
`v3alarm.AlarmStore` keeps, per alarm type, the members that raised it (`a.types`, `alarms.go`); its model is
the list of the pairs (member id, alarm type) it holds, without duplicates (`AlarmSet`), taken as a set (the
store's predicates are invariant under permutation, `alarmMapAt_perm`). `Get(at)` returns the pairs of type
`at` (all of them for `NONE`, `alarmGetOf`); `Activate` adds a pair if absent (`alarmRaise`); `Deactivate`
removes it (`alarmClear`). The `Alarm` bucket holds one key per pair, `proto.Marshal(&AlarmMember{MemberID,
Alarm})`, with an empty value (`schema/alarm.go:52-66`): `alarmBk S`, over `AlarmMember`'s proved encoder
(`alarmMemEnc`, the codec of `PbAlarmMemberCodecOk.lean`), which decodes back (`alarmKeyDec_key`), so that
`restore` (`alarms.go`, unmarshalling every key) recovers `S`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberWire
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The alarm store's set** (`v3alarm.AlarmStore.types`, its bucket's keys): member id and alarm type
(`pb.AlarmType`: `NONE` 0, `NOSPACE` 1, `CORRUPT` 2). A list taken as a set (the store's model has no
duplicate). -/
abbrev AlarmSet := List (w64 × w32)

/-- The `AlarmMember` content of a pair (no unknown fields: what `Activate` builds). -/
def alarmMemOf (p : w64 × w32) : EtcdPb.AlarmMemC := ⟨p.1, p.2, []⟩

/-- **The bucket key of a pair**: `proto.Marshal(&AlarmMember{MemberID, Alarm})` (`MustPutAlarm`). -/
def alarmKey (p : w64 × w32) : GoString := EtcdPb.alarmMemEnc (alarmMemOf p)

/-- **The pair a bucket key decodes to** (`proto.Unmarshal` of the key, `restore`'s `GetAllAlarms`); `(0, 0)`
for bytes that do not decode (no key of `alarmBk` is such). -/
def alarmKeyDec (k : GoString) : w64 × w32 :=
  match EtcdPb.alarmMemDecodeC k with
  | some c => (c.memberID, c.alarm)
  | none => (0, 0)

theorem alarmMemOf_dec (p : w64 × w32) :
    EtcdPb.alarmMemDecodeC (alarmKey p) = some (alarmMemOf p) :=
  EtcdPb.alarmMemDecodeC_enc (alarmMemOf p) (ufWire_nil _)

@[simp] theorem alarmKeyDec_key (p : w64 × w32) : alarmKeyDec (alarmKey p) = p := by
  unfold alarmKeyDec; rw [alarmMemOf_dec]; rfl

theorem alarmKey_inj {p q : w64 × w32} (h : alarmKey p = alarmKey q) : p = q := by
  rw [← alarmKeyDec_key p, ← alarmKeyDec_key q, h]

/-- Two duplicate-free sets with the same members are permutations of each other. -/
theorem alarmSet_perm_of_mem {S S' : AlarmSet} (h : S.Nodup) (h' : S'.Nodup)
    (hm : ∀ p, p ∈ S ↔ p ∈ S') : S.Perm S' :=
  (List.perm_ext_iff_of_nodup h h').2 hm

/-- **The `Alarm` bucket of the set `S`**: a key per pair, its value empty (`MustPutAlarm`'s `UnsafePut(Alarm,
v, nil)`). -/
def alarmBk (S : AlarmSet) : backend.BktData :=
  S.foldr (fun p m => m.insert (alarmKey p) []) ∅

theorem alarmBk_nil : alarmBk [] = ∅ := rfl

theorem alarmBk_lookup (S : AlarmSet) (k : GoString) :
    (alarmBk S).lookup k = if ∃ p ∈ S, alarmKey p = k then some [] else none := by
  induction S with
  | nil => simp [alarmBk]
  | cons q S ih =>
    show (GMap.insert (alarmKey q) [] (alarmBk S)).lookup k = _
    by_cases hq : alarmKey q = k
    · rw [← hq, GMap.lookup_insert]
      rw [if_pos ⟨q, List.mem_cons_self .., rfl⟩]
    · rw [GMap.lookup_insert_ne _ _ hq, ih]
      by_cases h : ∃ p ∈ S, alarmKey p = k
      · rw [if_pos h, if_pos (by obtain ⟨p, hp, e⟩ := h; exact ⟨p, List.mem_cons_of_mem _ hp, e⟩)]
      · rw [if_neg h, if_neg]
        rintro ⟨p, hp, e⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hq e
        · exact h ⟨p, hp, e⟩

theorem alarmBk_lookup_key (S : AlarmSet) (p : w64 × w32) :
    (alarmBk S).lookup (alarmKey p) = if p ∈ S then some [] else none := by
  rw [alarmBk_lookup]
  by_cases hp : p ∈ S
  · rw [if_pos ⟨p, hp, rfl⟩, if_pos hp]
  · rw [if_neg, if_neg hp]
    rintro ⟨q, hq, e⟩
    rw [alarmKey_inj e] at hq
    exact hp hq

/-- A bucket entry of `alarmBk S` is a pair's key with the empty value. -/
theorem alarmBk_lookup_some (S : AlarmSet) (k v : GoString)
    (h : (alarmBk S).lookup k = some v) :
    v = [] ∧ alarmKeyDec k ∈ S ∧ alarmKey (alarmKeyDec k) = k := by
  rw [alarmBk_lookup] at h
  split at h
  · rename_i hk
    obtain ⟨p, hp, rfl⟩ := hk
    cases h
    exact ⟨rfl, by rw [alarmKeyDec_key]; exact hp, by rw [alarmKeyDec_key]⟩
  · cases h

theorem alarm_nodup_map_of_inj {α β : Type} (f : α → β) {l : List α} (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx y hy h =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)⟩
    rw [List.mem_map]
    rintro ⟨b, hb, hfb⟩
    exact hl.1 (hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb ▸ hb)

/-- **The pairs a walk of the bucket `alarmBk S` decodes are `S`** (`restore`'s `GetAllAlarms`: a key per
entry, `proto.Unmarshal`), for a walk visiting each entry once (`es`, e.g. `rtForEach`). -/
theorem alarmBk_ents_perm (S : AlarmSet) (hS : S.Nodup) (es : List (GoString × GoString))
    (hes : es.Nodup) (hmem : ∀ k v, (k, v) ∈ es ↔ (alarmBk S).lookup k = some v) :
    (es.map (fun e => alarmKeyDec e.1)).Perm S := by
  apply alarmSet_perm_of_mem _ hS
  · intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (alarmBk_lookup_some S e.1 e.2 ((hmem e.1 e.2).1 he)).2.1
    · intro hp
      refine ⟨(alarmKey p, []), (hmem _ _).2 ?_, alarmKeyDec_key p⟩
      rw [alarmBk_lookup_key, if_pos hp]
  · refine alarm_nodup_map_of_inj _ hes ?_
    intro e1 he1 e2 he2 hd
    have h1 := alarmBk_lookup_some S e1.1 e1.2 ((hmem e1.1 e1.2).1 he1)
    have h2 := alarmBk_lookup_some S e2.1 e2.2 ((hmem e2.1 e2.2).1 he2)
    have hk : e1.1 = e2.1 := by rw [← h1.2.2, ← h2.2.2, hd]
    have hv : e1.2 = e2.2 := by rw [h1.1, h2.1]
    exact Prod.ext hk hv

/-- **What `Get(at)` returns** of the set `S`: every pair for `NONE` (`0`), those of type `at` otherwise
(`alarms.go`'s `Get`). -/
def alarmGetOf (S : AlarmSet) (at' : w32) : AlarmSet :=
  if at' = 0 then S else S.filter (fun p => p.2 = at')

/-- Whether an alarm of type `at` is raised (`len(Get(at)) > 0`, `restoreAlarms`). -/
def alarmHas (S : AlarmSet) (at' : w32) : Bool := S.any (fun p => p.2 = at')

theorem alarmGetOf_nil_iff (S : AlarmSet) (at' : w32) (h : at' ≠ 0) :
    alarmGetOf S at' = [] ↔ alarmHas S at' = false := by
  unfold alarmGetOf alarmHas
  rw [if_neg h, List.filter_eq_nil_iff, List.any_eq_false]

/-- **The set after `Activate(id, at)`** (`addToMap`: the pair added if absent). -/
def alarmRaise (S : AlarmSet) (p : w64 × w32) : AlarmSet :=
  if p ∈ S then S else S ++ [p]

/-- **The set after `Deactivate(id, at)`** (the pair removed). -/
def alarmClear (S : AlarmSet) (p : w64 × w32) : AlarmSet :=
  S.filter (fun q => q ≠ p)

theorem mem_alarmRaise (S : AlarmSet) (p q : w64 × w32) :
    q ∈ alarmRaise S p ↔ q ∈ S ∨ q = p := by
  unfold alarmRaise
  split
  · rename_i hp
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact hp
  · simp

theorem mem_alarmClear (S : AlarmSet) (p q : w64 × w32) :
    q ∈ alarmClear S p ↔ q ∈ S ∧ q ≠ p := by
  unfold alarmClear
  simp

theorem alarmRaise_nodup (S : AlarmSet) (p : w64 × w32) (h : S.Nodup) : (alarmRaise S p).Nodup := by
  unfold alarmRaise
  split
  · exact h
  · rename_i hp
    exact List.nodup_append.2 ⟨h, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb e => by
      rw [List.mem_singleton] at hb; subst hb; subst e; exact hp ha⟩

theorem alarmRaise_of_mem (S : AlarmSet) (p : w64 × w32) (h : p ∈ S) : alarmRaise S p = S := by
  unfold alarmRaise; rw [if_pos h]

theorem alarmClear_of_not_mem (S : AlarmSet) (p : w64 × w32) (h : p ∉ S) : alarmClear S p = S := by
  unfold alarmClear
  apply List.filter_eq_self.2
  intro q hq
  simp only [decide_eq_true_eq]
  rintro rfl
  exact h hq

theorem alarmClear_nodup (S : AlarmSet) (p : w64 × w32) (h : S.Nodup) : (alarmClear S p).Nodup :=
  h.filter _

/-- **The bucket after `Activate`'s write**: the pair's key put, empty. -/
theorem alarmBk_raise (S : AlarmSet) (p : w64 × w32) :
    alarmBk (alarmRaise S p) = (alarmBk S).insert (alarmKey p) [] := by
  apply GMap.ext; intro k
  rw [alarmBk_lookup, GMap.lookup_insert_eq_iff, alarmBk_lookup]
  by_cases hk : alarmKey p = k
  · rw [if_pos hk, if_pos ⟨p, (mem_alarmRaise S p p).2 (Or.inr rfl), hk⟩]
  · rw [if_neg hk]
    congr 1
    apply propext
    constructor
    · rintro ⟨q, hq, e⟩
      rcases (mem_alarmRaise S p q).1 hq with hq | rfl
      · exact ⟨q, hq, e⟩
      · exact absurd e hk
    · rintro ⟨q, hq, e⟩
      exact ⟨q, (mem_alarmRaise S p q).2 (Or.inl hq), e⟩

/-- **The bucket after `Deactivate`'s write**: the pair's key deleted. -/
theorem alarmBk_clear (S : AlarmSet) (p : w64 × w32) :
    alarmBk (alarmClear S p) = (alarmBk S).delete (alarmKey p) := by
  apply GMap.ext; intro k
  rw [alarmBk_lookup, GMap.lookup_delete_iff, alarmBk_lookup]
  by_cases hk : alarmKey p = k
  · rw [if_pos hk, if_neg]
    rintro ⟨q, hq, e⟩
    rw [← hk] at e
    exact ((mem_alarmClear S p q).1 hq).2 (alarmKey_inj e)
  · rw [if_neg hk]
    congr 1
    apply propext
    constructor
    · rintro ⟨q, hq, e⟩
      exact ⟨q, ((mem_alarmClear S p q).1 hq).1, e⟩
    · rintro ⟨q, hq, e⟩
      refine ⟨q, (mem_alarmClear S p q).2 ⟨hq, ?_⟩, e⟩
      rintro rfl
      exact hk e

/-- Permuted sets have the same bucket. -/
theorem alarmBk_perm {S S' : AlarmSet} (h : S.Perm S') : alarmBk S = alarmBk S' := by
  apply GMap.ext; intro k
  rw [alarmBk_lookup, alarmBk_lookup]
  congr 1
  apply propext
  constructor
  · rintro ⟨p, hp, e⟩; exact ⟨p, h.mem_iff.1 hp, e⟩
  · rintro ⟨p, hp, e⟩; exact ⟨p, h.mem_iff.2 hp, e⟩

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

/-- Duplicate-free sets with the same bucket answer `Get` alike, up to order. -/
theorem alarmGetOf_perm_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (hN : S.Nodup) (hN' : S'.Nodup)
    (at' : w32) : (alarmGetOf S at').Perm (alarmGetOf S' at') := by
  have hp := alarmSet_perm_of_mem hN hN' (alarmBk_mem_iff h)
  unfold alarmGetOf
  split
  · exact hp
  · exact hp.filter _

end EtcdGrove
end Perennial
