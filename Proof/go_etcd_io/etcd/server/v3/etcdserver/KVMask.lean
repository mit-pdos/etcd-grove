/-
**The entries the KV fold sees under both masks** (#89 step 3, the pure part, ported 2026-12-23): `AlarmMask`'s
capped mask after the claim mask (`kvMask`) and its laws. On a log where `NOSPACE` is never raised (no alarm request, or
`GET`s and `DEACTIVATE`s only) it is the claim mask: `capMaskFrom_noAlarm` (`AlarmMask.lean`) at the claim-masked log. `kvFold` (`InvRequest.lean`) is over `kvMask`.
Pure. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CappedRefuse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-! ## The two masks composed -/

/-- An entry without data is seen as it is (the capped mask only drops data). -/
theorem capEntry_dataNil (c₀ : w64) (al : AlarmSet) (m : EntryModel) (h : m.data = []) :
    capEntry c₀ al m = m := by
  unfold capEntry
  rw [if_neg (fun hc => hc.2.2.1 h)]

/-- The claim mask leaves the alarm step (a skipped revocation is no alarm request). -/
theorem alarmEntryStep_maskEntry (c₀ c : w64) (al : AlarmSet) (m : EntryModel) :
    alarmEntryStep c₀ al (maskEntry c₀ c m) = alarmEntryStep c₀ al m := by
  classical
  unfold maskEntry
  split
  · rename_i hs
    rw [alarmEntryStep_noData]
    obtain ⟨-, -, -, rq, hd, hk, -⟩ := hs
    refine (alarmEntryStep_of_not_alarm c₀ al m (fun rq' hd' => ?_)).symm
    rw [hd] at hd'; cases hd'; rw [hk]; decide
  · rfl

/-- The claim mask leaves the alarm set. -/
theorem alarmsAfter_claimMaskFrom (c₀ : w64) : ∀ (c : w64) (al : AlarmSet) (L : List EntryModel),
    alarmsAfter c₀ al (claimMaskFrom c₀ c L) = alarmsAfter c₀ al L
  | _, _, [] => rfl
  | c, al, m :: L => by
    show alarmsAfter c₀ (alarmEntryStep c₀ al (maskEntry c₀ c m)) (claimMaskFrom c₀ (claimStep c₀ c m) L) =
      alarmsAfter c₀ (alarmEntryStep c₀ al m) L
    rw [alarmEntryStep_maskEntry, alarmsAfter_claimMaskFrom]

/-- **The entries the KV fold sees** (#89 step 3, coordinator-E's Q1(b)): the claim mask (a superseded
revocation without its data), then the capped mask (while `NOSPACE` is raised, a request the capped applier
refuses without its data). -/
abbrev kvMask (c₀ : w64) (L : List EntryModel) : List EntryModel := capMask c₀ (claimMask c₀ L)

theorem kvMask_snoc (c₀ : w64) (A : List EntryModel) (m : EntryModel) :
    kvMask c₀ (A ++ [m]) =
      kvMask c₀ A ++ [capEntry c₀ (kvAlarms c₀ A) (maskEntry c₀ (claimAfter c₀ (W64 0) A) m)] := by
  show capMaskFrom c₀ [] (claimMaskFrom c₀ (W64 0) (A ++ [m])) = _
  rw [claimMaskFrom_snoc, capMaskFrom_snoc, alarmsAfter_claimMaskFrom]

/-- `kvMask` from the alarm set `al` and the claim `c` (a suffix's, after a prefix). -/
abbrev kvMaskFrom (c₀ : w64) (al : AlarmSet) (c : w64) (L : List EntryModel) : List EntryModel :=
  capMaskFrom c₀ al (claimMaskFrom c₀ c L)

theorem kvMask_append (c₀ : w64) (A B : List EntryModel) :
    kvMask c₀ (A ++ B) = kvMask c₀ A ++ kvMaskFrom c₀ (kvAlarms c₀ A) (claimAfter c₀ (W64 0) A) B := by
  show capMaskFrom c₀ [] (claimMaskFrom c₀ (W64 0) (A ++ B)) = _
  rw [claimMaskFrom_append, capMaskFrom_append, alarmsAfter_claimMaskFrom]

theorem kvMask_claim0 (c₀ : w64) (L : List EntryModel) (h : ∀ m ∈ L, revokesClaim0 m) :
    kvMask c₀ L = capMask c₀ L := by
  show capMaskFrom c₀ [] (claimMaskFrom c₀ (W64 0) L) = _
  rw [claimMaskFrom_claim0 _ _ L h]

theorem kvMask_length (c₀ : w64) (L : List EntryModel) : (kvMask c₀ L).length = L.length := by
  show (capMaskFrom c₀ [] (claimMaskFrom c₀ (W64 0) L)).length = _
  rw [capMaskFrom_length, claimMaskFrom_length]

theorem kvMask_prefix (c₀ : w64) {A B : List EntryModel} (h : A <+: B) : kvMask c₀ A <+: kvMask c₀ B :=
  capMaskFrom_prefix c₀ [] (claimMaskFrom_prefix c₀ (W64 0) h)

/-- A per-entry property of the log that entries without data have holds of the entries the fold sees. -/
theorem kvMask_forall {c₀ : w64} {L : List EntryModel} {P : EntryModel → Prop}
    (hP : ∀ m ∈ L, P m) (h0 : ∀ m ∈ L, P { m with data := [] }) : ∀ m ∈ kvMask c₀ L, P m :=
  capMaskFrom_forall (claimMaskFrom_forall hP h0)
    (claimMaskFrom_forall (P := fun m => P { m with data := [] }) h0 h0)

theorem kvMaskFrom_forall {c₀ : w64} {al : AlarmSet} {c : w64} {L : List EntryModel} {P : EntryModel → Prop}
    (hP : ∀ m ∈ L, P m) (h0 : ∀ m ∈ L, P { m with data := [] }) : ∀ m ∈ kvMaskFrom c₀ al c L, P m :=
  capMaskFrom_forall (claimMaskFrom_forall hP h0)
    (claimMaskFrom_forall (P := fun m => P { m with data := [] }) h0 h0)

/-- An entry the fold sees is an entry of the log, or one with its data dropped. -/
theorem mem_kvMask {c₀ : w64} {L : List EntryModel} {m : EntryModel} (h : m ∈ kvMask c₀ L) :
    m ∈ L ∨ ∃ m' ∈ L, m = { m' with data := [] } :=
  kvMask_forall (P := fun x => x ∈ L ∨ ∃ m' ∈ L, x = { m' with data := [] })
    (fun _ hx => .inl hx) (fun x hx => .inr ⟨x, hx, rfl⟩) m h

/-- On a log without alarm requests the fold sees the claim mask's entries. -/
theorem capMaskFrom_inert (c₀ : w64) (al : AlarmSet) (L : List EntryModel)
    (h : ∀ m ∈ L, ∀ al', alarmEntryStep c₀ al' m = al') (hal : alarmHas al alarmTyNoSpace = false) :
    capMaskFrom c₀ al L = L := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    show capEntry c₀ al m :: capMaskFrom c₀ (alarmEntryStep c₀ al m) L = m :: L
    rw [capEntry_noAlarm c₀ al m hal, h m (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem kvMask_noAlarmEntry (c₀ : w64) (L : List EntryModel) (h : noAlarmEntry L) :
    kvMask c₀ L = claimMask c₀ L := by
  refine capMaskFrom_inert c₀ [] _ (fun m hm al' => ?_) rfl
  rcases mem_claimMaskFrom hm with hm | ⟨m', -, rfl⟩
  · exact alarmEntryStep_of_not_alarm c₀ al' m (h m hm)
  · exact alarmEntryStep_noData c₀ al' m'

theorem noAuthEnable_kvMask {c₀ : w64} {A : List EntryModel} (h : noAuthEnable c₀ A) :
    noAuthEnable c₀ (kvMask c₀ A) :=
  kvMask_forall (P := fun m => ∀ rq, m.typ = W32 0 → m.data ≠ [] → apply.irrDecode m.data = some rq →
      uint.Z c₀ < uint.Z m.index → apply.dispatchKind rq ≠ .authEnable) h
    (fun _ _ _ _ hd => absurd rfl hd)

theorem noAdminAbove_kvMask {c₀ : w64} {A : List EntryModel} (h : noAdminAbove c₀ A) :
    noAdminAbove c₀ (kvMask c₀ A) :=
  kvMask_forall (P := fun m => ∀ rq, m.typ = W32 0 → m.data ≠ [] → apply.irrDecode m.data = some rq →
      uint.Z c₀ < uint.Z m.index → authOffKind (apply.dispatchKind rq) = false) h
    (fun _ _ _ _ hd => absurd rfl hd)

/-! ## Which entries the cap drops -/

/-- **The entry the fold sees, by cases**: the entry itself, or, while `NOSPACE` is raised, a normal entry with data
above `c₀` whose request the capped applier refuses, without its data. -/
theorem capEntry_cases (c₀ : w64) (al : AlarmSet) (e : EntryModel) :
    capEntry c₀ al e = e ∨
      ((alarmHas al alarmTyNoSpace = true ∧ e.typ = W32 0 ∧ e.data ≠ [] ∧ uint.Z c₀ < uint.Z e.index ∧
        ∃ rq, apply.irrDecode e.data = some rq ∧ apply.cappedRefuses rq = true) ∧
        capEntry c₀ al e = { e with data := [] }) := by
  classical
  unfold capEntry
  split
  · rename_i h; exact .inr ⟨h, rfl⟩
  · exact .inl rfl

/-- An entry without data, a configuration change or an entry whose request is no write is seen as it is. -/
theorem capEntry_nonwrite (c₀ : w64) (al : AlarmSet) (e : EntryModel)
    (h : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq, apply.irrDecode e.data = some rq →
      ¬ writeKind (apply.dispatchKind rq)) :
    capEntry c₀ al e = e := by
  rcases capEntry_cases c₀ al e with h' | ⟨⟨-, ht, hd, -, rq, hdec, hr⟩, -⟩
  · exact h'
  · rcases h with h | h | h
    · exact absurd h hd
    · exact absurd ht h
    · exact absurd (apply.writeKind_of_cappedRefuses hr) (h rq hdec)

/-- A request of no write kind is never capped. -/
theorem capEntry_of_nonwrite (c₀ : w64) (al : AlarmSet) {e : EntryModel} {rq : apply.IRRModel}
    (hdec : apply.irrDecode e.data = some rq) (hnw : ¬ writeKind (apply.dispatchKind rq)) :
    capEntry c₀ al e = e :=
  capEntry_nonwrite c₀ al e (Or.inr (Or.inr fun rq' h' => by rw [hdec] at h'; cases h'; exact hnw))

/-- An entry whose request the capped applier does not refuse is seen as it is. -/
theorem capEntry_of_dec (c₀ : w64) (al : AlarmSet) {e : EntryModel} {rq : apply.IRRModel}
    (hdec : apply.irrDecode e.data = some rq) (hr : apply.cappedRefuses rq = false) :
    capEntry c₀ al e = e := by
  rcases capEntry_cases c₀ al e with h | ⟨⟨-, -, -, -, rq', hd', hr'⟩, -⟩
  · exact h
  · rw [hdec] at hd'; cases hd'; rw [hr] at hr'; cases hr'

/-! ## The alarm set along the log -/

/-- **An alarm entry above `c₀` steps the alarm set by its request** (`alarmEntryStep`). -/
theorem kvAlarms_snoc_alarm (c₀ : w64) (L : List EntryModel) (m : EntryModel) {rq : apply.IRRModel}
    {a : apply.AlarmModel} (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .alarm) (ha : rq.alarm = some a) (hi : uint.Z c₀ < uint.Z m.index) :
    kvAlarms c₀ (L ++ [m]) = alarmReqApply (kvAlarms c₀ L) a := by
  unfold kvAlarms
  rw [alarmsAfter_snoc]
  unfold alarmEntryStep
  rw [if_pos ⟨ht, hd, hi⟩]
  simp only [hdec, hk, ha, ↓reduceIte]

/-- An entry at or below `c₀` keeps the alarm set (`shouldApplyV3` false). -/
theorem kvAlarms_snoc_le (c₀ : w64) (L : List EntryModel) (m : EntryModel)
    (hi : ¬ uint.Z c₀ < uint.Z m.index) : kvAlarms c₀ (L ++ [m]) = kvAlarms c₀ L := by
  unfold kvAlarms
  rw [alarmsAfter_snoc]
  unfold alarmEntryStep
  rw [if_neg (fun h => hi h.2.2)]

/-- **The alarm set holds `NOSPACE` only** along a log whose alarm requests are admitted (`apply.alarmKindOk`: only
`NOSPACE` is ever raised), from a set that holds only `NOSPACE`. -/
theorem alarmsAfter_noSpaceOnly (c₀ : w64) (al : AlarmSet) (L : List EntryModel)
    (h : ∀ m ∈ L, m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
      apply.dispatchKind rq = .alarm → apply.alarmKindOk rq)
    (h0 : ∀ p ∈ al, p.2 = alarmTyNoSpace) :
    ∀ p ∈ alarmsAfter c₀ al L, p.2 = alarmTyNoSpace := by
  induction L generalizing al with
  | nil => exact h0
  | cons m L ih =>
    show ∀ p ∈ alarmsAfter c₀ (alarmEntryStep c₀ al m) L, p.2 = alarmTyNoSpace
    refine ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) ?_
    unfold alarmEntryStep
    split
    · rename_i hc
      split
      · rename_i rq hd
        split
        · rename_i hk
          split
          · rename_i a ha
            obtain ⟨-, -, -, a', ha', hact⟩ := h m (List.mem_cons_self ..) hc.1 hc.2.1 rq hd hk
            rw [ha] at ha'; cases ha'
            exact apply.alarmReqApply_noSpace hact h0
          · exact h0
        · exact h0
      · exact h0
    · exact h0

/-- A set holding `NOSPACE` only has no `CORRUPT`. -/
theorem alarmHas_corrupt_of_noSpaceOnly {S : AlarmSet} (h : ∀ p ∈ S, p.2 = alarmTyNoSpace) :
    alarmHas S alarmTyCorrupt = false := by
  unfold alarmHas
  rw [List.any_eq_false]
  intro p hp
  rw [h p hp]; decide

/-! ## The alarm set of a plain log -/

/-- A plain entry's alarm request is an admitted one. -/
theorem plainEntryM_alarm {lm : lease.Mode} {m : EntryModel} (h : plainEntryM lm m) :
    m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq = .alarm →
      apply.alarmKindOk rq := by
  intro ht hd rq hrq hk
  rcases h ht hd rq hrq with h | h | h | h | h | h
  · have := (plainReqL_facts lm rq h).2.2; rw [hk] at this; simp [putgetKind] at this
  · rw [h.1.1] at hk; cases hk
  · rw [h.2.1] at hk; cases hk
  · rw [h.2.1] at hk; cases hk
  · rw [h.1] at hk; cases hk
  · exact h

/-- **A plain log's alarm set holds `NOSPACE` only**, so its chain is never the corrupt one. -/
theorem kvAlarms_noSpaceOnly {lm : lease.Mode} (c₀ : w64) {L : List EntryModel} (h : plainLogM lm L) :
    ∀ p ∈ kvAlarms c₀ L, p.2 = alarmTyNoSpace :=
  alarmsAfter_noSpaceOnly c₀ [] L (fun m hm => plainEntryM_alarm (h m hm)) (fun _ h => by cases h)

/-- **The entries the fold sees of a plain log are plain** (#89 step 3: both masks only drop data). -/
theorem plainLogM_kvMask {lm : lease.Mode} (c₀ : w64) {L : List EntryModel} (h : plainLogM lm L) :
    plainLogM lm (kvMask c₀ L) :=
  kvMask_forall h (fun _ _ _ hd => absurd rfl hd)

end pure

end EtcdGrove
end Perennial
