/-
**The raised alarms in the server's KV fold, as a mask of the entries the fold sees** (#89 step 3's pure
vocabulary, i89d4-alarm, 2026-12-10; coordinator-E's ruling Q1 (b) on #89, 7594403037, from the spike
`i89d4-spike/2026-12-10`'s `SpikeAlarm.lean`). The lease-primary claim's pattern (`claimMask`, lease timing S5
stage B): the fold keeps its base chain and sees an entry the capped applier refuses as the same entry
without data, on which `kvEntryOn` changes nothing; the alarm set the mask reads is its own fold over the log
(`kvAlarms`). Step 3 composes the mask after `claimMask` in `kvFold` (the two commute: the claim masks
revocations and counts `LeasePrimary` entries, the cap masks puts, grants and transactions with a put and
counts `Alarm` entries) and proves the apply thread's bridge (`kvEntryOn` at `alarmChain on (alarmHas S
NOSPACE) _` is the base chain's on the masked entry), which needs `chainStep`'s capped arm on
`cappedRejectsRq` (G2). Nothing here is used yet.

What Go does (etcd at the pin, `server/etcdserver/apply/`): `uberApplier.dispatch` applies an alarm request
only above the consistent index (`shouldApplyV3`, `uber_applier.go:126`), through the chain, which refuses
nothing of it (`needAdminPermission` is false for it, `auth.go:244`; neither the capped nor the corrupt applier
overrides `Alarm`); `applierV3backend.Alarm` (`backend.go:109-136`): `ACTIVATE` of a type other than `NONE`
adds the pair (`AlarmStore.Activate`, `addToMap`: if absent), `DEACTIVATE` removes it, `GET` and any other
action change nothing; then `uberApplier.Alarm` re-selects the chain from the store (`restoreAlarms`,
`uber_applier.go:70-80,214-221`). The capped applier (`capped.go:26-41`) refuses a `Put`, a `LeaseGrant`, and
a `Txn` whose `Cost` is positive, which (G3, without overflow) is a put anywhere in it
(`storage/quota.go:136-174`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModelDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmSet

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

/-! ## What the capped applier refuses (step 3 moves these into `apply/Chain.lean`) -/

namespace apply

mutual
/-- A put anywhere in the operation (a nested transaction's both branches). -/
def txnOpHasPut : TxnOp → Bool
  | .put .. => true
  | .putKeep .. => true
  | .putIgnVal .. => true
  | .txn _ ts es => txnOpsHasPut ts || txnOpsHasPut es
  | _ => false
/-- A put anywhere in the operations. -/
def txnOpsHasPut : List TxnOp → Bool
  | [] => false
  | o :: os => txnOpHasPut o || txnOpsHasPut os
end

/-- A put anywhere in the transaction, either branch (SpecPlan's `IrrOp.cappedRefused`, its txn arm). -/
def txnHasPut (t : TxnModel) : Bool := txnOpsHasPut t.thenOps || txnOpsHasPut t.elseOps

/-- **What the capped applier refuses** (`capped.go`): a put, a grant, a transaction with a put (SpecPlan
`IrrOp.cappedRefused`). Step 3: replaces `cappedRejects (dispatchKind rq)` and the nondeterministic txn arm in
`chainStep`/`chainLog`/`chainTable`, once `Cost.spec`'s post is exact (step 2, G3). -/
def cappedRejectsRq (rq : IRRModel) : Bool :=
  cappedRejects (dispatchKind rq) ||
    (decide (dispatchKind rq = .txn) && (rq.txn.map txnHasPut).getD false)

theorem cappedRejectsRq_of_kind {rq : IRRModel} (h : cappedRejects (dispatchKind rq) = true) :
    cappedRejectsRq rq = true := by
  unfold cappedRejectsRq; rw [h]

end apply

section pure
variable [GooseExts]

/-! ## The alarm set's fold over the log -/

/-- `pb.AlarmRequest_ACTIVATE`, `pb.AlarmRequest_DEACTIVATE`. -/
def alarmActActivate : w32 := W32 1
def alarmActDeactivate : w32 := W32 2
/-- `pb.AlarmType_NOSPACE`, `pb.AlarmType_CORRUPT`. -/
def alarmTyNoSpace : w32 := W32 1
def alarmTyCorrupt : w32 := W32 2

/-- **An alarm request's effect on the set** (`applierV3backend.Alarm`): `ACTIVATE` of a type other than
`NONE` raises the pair (`alarmRaise`); `DEACTIVATE` clears it (`alarmClear`); `GET` and any other action
nothing. -/
def alarmReqApply (al : AlarmSet) (a : apply.AlarmModel) : AlarmSet :=
  if a.action = alarmActActivate then
    (if a.alarm = W32 0 then al else alarmRaise al (a.memberID, a.alarm))
  else if a.action = alarmActDeactivate then alarmClear al (a.memberID, a.alarm)
  else al

/-- **An entry's effect on the alarm set**: a normal entry with data above `c₀` (`shouldApplyV3`) that
decodes to a request `dispatch` sends to `Alarm` (`apply.dispatchKind`: the request's first set field in
`dispatch`'s order). -/
def alarmEntryStep (c₀ : w64) (al : AlarmSet) (m : EntryModel) : AlarmSet :=
  if m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z c₀ < uint.Z m.index then
    match apply.irrDecode m.data with
    | some rq =>
      if apply.dispatchKind rq = .alarm then
        match rq.alarm with
        | some a => alarmReqApply al a
        | none => al
      else al
    | none => al
  else al

/-- **The alarm set after `L`**, from `al`. -/
def alarmsAfter (c₀ : w64) (al : AlarmSet) (L : List EntryModel) : AlarmSet :=
  L.foldl (alarmEntryStep c₀) al

/-- **The alarm set of the log `L`** (the cluster starts with none: every `KVNames` is built at the empty
start; a member's restart image holds `kvAlarms c₀ (A.take ci)` in its `Alarm` bucket, `alarmBk`, step 4). -/
abbrev kvAlarms (c₀ : w64) (L : List EntryModel) : AlarmSet := alarmsAfter c₀ [] L

theorem alarmsAfter_nil (c₀ : w64) (al : AlarmSet) : alarmsAfter c₀ al [] = al := rfl

theorem alarmsAfter_append (c₀ : w64) (al : AlarmSet) (A B : List EntryModel) :
    alarmsAfter c₀ al (A ++ B) = alarmsAfter c₀ (alarmsAfter c₀ al A) B := by
  unfold alarmsAfter; exact List.foldl_append

theorem alarmsAfter_snoc (c₀ : w64) (al : AlarmSet) (A : List EntryModel) (m : EntryModel) :
    alarmsAfter c₀ al (A ++ [m]) = alarmEntryStep c₀ (alarmsAfter c₀ al A) m := by
  rw [alarmsAfter_append]; rfl

theorem alarmReqStep_nodup (al : AlarmSet) (a : apply.AlarmModel) (h : al.Nodup) :
    (alarmReqApply al a).Nodup := by
  unfold alarmReqApply
  split
  · split
    · exact h
    · exact alarmRaise_nodup _ _ h
  · split
    · exact alarmClear_nodup _ _ h
    · exact h

theorem alarmEntryStep_nodup (c₀ : w64) (al : AlarmSet) (m : EntryModel) (h : al.Nodup) :
    (alarmEntryStep c₀ al m).Nodup := by
  unfold alarmEntryStep
  split
  · split
    · split
      · split
        · exact alarmReqStep_nodup _ _ h
        · exact h
      · exact h
    · exact h
  · exact h

/-- **The fold's set has no duplicate** (what the store's model and `alarmBk` take). -/
theorem alarmsAfter_nodup (c₀ : w64) (al : AlarmSet) (L : List EntryModel) (h : al.Nodup) :
    (alarmsAfter c₀ al L).Nodup := by
  induction L generalizing al with
  | nil => exact h
  | cons m L ih => exact ih _ (alarmEntryStep_nodup c₀ al m h)

theorem kvAlarms_nodup (c₀ : w64) (L : List EntryModel) : (kvAlarms c₀ L).Nodup :=
  alarmsAfter_nodup c₀ [] L List.nodup_nil

/-- An entry that is not an alarm request leaves the set. -/
theorem alarmEntryStep_of_not_alarm (c₀ : w64) (al : AlarmSet) (m : EntryModel)
    (h : ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq ≠ .alarm) :
    alarmEntryStep c₀ al m = al := by
  unfold alarmEntryStep
  split
  · split
    · rename_i rq hd
      rw [if_neg (h rq hd)]
    · rfl
  · rfl

/-- An entry without data leaves the set (a masked entry, either mask). -/
theorem alarmEntryStep_noData (c₀ : w64) (al : AlarmSet) (m : EntryModel) :
    alarmEntryStep c₀ al { m with data := [] } = al := by
  unfold alarmEntryStep
  rw [if_neg (fun h => h.2.1 rfl)]

/-! ## The capped mask -/

open Classical in
/-- **The entry the fold sees for `m` at the alarm set `al`**: `m` without its data if a `NOSPACE` alarm is
raised and `m` is a normal entry with data above `c₀` decoding to a request the capped applier refuses
(`cappedRejectsRq`); else `m`. (A refused entry changes neither the auth state, nor the log, nor the lease
table: as an entry without data.) -/
def capEntry (c₀ : w64) (al : AlarmSet) (m : EntryModel) : EntryModel :=
  if alarmHas al alarmTyNoSpace = true ∧ m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z c₀ < uint.Z m.index ∧
      ∃ rq, apply.irrDecode m.data = some rq ∧ apply.cappedRejectsRq rq = true then
    { m with data := [] }
  else m

/-- **The entries the fold sees**, from the alarm set `al`. -/
def capMaskFrom (c₀ : w64) : AlarmSet → List EntryModel → List EntryModel
  | _, [] => []
  | al, m :: L => capEntry c₀ al m :: capMaskFrom c₀ (alarmEntryStep c₀ al m) L

/-- **The entries the fold sees** of the log `L` from the start (no alarm). -/
abbrev capMask (c₀ : w64) (L : List EntryModel) : List EntryModel := capMaskFrom c₀ [] L

theorem capMaskFrom_append (c₀ : w64) (al : AlarmSet) (A B : List EntryModel) :
    capMaskFrom c₀ al (A ++ B) = capMaskFrom c₀ al A ++ capMaskFrom c₀ (alarmsAfter c₀ al A) B := by
  induction A generalizing al with
  | nil => rfl
  | cons m A ih =>
    show capEntry c₀ al m :: capMaskFrom c₀ (alarmEntryStep c₀ al m) (A ++ B) = _
    rw [ih]; rfl

theorem capMaskFrom_snoc (c₀ : w64) (al : AlarmSet) (A : List EntryModel) (m : EntryModel) :
    capMaskFrom c₀ al (A ++ [m]) = capMaskFrom c₀ al A ++ [capEntry c₀ (alarmsAfter c₀ al A) m] := by
  rw [capMaskFrom_append]; rfl

theorem capMaskFrom_length (c₀ : w64) (al : AlarmSet) (L : List EntryModel) :
    (capMaskFrom c₀ al L).length = L.length := by
  induction L generalizing al with
  | nil => rfl
  | cons m L ih => simp only [capMaskFrom, List.length_cons, ih]

theorem capMaskFrom_prefix (c₀ : w64) (al : AlarmSet) {A B : List EntryModel} (h : A <+: B) :
    capMaskFrom c₀ al A <+: capMaskFrom c₀ al B := by
  obtain ⟨C, rfl⟩ := h
  rw [capMaskFrom_append]; exact List.prefix_append _ _

/-- An entry the fold sees is an entry of the log, or one with its data dropped. -/
theorem mem_capMaskFrom {c₀ : w64} {al : AlarmSet} {L : List EntryModel} {m : EntryModel}
    (h : m ∈ capMaskFrom c₀ al L) : m ∈ L ∨ ∃ m' ∈ L, m = { m' with data := [] } := by
  classical
  induction L generalizing al with
  | nil => cases h
  | cons x L ih =>
    simp only [capMaskFrom, List.mem_cons] at h
    rcases h with rfl | h
    · unfold capEntry
      split
      · exact .inr ⟨x, List.mem_cons_self .., rfl⟩
      · exact .inl (List.mem_cons_self ..)
    · rcases ih h with h | ⟨m', hm', rfl⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨m', List.mem_cons_of_mem _ hm', rfl⟩

/-- A per-entry property of the log that entries without data have holds of the entries the fold sees. -/
theorem capMaskFrom_forall {c₀ : w64} {al : AlarmSet} {L : List EntryModel} {P : EntryModel → Prop}
    (hP : ∀ m ∈ L, P m) (h0 : ∀ m ∈ L, P { m with data := [] }) :
    ∀ m ∈ capMaskFrom c₀ al L, P m := by
  intro m hm
  rcases mem_capMaskFrom hm with h | ⟨m', hm', rfl⟩
  · exact hP m h
  · exact h0 m' hm'

/-- With no `NOSPACE` alarm raised, the entry is seen as it is. -/
theorem capEntry_noAlarm (c₀ : w64) (al : AlarmSet) (m : EntryModel)
    (h : alarmHas al alarmTyNoSpace = false) : capEntry c₀ al m = m := by
  unfold capEntry; simp [h]

/-- An entry the capped applier does not refuse is seen as it is. -/
theorem capEntry_of_not_rejected (c₀ : w64) (al : AlarmSet) (m : EntryModel)
    (h : ∀ rq, apply.irrDecode m.data = some rq → apply.cappedRejectsRq rq = false) :
    capEntry c₀ al m = m := by
  unfold capEntry
  rw [if_neg]
  rintro ⟨-, -, -, -, rq, hd, hr⟩
  rw [h rq hd] at hr
  cases hr

/-- **No `NOSPACE` alarm along the log: the mask is the identity** (today's logs: no alarm entry at all,
`kvAlarms` empty, `capMask_noAlarmEntry`). -/
theorem capMaskFrom_noAlarm (c₀ : w64) (al : AlarmSet) (L : List EntryModel)
    (h : ∀ A B, L = A ++ B → alarmHas (alarmsAfter c₀ al A) alarmTyNoSpace = false) :
    capMaskFrom c₀ al L = L := by
  induction L generalizing al with
  | nil => rfl
  | cons m L ih =>
    show capEntry c₀ al m :: capMaskFrom c₀ (alarmEntryStep c₀ al m) L = m :: L
    rw [capEntry_noAlarm c₀ al m (h [] (m :: L) rfl)]
    congr 1
    apply ih
    intro A B hL
    have := h (m :: A) B (by rw [hL]; rfl)
    exact this

/-- No entry of the log is an alarm request. -/
def noAlarmEntry (L : List EntryModel) : Prop :=
  ∀ m ∈ L, ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq ≠ .alarm

theorem alarmsAfter_noAlarmEntry (c₀ : w64) (al : AlarmSet) (L : List EntryModel)
    (h : noAlarmEntry L) : alarmsAfter c₀ al L = al := by
  induction L generalizing al with
  | nil => rfl
  | cons m L ih =>
    show alarmsAfter c₀ (alarmEntryStep c₀ al m) L = al
    rw [alarmEntryStep_of_not_alarm c₀ al m (h m (List.mem_cons_self ..))]
    exact ih al (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem alarmHas_nil (at' : w32) : alarmHas [] at' = false := rfl

/-- **On a log without alarm requests the fold sees the log itself** (every log the invariant admits today:
`rqOk .alarm` is `False`), and its alarm set is empty. -/
theorem capMask_noAlarmEntry (c₀ : w64) (L : List EntryModel) (h : noAlarmEntry L) :
    capMask c₀ L = L ∧ kvAlarms c₀ L = [] := by
  refine ⟨capMaskFrom_noAlarm c₀ [] L (fun A B hL => ?_), alarmsAfter_noAlarmEntry c₀ [] L h⟩
  rw [alarmsAfter_noAlarmEntry c₀ [] A (fun x hx => h x (by rw [hL]; exact List.mem_append_left _ hx))]
  rfl

/-- **The masked fold**: the base chain's fold of the entries the fold sees (step 3's `kvFold` composes it after
`claimMask`). -/
def kvRaftOfOnCap (c₀ : w64) (ch : apply.Chain) (s₀ : OnState) (L : List EntryModel) : OnState :=
  kvRaftOfOn c₀ ch s₀ (capMask c₀ L)

theorem kvRaftOfOnCap_append (c₀ : w64) (ch : apply.Chain) (s₀ : OnState) (A B : List EntryModel) :
    kvRaftOfOnCap c₀ ch s₀ (A ++ B) =
      kvRaftOfOn c₀ ch (kvRaftOfOnCap c₀ ch s₀ A) (capMaskFrom c₀ (kvAlarms c₀ A) B) := by
  unfold kvRaftOfOnCap capMask
  rw [capMaskFrom_append, kvRaftOfOn_append]

theorem kvRaftOfOnCap_snoc (c₀ : w64) (ch : apply.Chain) (s₀ : OnState) (A : List EntryModel)
    (m : EntryModel) :
    kvRaftOfOnCap c₀ ch s₀ (A ++ [m]) =
      kvEntryOn c₀ ch (kvRaftOfOnCap c₀ ch s₀ A) (capEntry c₀ (kvAlarms c₀ A) m) := by
  rw [kvRaftOfOnCap_append]; rfl

theorem kvRaftOfOnCap_noAlarmEntry (c₀ : w64) (ch : apply.Chain) (s₀ : OnState) (L : List EntryModel)
    (h : noAlarmEntry L) : kvRaftOfOnCap c₀ ch s₀ L = kvRaftOfOn c₀ ch s₀ L := by
  unfold kvRaftOfOnCap; rw [(capMask_noAlarmEntry c₀ L h).1]

/-! ## The proposers' side (step 3's `rqOk .alarm`) -/

/-- **The alarm requests the server proposes** (step 3's `rqOk .alarm`, today `False`): `ACTIVATE` of
`NOSPACE` only (the quota alarmer's and `applyEntryNormal`'s, `v3rpc/quota.go:43-49`,
`server.go:2017-2038`; no verified proposer deactivates). -/
def alarmRqOk (rq : apply.IRRModel) : Prop :=
  ∃ a, rq.alarm = some a ∧ a.action = alarmActActivate ∧ a.alarm = alarmTyNoSpace

/-- An admitted alarm request raises its member's `NOSPACE` alarm. -/
theorem alarmReqStep_of_ok (al : AlarmSet) (a : apply.AlarmModel) (ha : a.action = alarmActActivate)
    (ht : a.alarm = alarmTyNoSpace) : alarmReqApply al a = alarmRaise al (a.memberID, alarmTyNoSpace) := by
  unfold alarmReqApply
  rw [if_pos ha, ht, if_neg (by decide)]

theorem alarmHas_raise_noSpace (al : AlarmSet) (id : w64) :
    alarmHas (alarmRaise al (id, alarmTyNoSpace)) alarmTyNoSpace = true := by
  unfold alarmHas
  rw [List.any_eq_true]
  exact ⟨(id, alarmTyNoSpace), (mem_alarmRaise al _ _).2 (Or.inr rfl), by simp⟩

end pure

end EtcdGrove
end Perennial
