/-
**The apply thread's chain after a committed log** (#89 step 3, the pure part, ported 2026-12-23): `kvChainAt`, the
start's chain wrapped in the capped applier while the log has raised a `NOSPACE` alarm
(`uberApplier.restoreAlarms`, `server/etcdserver/apply/uber_applier.go`), its laws, and that neither mask changes the
fold's auth state. The apply thread's invariant pins its chain at `γk.ch0` until alarms can be proposed.
Pure. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVMask
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **The apply thread's chain after the committed log `L`** (#89 step 3, P1; §4 a9): the start's chain, wrapped
in `capped` while `L` has raised a `NOSPACE` alarm (`uberApplier.restoreAlarms`, `uber_applier.go:74-84`: the
capped applier over the base chain; `CORRUPT` is never raised by the logs the invariant admits). Every instance
starts at `ch0 = alarmChain on false false`, where this is `alarmChain on (alarmHas … NOSPACE) false`
(`kvChainAt_alarmChain`). -/
def kvChainAt (γk : KVNames) (L : List EntryModel) : apply.Chain :=
  if alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace then .capped γk.ch0 else γk.ch0

/-- At the empty log the chain is the start's. -/
@[simp] theorem kvChainAt_nil (γk : KVNames) : kvChainAt γk [] = γk.ch0 := rfl

/-- The chain's auth mode is the start's (the capped layer has none). -/
@[simp] theorem kvChainAt_authOn (γk : KVNames) (L : List EntryModel) :
    (kvChainAt γk L).authOn = γk.ch0.authOn := by
  unfold kvChainAt; split <;> rfl

/-- With no `NOSPACE` alarm raised after `L`, the chain is the start's. -/
theorem kvChainAt_noAlarm (γk : KVNames) (L : List EntryModel)
    (h : alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace = false) : kvChainAt γk L = γk.ch0 := by
  unfold kvChainAt; rw [h]; rfl

/-- At a start chain `alarmChain on false false` (every instance's), the chain is `restoreAlarms`' of the
alarm set after `L`. -/
theorem kvChainAt_alarmChain (γk : KVNames) (L : List EntryModel) {on : Bool}
    (h : γk.ch0 = apply.alarmChain on false false) :
    kvChainAt γk L = apply.alarmChain on (alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace) false := by
  unfold kvChainAt; rw [h]
  cases alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace <;> simp [apply.alarmChain]

/-- An entry that keeps the alarm set keeps the chain. -/
theorem kvChainAt_snoc_of_keep (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (h : alarmEntryStep γk.c0 (kvAlarms γk.c0 L) m = kvAlarms γk.c0 L) :
    kvChainAt γk (L ++ [m]) = kvChainAt γk L := by
  unfold kvChainAt kvAlarms at *
  rw [alarmsAfter_snoc, h]

/-- An entry whose alarm requests are `GET`s keeps the chain (`uberApplier.Alarm` restores the alarms only after an
`ACTIVATE` or a `DEACTIVATE`). -/
theorem kvChainAt_snoc_getOnly (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (h : m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq = .alarm →
      apply.alarmGetKindOk rq) :
    kvChainAt γk (L ++ [m]) = kvChainAt γk L :=
  kvChainAt_snoc_of_keep γk L m (alarmEntryStep_getOnly γk.c0 _ m h)

/-- **The chain after an alarm entry** (#89 step 3 P3, `kvChainAt_snoc` for an alarm entry): at a start chain
`alarmChain on false false`, `restoreAlarms`' chain of the alarm set the entry's request leaves (`uberApplier.Alarm`,
`uber_applier.go:227-235`), when that set raises no `CORRUPT`. -/
theorem kvChainAt_snoc_alarm (γk : KVNames) (L : List EntryModel) (m : EntryModel) {rq : apply.IRRModel}
    {a : apply.AlarmModel} {on : Bool} (hch : γk.ch0 = apply.alarmChain on false false)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .alarm) (ha : rq.alarm = some a) (hi : uint.Z γk.c0 < uint.Z m.index)
    (hcr : alarmHas (alarmReqApply (kvAlarms γk.c0 L) a) alarmTyCorrupt = false) :
    kvChainAt γk (L ++ [m]) = apply.alarmChain on (alarmHas (alarmReqApply (kvAlarms γk.c0 L) a) alarmTyNoSpace)
      (alarmHas (alarmReqApply (kvAlarms γk.c0 L) a) alarmTyCorrupt) := by
  rw [kvChainAt_alarmChain γk _ hch, kvAlarms_snoc_alarm γk.c0 L m ht hd hdec hk ha hi, hcr]

/-- On a log whose alarm requests are `GET`s the chain is the start's. -/
theorem kvChainAt_getLog (γk : KVNames) {L : List EntryModel} (h : alarmGetLog L) : kvChainAt γk L = γk.ch0 :=
  kvChainAt_noAlarm γk L (by rw [kvAlarms_getLog γk.c0 h]; rfl)

/-- A plain log of the mode `on`'s alarm requests are `GET`s. -/
theorem alarmGetLog_plainOn {lm : lease.Mode} {L : List EntryModel} (h : plainLogOn lm L) : alarmGetLog L := by
  intro m hm ht hd rq hrq hk
  rcases h m hm ht hd rq hrq with ((h | h | h | h | h) | h) | h | h
  · have := (plainReqL_facts lm rq h).2.2; rw [hk] at this; simp [putgetKind] at this
  · rw [h.2.1] at hk; cases hk
  · rw [h.2.1] at hk; cases hk
  · rw [h.1] at hk; cases hk
  · exact h
  · have := h.1; unfold apply.adminKindOk at this; rw [hk] at this; exact this.elim
  · rw [h.1.1] at hk; cases hk
  · have := h.1; unfold apply.authQueryOf at this; rw [hk] at this; simp at this

/-- **The capped-masked log's auth state is the log's** (#89 step 3: a refused request is no admin step). -/
theorem kvRaftOfOn_capMaskFrom_fst (c₀ : w64) (ch : apply.Chain) :
    ∀ (al : AlarmSet) (L : List EntryModel) (s t : OnState), s.1 = t.1 →
      (kvRaftOfOn c₀ ch s (capMaskFrom c₀ al L)).1 = (kvRaftOfOn c₀ ch t L).1
  | _, [], _, _, h => h
  | al, m :: L, s, t, h => by
    classical
    show (kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s (capEntry c₀ al m))
        (capMaskFrom c₀ (alarmEntryStep c₀ al m) L)).1 = (kvRaftOfOn c₀ ch (kvEntryOn c₀ ch t m) L).1
    apply kvRaftOfOn_capMaskFrom_fst c₀ ch
    unfold capEntry
    split
    · rename_i hc
      obtain ⟨-, -, -, -, rq, hdec, hr⟩ := hc
      have hna : ¬ admEntry c₀ t.1 m := by
        rintro ⟨-, -, rq', hdec', -, hka, -⟩
        rw [hdec] at hdec'; cases hdec'
        rcases apply.writeKind_of_cappedRejectsRq hr with k | k | k | k | k <;> rw [k] at hka <;>
          simp [adminDispatchKind] at hka
      rw [kvEntryOn_noData _ _ _ _ rfl, kvEntryOn_fst_of_not_adm _ _ _ _ hna, h]
    · exact kvEntryOn_fst_congr c₀ ch s t m h

/-- **The fold's auth state over the entries it sees is the log's** (both masks). -/
theorem kvRaftOfOn_kvMask_fst (c₀ : w64) (ch : apply.Chain) (L : List EntryModel) (s t : OnState)
    (h : s.1 = t.1) : (kvRaftOfOn c₀ ch s (kvMask c₀ L)).1 = (kvRaftOfOn c₀ ch t L).1 :=
  (kvRaftOfOn_capMaskFrom_fst c₀ ch [] _ s s rfl).trans (kvRaftOfOn_claimMaskFrom_fst c₀ ch _ L s t h)

end pure

end EtcdGrove
end Perennial
