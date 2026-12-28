/-
**The apply thread's chain after one more entry** (#89 step 3): the laws of `kvChainAt` (`InvRequest.lean`: the
start's chain, capped while the log has raised a `NOSPACE` alarm, `uberApplier.restoreAlarms`,
`server/etcdserver/apply/uber_applier.go`) at the log extended by an entry. Pure. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- An entry that keeps the alarm set keeps the chain. -/
theorem kvChainAt_snoc_of_keep (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (h : alarmEntryStep γk.c0 (kvAlarms γk.c0 L) m = kvAlarms γk.c0 L) :
    kvChainAt γk (L ++ [m]) = kvChainAt γk L := by
  unfold kvChainAt kvAlarms at *
  rw [alarmsAfter_snoc, h]

/-- An entry with no alarm request keeps the chain (a conf change, an empty entry, a request of another kind). -/
theorem kvChainAt_snoc_noAlarm (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (h : m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq ≠ .alarm) :
    kvChainAt γk (L ++ [m]) = kvChainAt γk L :=
  kvChainAt_snoc_of_keep γk L m (alarmEntryStep_noAlarm γk.c0 _ m h)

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

/-- **The chain `restoreAlarms` rebuilds** from a set of `NOSPACE` alarms, the log's, is the log's chain. -/
theorem kvChainAt_restored (γk : KVNames) (L : List EntryModel) {on : Bool} {c₀ : w64} (hc : γk.c0 = c₀)
    (hch : γk.ch0 = apply.alarmChain on false false) (hns : ∀ p ∈ kvAlarms c₀ L, p.2 = alarmTyNoSpace) :
    apply.alarmChain on (alarmHas (kvAlarms c₀ L) alarmTyNoSpace) (alarmHas (kvAlarms c₀ L) alarmTyCorrupt) =
      kvChainAt γk L := by
  subst hc
  rw [kvChainAt_alarmChain γk L hch, alarmHas_corrupt_of_noSpaceOnly hns]

end pure

end EtcdGrove
end Perennial
