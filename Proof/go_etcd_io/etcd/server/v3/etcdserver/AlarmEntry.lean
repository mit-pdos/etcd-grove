/-
**The alarm request, purely** (`irrAlarm am`, `InvProposer.lean`): `&pb.InternalRaftRequest{Alarm: r}` for `r` holding
`am` (its `Action`, `Alarm` and `MemberID`), `apply.irrEmpty` with the one field, as the auth requests'
(`AuthEntry.lean`). `EtcdServer.Alarm`'s spec takes `raftRequest` on it as the contract `authRaftOk`
(`reqPropOk` admits the alarm requests of `alarmKindOk`, `rqOk .alarm`, `apply/Chain.lean`: a `GET`, `ACTIVATE` of `NOSPACE`,
`DEACTIVATE`; the contract covers any).
`alarmMemsOk`: the members a reply holds. Lean-first (no Rocq counterpart); #89 step 5 (2026-12-10), piece H (2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthEntry
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- The apply layer's model of a decoded alarm request. -/
def alarmModelOf (q : EtcdPb.AlarmReqC) : apply.AlarmModel := ⟨q.action, q.alarm, q.memberID⟩

/-- **The members a reply to `am` holds, at the alarm set `S` the request met** (`apply/backend.go:109-136`): exactly
`apply.alarmReplyOf am S`, in some order (`Get` ranges over a map), of a set holding only `NOSPACE` alarms. So a `GET` lists
the raised alarms of its type, and a `DEACTIVATE` its own pair if it was raised, else nothing. -/
def alarmMemsOk (am : apply.AlarmModel) (S : AlarmSet) (ms : List EtcdPb.AlarmMemC) : Prop :=
  ms.Perm ((apply.alarmReplyOf am S).map alarmMemOf) ∧ ∀ p ∈ S, p.2 = alarmTyNoSpace

/-- **The members of a reply are all `NOSPACE`**, of an admitted request at a set of `NOSPACE` alarms. -/
theorem alarmMemsOk.noSpace {am : apply.AlarmModel} {S : AlarmSet} {ms : List EtcdPb.AlarmMemC}
    (h : alarmMemsOk am S ms) (ha : apply.alarmActOk am) : ∀ m ∈ ms, m.alarm = alarmTyNoSpace := by
  obtain ⟨hp, hS⟩ := h
  intro m hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hm)
  show p.2 = alarmTyNoSpace
  unfold apply.alarmReplyOf at hp
  split at hp
  · unfold alarmGetOf at hp
    split at hp
    · exact hS p hp
    · exact hS p (List.mem_filter.mp hp).1
  · split at hp
    · rename_i hg hact
      rcases ha with h | ⟨-, h⟩ | h
      · exact absurd h hg
      · rw [List.mem_singleton.mp hp]; exact h
      · rw [h] at hact; exact absurd hact (by decide)
    · split at hp
      · rename_i hmem
        rw [List.mem_singleton.mp hp]; exact hS _ hmem
      · cases hp

/-- An alarm request with no unknown fields is small. -/
theorem alarmReqSize_lt (q : EtcdPb.AlarmReqC) (h : q.uf = []) : EtcdPb.alarmReqSize q < EtcdPb.reqSizeMax := by
  unfold EtcdPb.alarmReqSize EtcdPb.reqSizeMax
  have h1 := EtcdPb.varSize_le (W64 (sint.Z q.action))
  have h2 := EtcdPb.varSize_le q.memberID
  have h3 := EtcdPb.varSize_le (W64 (sint.Z q.alarm))
  rw [h]; simp only [List.length_nil]
  omega

end EtcdGrove
end Perennial
