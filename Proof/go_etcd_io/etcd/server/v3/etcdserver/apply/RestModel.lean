/-
**The rest buckets and the cluster's members, as the apply thread writes them** (D22, 2026-10-23:
the backend over every bucket; `notes/decisions.md`, "D22c decided" and "D22 the backend over
every bucket carried out"). Lean-first (no Rocq counterpart).

The backend tracks its rest buckets (`backend.BParams.RB`, `mvcc.restBuckets`: the lessor's, the
alarm store's, the auth store's and the membership's) in a ghost variable whose client half
(`backend.rbOwn`) a put in, delete from, creation or deletion of one needs. The apply thread holds
it with the cluster's in-memory members (`membership.clusterMem`): `RestM`, a pure record, and the
environment's `AEnv.RO` its resource. Of the writers the apply path reaches:

* the cluster's `SetVersion(ver, onSet, v3)` (`ClusterVersionSet`): with `v3`,
  `cluster/clusterVersion := ver.String()` (`schema.MustSaveClusterVersionToBackend`), `ver` the
  version `semver.MustParse` parsed from the request's `Ver` (`semver.parse Ver = some ver`), so
  the value is `semverNorm Ver` (`restSetVersion`);
* the cluster's `UpdateAttributes(id, attr, v3)` (`ClusterMemberAttrSet`): for a member of the
  in-memory list, its attributes replaced in memory (whatever `v3`) and, with `v3`, the member
  saved (`members/<id> := json(member)`, `MustSaveMemberToBackend`: the **in-memory** member,
  exception 7, which is why the in-memory list is part of the state); another id is excluded by
  the contract's member premise (in Go: a removed member's a warning, neither a panic; the server
  removes no member);
* the server's `applyConfChange` (`AddNode`, `RemoveNode`: `ccRest`, server-level).

The writers the workload does not reach (the alarm store's `Activate`/`Deactivate`, the auth
store's writes, the lessor's `Grant`/`Checkpoint`, the cluster's `SetDowngradeInfo`) take the
environment's write right `AEnv.RW` instead, which leaves `RO`'s state alone: the server's,
`srvRestRWH`, is never lent (their requests are not admitted: `rqOk`).

`memberEnc` is an opaque pure function, named in one writer's statement (`json.Marshal` of a
member); `semverNorm` (`semver.MustParse(v).String()`) is `semver.render` of `semver.parse v` (B7,
2026-12-04: until then opaque, `notes/axiom-review/semver-parse.md`); `memberKey`, `schema.BackendMemberKey`'s
hex id, is `types.idStr`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.MemberModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberEnc
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDStr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmSet

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-! ## An alarm request's effect on the alarm set (#89 step 3 P2: moved here from `AlarmMask.lean`) -/

/-- `pb.AlarmRequest_ACTIVATE`, `pb.AlarmRequest_DEACTIVATE` (`api/etcdserverpb/rpc.pb.go`). -/
def alarmActActivate : w32 := W32 1
def alarmActDeactivate : w32 := W32 2
/-- `pb.AlarmType_NOSPACE`, `pb.AlarmType_CORRUPT`. -/
def alarmTyNoSpace : w32 := W32 1
def alarmTyCorrupt : w32 := W32 2

/-- **An alarm request's effect on the set** (`applierV3backend.Alarm`, `apply/backend.go:109-136`):
`ACTIVATE` of a type other than `NONE` raises the pair (`alarmRaise`); `DEACTIVATE` clears it
(`alarmClear`); `GET` and any other action nothing. -/
def alarmReqApply (al : AlarmSet) (a : apply.AlarmModel) : AlarmSet :=
  if a.action = alarmActActivate then
    (if a.alarm = W32 0 then al else alarmRaise al (a.memberID, a.alarm))
  else if a.action = alarmActDeactivate then alarmClear al (a.memberID, a.alarm)
  else al

theorem alarmReqApply_other (S : AlarmSet) (a : apply.AlarmModel) (h1 : a.action ≠ alarmActActivate)
    (h2 : a.action ≠ alarmActDeactivate) : alarmReqApply S a = S := by
  unfold alarmReqApply; rw [if_neg h1, if_neg h2]

theorem alarmReqApply_none (S : AlarmSet) (a : apply.AlarmModel) (h1 : a.action = alarmActActivate)
    (h0 : a.alarm = W32 0) : alarmReqApply S a = S := by
  unfold alarmReqApply; rw [if_pos h1, if_pos h0]

theorem alarmReqApply_act (S : AlarmSet) (a : apply.AlarmModel) (h1 : a.action = alarmActActivate)
    (h0 : a.alarm ≠ W32 0) : alarmReqApply S a = alarmRaise S (a.memberID, a.alarm) := by
  unfold alarmReqApply; rw [if_pos h1, if_neg h0]

theorem alarmReqApply_deact (S : AlarmSet) (a : apply.AlarmModel) (h1 : a.action = alarmActDeactivate) :
    alarmReqApply S a = alarmClear S (a.memberID, a.alarm) := by
  unfold alarmReqApply; rw [if_neg (by rw [h1]; decide), if_pos h1]

theorem alarmReqApply_nodup (S : AlarmSet) (a : apply.AlarmModel) (h : S.Nodup) : (alarmReqApply S a).Nodup := by
  unfold alarmReqApply
  split
  · split
    · exact h
    · exact alarmRaise_nodup _ _ h
  · split
    · exact alarmClear_nodup _ _ h
    · exact h

/-- **Every alarm of the set is `NOSPACE`** (#89): the alarms a deployment of ours may raise. -/
def CorruptionCheck.noSpaceOnly (al : AlarmSet) : Prop := ∀ p ∈ al, p.2 = alarmTyNoSpace

theorem CorruptionCheck.noSpaceOnly_nil : CorruptionCheck.noSpaceOnly [] := by intro p hp; cases hp

/-- A `NOSPACE` alarm raised, or any alarm cleared, keeps the set `NOSPACE` only. -/
theorem CorruptionCheck.noSpaceOnly.raise {S : AlarmSet} (h : CorruptionCheck.noSpaceOnly S) (id : w64) :
    CorruptionCheck.noSpaceOnly (alarmRaise S (id, alarmTyNoSpace)) := by
  intro p hp
  rcases (mem_alarmRaise _ _ _).1 hp with hp | rfl
  · exact h p hp
  · rfl

theorem CorruptionCheck.noSpaceOnly.clear {S : AlarmSet} (h : CorruptionCheck.noSpaceOnly S) (q : w64 × w32) :
    CorruptionCheck.noSpaceOnly (alarmClear S q) := fun p hp => h p ((mem_alarmClear _ _ _).1 hp).1

namespace apply

/-- **The rest buckets and the cluster's in-memory members** (see the file header): each rest
bucket's contents (absent if absent: `backend.rbData`'s value) and the cluster's member list. -/
structure RestM where
  bk : GMap GoString backend.BktData
  mem : GMap w64 MemberM

/-- **`schema.BackendMemberKey(id)`**: a member's key in `members`, `[]byte(id.String())`
(`server/storage/schema/bucket.go:106-108`), its id in hex (`types.idStr`, `ID.String`'s
`strconv.FormatUint(uint64(i), 16)`, `client/pkg/types/id.go:27-29`). (2026-11-20: until then
opaque, with `memberKey_inj` an axiom.) -/
def memberKey (id : w64) : GoString := types.idStr id

/-- **Distinct ids, distinct keys** (2026-11-04, the restart plan's R2b-3d gap 3; proved 2026-11-20
from `types.idStr_inj`, a trust-boundary axiom on the opaque `memberKey` until then). -/
theorem memberKey_inj (a b : w64) (h : memberKey a = memberKey b) : a = b :=
  types.idStr_inj a b h

/-- **`json.Marshal(m)` of a member** (`MustSaveMemberToBackend`'s value): `membership.memberEncB` at
the member's own peer-URL nil-ness (`peerNil`, which `membership.memberAt` ties to its slice). Opaque
until B3 (2026-12-04, coordinator-E #50 7419009237); `memberEncB` is checked against real
`encoding/json` (`examples/axiomcx/memberencnil`, `TestMemberEncBDiff`). -/
def memberEnc [GooseExts] (mm : MemberM) : GoString := membership.memberEncB mm.peerNil mm

/- `memberEnc_id_learner` (equal encodings, equal ids and learner flags), a trust-boundary axiom here
from 2026-11-04 to 2026-12-04, is the theorem `apply.memberEnc_id_learner_holds` (`MemberRoundTrip.lean`,
from the round trip `membership.memRunT_encB`). -/

/-- **`semver.MustParse(v).String()`**: the cluster version `SetVersion` saves for the request's
version `v` (its `String()` normalizes it; `[]` if `v` does not parse: no caller reaches it,
`MustParse` panics). (B7, 2026-12-04: until then opaque.) -/
def semverNorm [GooseExts] (v : GoString) : GoString := ((semver.parse v).map semver.render).getD []

/-- The `cluster` bucket's version key (`schema.ClusterClusterVersionKeyName`). -/
def clusterVersionKey [GooseExts] : GoString := go!"clusterVersion"

/-- **The tracked buckets `bk` hold a cluster version** (#102 item 11, 2026-12-22): the `cluster` bucket has the key
`clusterVersion`, so `ClusterVersionFromBackend` over them does not answer nil. No committed entry deletes the key
(`clusterVerIn_restModelAt`). -/
def clusterVerIn [GooseExts] (bk : GMap GoString backend.BktData) : Prop :=
  ((backend.bktOf bk go!"cluster").lookup clusterVersionKey).isSome = true

/-- It is a fact of the `cluster` bucket. -/
theorem clusterVerIn_congr [GooseExts] {bk bk' : GMap GoString backend.BktData}
    (h : bk'.lookup go!"cluster" = bk.lookup go!"cluster") (hv : clusterVerIn bk) : clusterVerIn bk' := by
  unfold clusterVerIn backend.bktOf at *
  rw [h]; exact hv

/-- `n/k := v` in the tracked buckets `bk` (the bucket created if absent; D43 M5b′, 2026-10-26: the
member backend's contracts' effect). -/
def bkPut (bk : GMap GoString backend.BktData) (n k v : GoString) : GMap GoString backend.BktData :=
  bk.insert n (((bk.lookup n).getD ∅).insert k v)

/-- A member saved leaves the cluster version. -/
theorem clusterVerIn_putMembers [GooseExts] (bk : GMap GoString backend.BktData) (k v : GoString)
    (h : clusterVerIn bk) : clusterVerIn (bkPut bk go!"members" k v) :=
  clusterVerIn_congr (GMap.lookup_insert_ne _ _ (by decide)) h

/-- `delete(n, k)` in the tracked buckets `bk` (the bucket created empty if absent; D43 M5b′). -/
def bkDel (bk : GMap GoString backend.BktData) (n k : GoString) : GMap GoString backend.BktData :=
  bk.insert n (((bk.lookup n).getD ∅).delete k)

/-- `n/k := v` in the rest buckets (the bucket created if absent). -/
def RestM.putIn (r : RestM) (n k v : GoString) : RestM :=
  { r with bk := r.bk.insert n (((r.bk.lookup n).getD ∅).insert k v) }

/-- `delete(n, k)` in the rest buckets (D43 M5b′, 2026-10-26: `MustDeleteMemberFromBackend`'s;
the bucket created empty if absent, as `putIn`). -/
def RestM.delIn (r : RestM) (n k : GoString) : RestM :=
  { r with bk := r.bk.insert n (((r.bk.lookup n).getD ∅).delete k) }

theorem RestM.putIn_bk (r : RestM) (n k v : GoString) : (r.putIn n k v).bk = bkPut r.bk n k v :=
  rfl

theorem RestM.delIn_bk (r : RestM) (n k : GoString) : (r.delIn n k).bk = bkDel r.bk n k := rfl

theorem RestM.putIn_mem (r : RestM) (n k v : GoString) : (r.putIn n k v).mem = r.mem := rfl

theorem RestM.delIn_mem (r : RestM) (n k : GoString) : (r.delIn n k).mem = r.mem := rfl

/-- **`SetVersion` of the version `MustParse(s)`** (see the file header). -/
def restSetVersion [GooseExts] (v3 : Bool) (s : GoString) (r : RestM) : RestM :=
  if v3 then r.putIn go!"cluster" clusterVersionKey (semverNorm s) else r

/-- A version saved is in the buckets. -/
theorem clusterVerIn_restSetVersion [GooseExts] (s : GoString) (r : RestM) :
    clusterVerIn (restSetVersion true s r).bk := by
  unfold clusterVerIn backend.bktOf restSetVersion
  rw [if_pos rfl, RestM.putIn_bk]
  unfold bkPut
  rw [GMap.lookup_insert, Option.getD_some, GMap.lookup_insert]
  rfl

/-- A member with the attributes `a`. -/
def MemberM.withAttrs (m : MemberM) (a : MemberAttrModel) : MemberM :=
  { m with name := a.name, clientURLs := a.clientURLs }

/-- **`UpdateAttributes(a.memberID, a, v3)`** (see the file header). -/
def restUpdateAttrs [GooseExts] (v3 : Bool) (a : MemberAttrModel) (r : RestM) : RestM :=
  match r.mem.lookup a.memberID with
  | none => r
  | some m =>
    let r1 : RestM := { r with mem := r.mem.insert a.memberID (m.withAttrs a) }
    if v3 then r1.putIn go!"members" (memberKey a.memberID) (memberEnc (m.withAttrs a)) else r1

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
`dispatch` sends to `Alarm` (`dispatchKind`).

`Apply` skips a request that also has a field without side effect (`noSideEffect`: a range, a user or role get, the auth
status) when nobody waits for it (`apply.go:51`), which this function does not model: it applies the alarm. No request in
the log is so mixed: `rqOk`'s alarm arm (`alarmKindOk`) asks `noSideEffect rq = false`, and etcd's proposers send the alarm
alone. (Found by the review of `bootstrap.wp_proofRestart`, 2026-12-24.) -/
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

/-- **What `dispatch(rq, v3)` does to the rest buckets and the members** (see the file header):
the cluster version's and the member attributes' requests (`dispatch`'s first two cases, in its
order: `dispatchKind`), and (#89 step 3 P2, a1) with `v3` an alarm request's write of the alarm
bucket (`restAlarmOf`); nothing else (the writers it does not reach take `AEnv.RW`). -/
def restAfter [GooseExts] (rq : IRRModel) (v3 : Bool) (r : RestM) : RestM :=
  match rq.clusterVersionSet with
  | some v => restSetVersion v3 v r
  | none =>
    match rq.clusterMemberAttrSet with
    | some a => restUpdateAttrs v3 a r
    | none => restAlarmOf rq v3 r

/-- A request of another kind leaves them. -/
theorem restAfter_other [GooseExts] (rq : IRRModel) (v3 : Bool) (r : RestM)
    (h1 : rq.clusterVersionSet = none) (h2 : rq.clusterMemberAttrSet = none)
    (h3 : dispatchKind rq ≠ .alarm) :
    restAfter rq v3 r = r := by
  unfold restAfter; rw [h1, h2]; exact restAlarmOf_other rq v3 r h3

/-- Without `v3` only the cluster's requests write (`dispatch`'s first `switch`). -/
theorem restAfter_noAlarm_noV3 [GooseExts] (rq : IRRModel) (r : RestM)
    (h1 : rq.clusterVersionSet = none) (h2 : rq.clusterMemberAttrSet = none) :
    restAfter rq false r = r := by
  unfold restAfter; rw [h1, h2]; exact restAlarmOf_noV3 rq r

theorem dispatchKind_alarm_cluster {rq : IRRModel} (h : dispatchKind rq = .alarm) :
    rq.clusterVersionSet = none ∧ rq.clusterMemberAttrSet = none := by
  constructor
  · cases e : rq.clusterVersionSet
    · rfl
    · simp [dispatchKind, e] at h
  · cases e : rq.clusterMemberAttrSet
    · rfl
    · cases e' : rq.clusterVersionSet <;> simp [dispatchKind, e, e'] at h

/-- **An alarm request with `v3`** writes the alarm bucket (`restAlarm`). -/
theorem restAfter_alarm [GooseExts] (rq : IRRModel) (a : AlarmModel) (r : RestM)
    (h : dispatchKind rq = .alarm) (ha : rq.alarm = some a) :
    restAfter rq true r = restAlarm a r := by
  obtain ⟨h1, h2⟩ := dispatchKind_alarm_cluster h
  unfold restAfter restAlarmOf; rw [h1, h2]; simp only
  rw [if_pos (by simp [h]), ha]

/-- **A cluster method's request** (`ClusterVersionSet`, `ClusterMemberAttrSet`,
`DowngradeInfoSet`), as a value. -/
inductive ClusterReq where
  | ver (v : GoString)
  | attr (a : MemberAttrModel)
  | dg (d : DowngradeModel)

/-- What a cluster method does to `RestM` (`DowngradeInfoSet` writes through `AEnv.RW`). -/
def ClusterReq.eff [GooseExts] : ClusterReq → Bool → RestM → RestM
  | .ver v, v3, r => restSetVersion v3 v r
  | .attr a, v3, r => restUpdateAttrs v3 a r
  | .dg _, _, r => r

/-- The method a cluster request is for. -/
def ClusterReq.method [GooseExts] : ClusterReq → GoString
  | .ver _ => go!"ClusterVersionSet"
  | .attr _ => go!"ClusterMemberAttrSet"
  | .dg _ => go!"DowngradeInfoSet"

end apply

-- (D67 lead 24) moved here unchanged from `InvRest.lean`, so that `apply.isCluster` can name the cluster's buckets.
/-- The membership buckets `MustReadMembersFromBackend` reads: `members`, `members_removed`. -/
def membership.memberBkts [GooseExts] (n : GoString) : Prop :=
  n = go!"members" ∨ n = go!"members_removed"
/-- The buckets `RaftCluster.Recover` reads (`UnsafeLoad`): the members' and `cluster`. -/
def membership.clusterBkts [GooseExts] (n : GoString) : Prop :=
  membership.memberBkts n ∨ n = go!"cluster"

end EtcdGrove
end Perennial
