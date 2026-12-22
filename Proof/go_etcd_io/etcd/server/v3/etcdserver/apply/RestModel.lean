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

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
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

/-- **What `dispatch(rq, v3)` does to the rest buckets and the members** (see the file header):
the cluster version's and the member attributes' requests (`dispatch`'s first two cases, in its
order: `dispatchKind`); nothing else (the writers it does not reach take `AEnv.RW`). -/
def restAfter [GooseExts] (rq : IRRModel) (v3 : Bool) (r : RestM) : RestM :=
  match rq.clusterVersionSet with
  | some v => restSetVersion v3 v r
  | none =>
    match rq.clusterMemberAttrSet with
    | some a => restUpdateAttrs v3 a r
    | none => r

/-- A request of another kind leaves them. -/
theorem restAfter_other [GooseExts] (rq : IRRModel) (v3 : Bool) (r : RestM)
    (h1 : rq.clusterVersionSet = none) (h2 : rq.clusterMemberAttrSet = none) :
    restAfter rq v3 r = r := by
  unfold restAfter; rw [h1, h2]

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
