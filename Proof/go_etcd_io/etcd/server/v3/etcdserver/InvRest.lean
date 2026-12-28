/-
**The rest buckets at the applied log** (D22, 2026-10-23: the backend over every bucket;
`notes/decisions.md`, "D22c decided" and "D22 the backend over every bucket carried out").
Lean-first (no Rocq counterpart).

The backend tracks etcd's rest buckets (`mvcc.restBuckets`; `KBReal.P`'s `RB`): a put in, delete
from, creation or deletion of one needs the client's half of them (`backend.rbOwn`). The server's
apply thread holds it with the cluster's in-memory member list (option (i) of "D22c decided":
`membership.clusterMem`, exception 7) at their **model of the applied log** (`restModel`), the
environment's `AEnv.RO` (`srvRestOwn`):

* `restBoot bootLog`: what `bootstrap` and `NewServer`'s constructors leave on a fresh data
  directory: every rest bucket empty but `auth`, which holds the revision `1` (`authBoot`,
  `NewAuthStore`'s `commitRevision`); the in-memory members the boot log's (`memBoot`: the
  members whose JSON the bootstrap entries' contexts are, each keyed by and with its entry's node
  as its id, `ccMemberAt`; 2026-11-02, the backend-auth-split stage);
* `restEntry c0 m`: a normal entry's request through `dispatch` (`apply.restAfter`: the cluster
  version and the member attributes), with `v3` iff above `c0`; a conf change through
  `applyConfChange` (`ccRest`: with `v3`, a validated `AddNode` saves the context's member, a
  validated `RemoveNode` deletes the member and records its removal);
* `restModel c0 bootLog L`: their fold over the raft log `L` from `restBoot bootLog`.

It is a function of the log and of cluster-wide values (`c0`, the boot log): every member's
apply thread computes the same buckets, which is what a snapshot's image carries
(`InvImage.lean`'s `bkRestAt`). Nothing else writes them: the stores' other writers take the
environment's write right `AEnv.RW` (`srvRestRW`: the same half, which the apply thread never
lends), and the workload admits none of their requests (`apply.rqOk`, `plainCover`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTagWriter
public import Proof.unicode.utf8.Valid
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedTable
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestModel
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.IdleRead
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

/-! ## The membership's model -/


/-- A peer URL some member of `mems` (each member's peer URLs and learner flag) has. -/
def membership.urlTaken (mems : GMap w64 (List GoString × Bool)) (u : GoString) : Prop :=
  ∃ k x, mems !! k = some x ∧ u ∈ x.1

/-- **A conf change's context is a promotion** (route B, 2026-11-25): `IsPromote` of what it
unmarshals to (`ccContextOf`), `false` if it does not unmarshal. -/
def membership.ccIsPromote (ctx : List w8) : Bool :=
  match membership.ccContextOf ctx with
  | some (_, b) => b
  | none => false

theorem membership.ccIsPromote_of (ctx : List w8) (i : w64) (b : Bool)
    (h : membership.ccContextOf ctx = some (i, b)) : membership.ccIsPromote ctx = b := by
  unfold membership.ccIsPromote; rw [h]

/-- Validation against the live and removed member buckets before the entry.
    The deployment sets MaxLearners to one in both serverConfig and Join.
    The log policy separately checks the wire type, ID and role. On update
    the member may keep its own URLs but cannot take another member's. -/
def membership.ccValidM [GooseExts] (mems : GMap w64 (List GoString × Bool)) (rmv : GMap w64 Bool) (m : ConfChangeM) : Prop :=
  (rmv !! m.nodeId).getD false = false ∧
  (if m.type = W32 0 then
      (if membership.ccIsPromote m.context then ∃ pus, mems !! m.nodeId = some (pus, true)
      else mems !! m.nodeId = none ∧
        ∀ u, u ∈ (membership.ccMemberOf m.context).peerURLs → ¬ membership.urlTaken mems u)
    else if m.type = W32 1 then (mems !! m.nodeId).isSome = true
    else if m.type = W32 2 then
      (mems !! m.nodeId).isSome = true ∧
        ∀ u, u ∈ (membership.ccMemberOf m.context).peerURLs →
          ¬ membership.urlTaken (mems.delete m.nodeId) u
    else m.type = W32 3 ∧
      (if membership.ccIsPromote m.context then ∃ pus, mems !! m.nodeId = some (pus, true)
       else mems !! m.nodeId = none ∧
         (∀ u, u ∈ (membership.ccMemberOf m.context).peerURLs → ¬ membership.urlTaken mems u) ∧
         ((membership.ccMemberOf m.context).isLearner = true →
           ∀ k pus, mems !! k ≠ some (pus, true))))

/-- The ids whose keys (`memberKey`) are among `ks` (each key a member's key at most once:
`memberKey_inj`). -/
def membership.keyIds (ks : List GoString) : List w64 :=
  ks.filterMap fun k => if h : ∃ id, apply.memberKey id = k then some (Classical.choose h) else none

theorem membership.mem_keyIds (ks : List GoString) (id : w64) (h : apply.memberKey id ∈ ks) :
    id ∈ membership.keyIds ks := by
  unfold membership.keyIds
  rw [List.mem_filterMap]
  have he : ∃ id', apply.memberKey id' = apply.memberKey id := ⟨id, rfl⟩
  refine ⟨apply.memberKey id, h, ?_⟩
  rw [dif_pos he]
  exact congrArg some (apply.memberKey_inj _ _ (Classical.choose_spec he))

/-- **A members bucket's records, decoded** (B3, 2026-12-04): each id whose key (`memberKey id`)
holds a value, with the peer URLs and learner flag `memDecodeT` decodes the value to from the member
`Member{ID: id}` (`readMembersFromBackend`'s `&Member{ID: memberID}`, URL slices nil); no entry where
the value does not decode. Keys that are no member's key are dropped (`membersDecode` excludes them). -/
def membership.membersMap (mem : backend.BktData) : GMap w64 (List GoString × Bool) :=
  ⟨fun id => (mem.lookup (apply.memberKey id)).bind fun v =>
      (membership.memDecodeT ⟨id, [], false, [], [], true⟩ v).map fun st =>
        (st.m.peerURLs, st.m.isLearner),
   by
    obtain ⟨l, hl⟩ := mem.finite
    refine ⟨membership.keyIds l, fun id h => membership.mem_keyIds l id (hl _ ?_)⟩
    cases e : mem.lookup (apply.memberKey id) with
    | none => rw [e] at h; simp at h
    | some _ => rfl⟩

/-- **A removed-members bucket's ids** (B3, 2026-12-04): `true` at each id whose key it holds. -/
def membership.removedMap (rm : backend.BktData) : GMap w64 Bool :=
  ⟨fun id => if (rm.lookup (apply.memberKey id)).isSome then some true else none,
   by
    obtain ⟨l, hl⟩ := rm.finite
    refine ⟨membership.keyIds l, fun id h => membership.mem_keyIds l id (hl _ ?_)⟩
    by_cases e : (rm.lookup (apply.memberKey id)).isSome = true
    · exact e
    · rw [if_neg e] at h; simp at h⟩

/-- **The members and the removed members the `members` and `members_removed` buckets decode to**
(D43 M5b′, 2026-10-26, the user's decision; a function of the two buckets only since 2026-11-03, the
user's (A), `notes/lease-grant-plan.md`, "Plumbing": `readMembersFromBackend`,
`server/storage/schema/membership.go:97-117` at the pin `6b942d23f`, reads no other bucket; an absent
bucket reads empty): `MustReadMembersFromBackend`'s answer -- each member's id (its key,
`snapshotmeta.MustParseMemberID`) with the peer URLs and (route B, 2026-11-25) the `IsLearner` flag
its JSON value unmarshals to (`membersMap`), and the ids under `members_removed` (`removedMap`) -- as
its read contract states it (`schema.membershipBackend.MustReadMembersFromBackend.spec`). Opaque until
B3 (2026-12-04, coordinator-E #50 7419009237): now the decoder's fold, so `membersOfBk_empty` and the
removed-map part of `membersOf_decode` are theorems. It is meant only for buckets `membersDecode`
admits (every key a member's canonical key), the read's premise: `MustParseMemberID` would also parse
a non-canonical hex key, which this drops. -/
def membership.membersOf [GooseExts] (bm br : Option backend.BktData) :
    GMap w64 (List GoString × Bool) × GMap w64 Bool :=
  (membership.membersMap (bm.getD ∅), membership.removedMap (br.getD ∅))

/-- **What the tracked buckets `bk` decode to** (`membersOf` of their `members` and
`members_removed` buckets; until 2026-11-03 itself opaque over the whole map). -/
def membership.membersOfBk [GooseExts] (bk : GMap GoString backend.BktData) :
    GMap w64 (List GoString × Bool) × GMap w64 Bool :=
  membership.membersOf (bk.lookup go!"members") (bk.lookup go!"members_removed")

open Classical in
/-- **`ValidateConfigurationChange`'s verdict with `shouldApplyV3`** (D43 M5b′, 2026-10-26, the
user's decision: defined, until then opaque): `ccValidM` of what the backend's read returns at the
tracked buckets `bk` (`membersOfBk`); `true` when it returns `nil`. -/
def membership.ccValidOn [GooseExts] (bk : GMap GoString backend.BktData) (m : ConfChangeM) : Bool :=
  decide (membership.ccValidM (membership.membersOfBk bk).1 (membership.membersOfBk bk).2 m)

/-- **Buckets with no records decode to no members** (2026-10-31, the user's decision; a trust-boundary
axiom on the opaque `membersOf` until B3, 2026-12-04, now a theorem of the fold).
`readMembersFromBackend` (`server/storage/schema/membership.go:97-117` at the pin `6b942d23f`) makes
both maps and writes them only in the `UnsafeForEach` callbacks over the `members` and
`members_removed` buckets, so over buckets with no keys (or absent ones, which read empty) it returns
two empty maps and no error. What makes a fresh backend's first boot `AddNode` validate
(`ccValidOn_boot`). -/
theorem membership.membersOfBk_empty [GooseExts] (bm br : Option backend.BktData)
    (hm : bm.getD ∅ = ∅) (hr : br.getD ∅ = ∅) :
    membership.membersOf bm br = (∅, ∅) := by
  unfold membership.membersOf
  rw [hm, hr]
  exact Prod.ext (GMap.ext fun _ => rfl) (GMap.ext fun _ => rfl)

/- `membership.membersOf_decode` (buckets the apply thread wrote decode to the members it wrote), a
trust-boundary axiom here from 2026-11-04 to 2026-12-04, is the theorem `membership.membersOf_decode_holds`
(`MemberRoundTrip.lean`, from the round trip `membership.memDecodeT_encB`). -/

/-- **The removed members read are the removed keys' ids** (B3, 2026-12-04: `membersOf_decode`'s third
conjunct until then, a theorem of the fold): `readMembersFromBackend` sets `removed[id] = true` for
each key of `members_removed`. -/
theorem membership.membersOf_decodeRm [GooseExts] (bm br : Option backend.BktData) (rs : List w64)
    (hr : ∀ k, ((br.getD ∅).lookup k).isSome = true ↔ ∃ id ∈ rs, k = apply.memberKey id) :
    ∀ id, (membership.membersOf bm br).2 !! id = if id ∈ rs then some true else none := by
  intro id
  show (if ((br.getD ∅).lookup (apply.memberKey id)).isSome then some true else none) = _
  have hiff : ((br.getD ∅).lookup (apply.memberKey id)).isSome = true ↔ id ∈ rs := by
    rw [hr]
    constructor
    · rintro ⟨id', hid', he⟩
      rw [apply.memberKey_inj _ _ he]; exact hid'
    · intro h; exact ⟨id, h, rfl⟩
  by_cases h : id ∈ rs
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun e => h (hiff.mp e)), if_neg h]

-- (D67 lead 24) `membership.memberBkts`/`clusterBkts` moved to `apply/RestModel.lean`, unchanged.
/-- The auth buckets (`auth`, `authUsers`, `authRoles`: schema's `Auth`, `AuthUsers`, `AuthRoles`),
which `NewAuthStore` creates and the auth store's `Recover` reads (2026-11-02, the
backend-auth-split stage). -/
def auth.authBkts [GooseExts] (n : GoString) : Prop :=
  n = go!"auth" ∨ n = go!"authUsers" ∨ n = go!"authRoles"

/-- **The buckets of the rest resource's part in the mode `M`** (the auth-on snapshot plan's Prove
step, P5, 2026-11-03; the Freeze's "`srvRestOwn` mode-indexed"): the tracked buckets not the
cluster's; in `on` also not the auth store's, whose write authority and contents are the auth
realization's (the history's last state, `authHistTie`), not the rest model's (which keeps them at
`authBoot`). -/
def restSet [GooseExts] (M : auth.AuthMode) (n : GoString) : Prop :=
  match M with
  | .on _ => ¬ membership.clusterBkts n ∧ ¬ auth.authBkts n
  | _ => ¬ membership.clusterBkts n

/-- **The apply thread's share of a server backend's open token, by the mode** (the auth-on
snapshot plan's decision 5; review R1's F1, R2's N1; P5, 2026-11-03): a quarter in `on`, the auth
realization keeping the other quarter of the constructors' half (`authOpenQ`); the half otherwise. -/
def srvOpenQ (M : auth.AuthMode) : Qp :=
  match M with
  | .on _ => (1 : Qp).half.half
  | _ => (1 : Qp).half

theorem srvOpenQ_off : srvOpenQ .off = (1 : Qp).half := rfl

theorem restSet_off [GooseExts] : restSet .off = fun n => ¬ membership.clusterBkts n := rfl

theorem restSet_ncl [GooseExts] (M : auth.AuthMode) (n : GoString) (h : restSet M n) :
    ¬ membership.clusterBkts n := by
  cases M <;> simp only [restSet] at h <;> first | exact h | exact h.1

/-- The alarm bucket is not a cluster bucket. -/
theorem alarm_ncl [GooseExts] : ¬ membership.clusterBkts go!"alarm" := by
  rintro ((h | h) | h) <;> revert h <;> decide

/-- The rest part's buckets include every tracked bucket neither the cluster's nor the auth
store's (the lessor's, the alarm store's, ...). -/
theorem restSet_of [GooseExts] (M : auth.AuthMode) (n : GoString) (hc : ¬ membership.clusterBkts n)
    (ha : ¬ auth.authBkts n) : restSet M n := by
  cases M <;> simp only [restSet] <;> first | exact hc | exact ⟨hc, ha⟩

/-- **The membership buckets of `bk` are as the apply thread writes them** (defined, 2026-11-01:
the backend-auth-split stage's review, in place of an opaque decoding premise): every entry of
`members` is a member's key and encoding (`memberKey id ↦ memberEnc mm`: `BackendMemberKey`'s
canonical hex, `json.Marshal` of a non-nil `*Member`, never `null`), every key of
`members_removed` a member's key. What `MustReadMembersFromBackend` needs to return a record per
key and not panic. -/
def membership.membersDecode [GooseExts] (bk : GMap GoString backend.BktData) : Prop :=
  (∀ k v, ((bk.lookup go!"members").getD ∅).lookup k = some v →
    ∃ mm : apply.MemberM, k = apply.memberKey mm.id ∧ v = apply.memberEnc mm) ∧
  (∀ k v, ((bk.lookup go!"members_removed").getD ∅).lookup k = some v → ∃ id, k = apply.memberKey id)

/-- Empty membership buckets decode (no entry; 2026-11-02, the backend-auth-split stage). -/
theorem membership.membersDecode_empty [GooseExts] (bk : GMap GoString backend.BktData)
    (hm : (bk.lookup go!"members").getD ∅ = ∅) (hr : (bk.lookup go!"members_removed").getD ∅ = ∅) :
    membership.membersDecode bk := by
  refine ⟨fun k v h => ?_, fun k v h => ?_⟩
  · rw [hm] at h; simp at h
  · rw [hr] at h; simp at h

/-- A put in another bucket keeps the decoding (`restSetVersion`'s `cluster` put). -/
theorem membership.membersDecode_other [GooseExts] (bk : GMap GoString backend.BktData)
    (n k v : GoString) (h : ¬ membership.memberBkts n) (hd : membership.membersDecode bk) :
    membership.membersDecode (apply.bkPut bk n k v) := by
  unfold membership.memberBkts at h
  have h1 : n ≠ go!"members" := fun e => h (Or.inl e)
  have h2 : n ≠ go!"members_removed" := fun e => h (Or.inr e)
  unfold apply.bkPut
  rw [membership.membersDecode, GMap.lookup_insert_ne _ _ h1, GMap.lookup_insert_ne _ _ h2]
  exact hd

/-- A member's record saved under its own id's key keeps the decoding (`restUpdateAttrs`,
`ccRest`'s `AddNode`). -/
theorem membership.membersDecode_putMember [GooseExts] (bk : GMap GoString backend.BktData)
    (mm : apply.MemberM) (hd : membership.membersDecode bk) :
    membership.membersDecode
      (apply.bkPut bk go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)) := by
  have hne : go!"members" ≠ go!"members_removed" := by decide
  unfold apply.bkPut
  rw [membership.membersDecode, GMap.lookup_insert_ne _ _ hne, GMap.lookup_insert]
  refine ⟨fun k v h => ?_, hd.2⟩
  simp only [Option.getD_some, GMap.lookup_insert_eq_iff] at h
  split at h
  next e => cases h; exact ⟨mm, e.symm, rfl⟩
  next => exact hd.1 k v h

/-- A delete from `members` keeps the decoding (`ccRest`'s `RemoveNode`). -/
theorem membership.membersDecode_delMember [GooseExts] (bk : GMap GoString backend.BktData)
    (k : GoString) (hd : membership.membersDecode bk) :
    membership.membersDecode (apply.bkDel bk go!"members" k) := by
  have hne : go!"members" ≠ go!"members_removed" := by decide
  unfold apply.bkDel
  rw [membership.membersDecode, GMap.lookup_insert_ne _ _ hne, GMap.lookup_insert]
  refine ⟨fun k' v h => ?_, hd.2⟩
  simp only [Option.getD_some, GMap.lookup_delete_iff] at h
  split at h
  · cases h
  · exact hd.1 k' v h

/-- A removed member's key recorded keeps the decoding (`ccRest`'s `RemoveNode`). -/
theorem membership.membersDecode_putRemoved [GooseExts] (bk : GMap GoString backend.BktData)
    (id : w64) (v : GoString) (hd : membership.membersDecode bk) :
    membership.membersDecode (apply.bkPut bk go!"members_removed" (apply.memberKey id) v) := by
  have hne : go!"members_removed" ≠ go!"members" := by decide
  unfold apply.bkPut
  rw [membership.membersDecode, GMap.lookup_insert_ne _ _ hne, GMap.lookup_insert]
  refine ⟨hd.1, fun k v' h => ?_⟩
  simp only [Option.getD_some, GMap.lookup_insert_eq_iff] at h
  split at h
  next e => exact ⟨id, e.symm⟩
  next => exact hd.2 k v' h

/-- **The member an `AddNode`'s `AddMember` adds** (D43 M5e, 2026-10-26): the context's member
(`ccMemberOf`) with the change's node as its id (`json.Unmarshal`'s `ID` field, which
`applyConfChange` checks against the change's `NodeId`). -/
def membership.ccMemberAt [GooseExts] (m : ConfChangeM) : apply.MemberM :=
  { membership.ccMemberOf m.context with id := m.nodeId }

/-- **The change `applyConfChange` hands raft for `m`** (with `v3`; D43 M5d, 2026-10-26): the change
itself when it validates against the tracked buckets `bk` (`ccValidOn`), else the change with
`NodeId` `0` (`cc.NodeId = raft.None`), which raft's `confchange` skips. -/
def membership.ccRaftEff [GooseExts] (bk : GMap GoString backend.BktData) (m : ConfChangeM) : ConfChangeM :=
  if membership.ccValidOn bk m = true then m else { m with nodeId := W64 0 }

/-- The value `MustDeleteMemberFromBackend` puts under a removed member's key in
`members_removed` (`[]byte("removed")`). -/
def membership.removedVal [GooseExts] : GoString := go!"removed"

/-- AddMember uses the proposed record. PromoteMember changes only the role
    of the existing member. The save guard in ccRest rules out a missing
    member in the promotion case. The map key is the member ID. -/
def membership.ccSaved [GooseExts] (m : ConfChangeM) (mem : GMap w64 apply.MemberM) : apply.MemberM :=
  let base := membership.ccMemberAt m
  let saved := if membership.ccIsPromote m.context then
      { (mem !! m.nodeId).getD base with isLearner := false }
    else base
  { saved with id := m.nodeId }

theorem membership.ccSaved_add [GooseExts] (m : ConfChangeM) (mem : GMap w64 apply.MemberM)
    (h : membership.ccIsPromote m.context = false) :
    membership.ccSaved m mem = membership.ccMemberAt m := by
  simp [membership.ccSaved, h, membership.ccMemberAt]

/-- Validated v3 adds and promotions save the member in memory and on disk.
    A promotion of an absent member is ignored. Removal deletes the member
    and records its tombstone. URL changes are still outside this model. -/
def ccRest [GooseExts] (v3 : Bool) (m : ConfChangeM) (r : apply.RestM) : apply.RestM :=
  if v3 = true ∧ membership.ccValidOn r.bk m = true then
    if (m.type = W32 0 ∨ m.type = W32 3) ∧
        (membership.ccIsPromote m.context = false ∨ (r.mem !! m.nodeId).isSome = true) then
      ({ r with mem := r.mem.insert m.nodeId (membership.ccSaved m r.mem) } : apply.RestM).putIn
        go!"members" (apply.memberKey m.nodeId) (apply.memberEnc (membership.ccSaved m r.mem))
    else if m.type = W32 1 then
      (({ r with mem := r.mem.delete m.nodeId } : apply.RestM).delIn go!"members"
        (apply.memberKey m.nodeId)).putIn go!"members_removed" (apply.memberKey m.nodeId)
        membership.removedVal
    else r
  else r

theorem ccRest_add [GooseExts] (m : ConfChangeM) (r : apply.RestM)
    (ht : m.type = W32 0 ∨ m.type = W32 3) (hp : membership.ccIsPromote m.context = false)
    (hv : membership.ccValidOn r.bk m = true) :
    ccRest true m r =
      ({ r with mem := r.mem.insert m.nodeId (membership.ccMemberAt m) } : apply.RestM).putIn
        go!"members" (apply.memberKey m.nodeId) (apply.memberEnc (membership.ccMemberAt m)) := by
  unfold ccRest
  rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_left ⟨ht, Or.inl hp⟩, membership.ccSaved_add m _ hp]

/-- A validated removal updates the two buckets and the live map together. -/
theorem ccRest_remove [GooseExts] (m : ConfChangeM) (r : apply.RestM)
    (ht : m.type = W32 1) (hv : membership.ccValidOn r.bk m = true) :
    ccRest true m r =
      (({ r with mem := r.mem.delete m.nodeId } : apply.RestM).delIn go!"members"
        (apply.memberKey m.nodeId)).putIn go!"members_removed" (apply.memberKey m.nodeId)
        membership.removedVal := by
  unfold ccRest
  rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_right (fun h => by
    have hn : ¬ (m.type = W32 0 ∨ m.type = W32 3) := by rw [ht]; rintro (h | h) <;> cases h
    exact hn h.1), ite_eq_left ht]

/-! ## The model of the applied log -/

/-- The auth bucket `NewAuthStore` leaves on a fresh backend: the revision `1`
(`commitRevision`), auth disabled (no `authEnabled` key). -/
def authBoot [GooseExts] : backend.BktData := GMap.insert go!"authRevision" (u64Be (W64 1)) ∅

/-- **The rest buckets after `NewServer`'s constructors on a fresh data directory**. -/
def restBootBk [GooseExts] : GMap GoString backend.BktData :=
  ((((((((∅ : GMap GoString backend.BktData).insert go!"lease" ∅).insert go!"alarm" ∅).insert
    go!"auth" authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"members" ∅).insert
    go!"members_removed" ∅).insert go!"cluster" ∅

/-- **The in-memory members `bootstrap` makes** for the boot log `bootLog`: each bootstrap
entry's change's node, the member its context (the member's JSON) unmarshals to, with the node as
its id (`ccMemberAt`; 2026-11-02, the backend-auth-split stage: until then `ccMemberOf cc.context`,
whose id the model left open). True of Go: `bootstrapRaftFromCluster` builds each peer's context as
`json.Marshal(cl.Member(id))` with `Peer{ID: uint64(id)}`, and the cluster's map is keyed by the
member's own `ID` (`membership.NewClusterFromURLsMap`, `cl.members[m.ID] = m`), so the member in
memory under `nodeId` has id `nodeId`. -/
def memBoot [GooseExts] (bootLog : List EntryM) : GMap w64 apply.MemberM :=
  bootLog.foldl (fun mem e => match ccDecodeV1 e.Data' with
    | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
    | none => mem) ∅

/-- **The rest buckets and members at the start** (see the file header). -/
def restBoot [GooseExts] (bootLog : List EntryM) : apply.RestM := ⟨restBootBk, memBoot bootLog⟩

/-- **One committed entry's effect** (see the file header): `v3` iff above `c0`. -/
def restEntry [GooseExts] (c0 : w64) (m : EntryModel) (r : apply.RestM) : apply.RestM :=
  if m.typ = W32 0 then
    if m.data = [] then r
    else match apply.irrDecode m.data with
      | some rq => apply.restAfter rq (decide (uint.Z c0 < uint.Z m.index)) r
      | none => r
  else match ccDecodeV1 m.data with
    | some cc => ccRest (decide (uint.Z c0 < uint.Z m.index)) cc r
    | none => r

/-- (Sweep repairs 1, S4) **A committed entry's cluster requests are ones `Recover` accepts**: a
normal entry with data decodes, if at all, to a request whose cluster version, if set, parses and is
not above the server's (`semverValid`, `semverAtMostServer`: `Recover`'s `MustDetectDowngrade`
panics above it; `restAfter` stores any set `clusterVersionSet`), and which is no
`DowngradeInfoSet` (no downgrade record is stored). -/
def clusterVerEntryOk [GooseExts] (m : EntryModel) : Prop :=
  m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
    (∀ v, rq.clusterVersionSet = some v → apply.semverValid v ∧ apply.semverAtMostServer v) ∧
    apply.dispatchKind rq ≠ .downgradeInfoSet

/-- (Sweep repairs 1, S4; `notes/axiom-review/membership-alarm.md`, attack 8) **Every committed
entry's cluster requests are ones `Recover` accepts** (`clusterVerEntryOk`). The KV invariant's
workload fact gives it of a committed log (`kv_log_verOk`, `kv_log_verOkOn`: `logShape`'s `rqOk`,
which the monitors' proposals meet, `monitorReq`). -/
def clusterVerLogOk [GooseExts] (L : List EntryModel) : Prop := ∀ m ∈ L, clusterVerEntryOk m

/-- **The rest buckets and members at the committed log `L`** (see the file header). -/
def restModel [GooseExts] (c0 : w64) (bootLog : List EntryM) (L : List EntryModel) : apply.RestM :=
  L.foldl (fun r m => restEntry c0 m r) (restBoot bootLog)

/-- (F12 (A2), 2026-12-10, coordinator-E #84 7579347796) **The rest state at the start, with the in-memory members the
boot log's first `k`** (a first start: `k = bootLog.length`, `NewClusterFromURLsMap`'s; a restart from an image at `i`:
`k = min i bootLen`, `Finalize`'s `cl.Recover` reads the `members` bucket, which holds the first `i` boot entries'
members). The buckets are the first start's (`restBootBk`): the boot entries in the committed log put their members in
the bucket again. `restBoot (bootLog.take k)` by definition (`restModelAt_eq_take`). -/
def restBootAt [GooseExts] (bootLog : List EntryM) (k : Nat) : apply.RestM := ⟨restBootBk, memBoot (bootLog.take k)⟩

/-- (F12 (A2)) **The rest buckets and members at the committed log `L`, from in-memory members the boot log's first
`k`** (`restModel` from `restBootAt`): a restart's model inside the bootstrap batch. At `k ≥ bootLog.length` it is
`restModel` (`restModelAt_full`); once `L` holds the boot log, too, under the boot log's facts (`restModelAt_catch`,
`ClusterImageRest.lean`). -/
def restModelAt [GooseExts] (c0 : w64) (bootLog : List EntryM) (k : Nat) (L : List EntryModel) : apply.RestM :=
  L.foldl (fun r m => restEntry c0 m r) (restBootAt bootLog k)

/-- `restModelAt` is `restModel` of the boot log's prefix (definitional). -/
theorem restModelAt_eq_take [GooseExts] (c0 : w64) (b : List EntryM) (k : Nat) (L : List EntryModel) :
    restModelAt c0 b k L = restModel c0 (b.take k) L := rfl

/-- **At `k` at least the boot log's length, `restModelAt` is `restModel`.** -/
theorem restModelAt_full [GooseExts] (c0 : w64) (b : List EntryM) (k : Nat) (L : List EntryModel)
    (h : b.length ≤ k) : restModelAt c0 b k L = restModel c0 b L := by
  rw [restModelAt_eq_take, List.take_of_length_le h]

/-- (k0, ledger 2026-12-12) A fresh start's index, the boot log's length: the model. -/
theorem restModelAt_len [GooseExts] (c0 : w64) (b : List EntryM) (L : List EntryModel) :
    restModelAt c0 b b.length L = restModel c0 b L :=
  restModelAt_full c0 b _ L (Nat.le_refl _)

/-- (F12 (A3)) **At an index at or past the boot log, the applied prefix is the whole boot log** (`k = min i bootLen`):
`restModelAt` at it is `restModel`. -/
theorem restModelAt_min_full [GooseExts] (c0 : w64) (b : List EntryM) (n : Nat) (L : List EntryModel)
    (h : b.length ≤ n) : restModelAt c0 b (min n b.length) L = restModel c0 b L :=
  restModelAt_full c0 b _ L (by rw [Nat.min_eq_right h]; exact Nat.le_refl _)

/-- (F12 (A3)) A list as long as the boot log, taken at `min n bootLen` past the boot log, is whole. -/
theorem take_min_full {α : Type _} (l : List α) (n m : Nat) (hl : l.length = m) (h : m ≤ n) :
    l.take (min n m) = l := by
  rw [Nat.min_eq_right h]; exact List.take_of_length_le (by omega)

/-- A bootstrap entry installs the member carried in the log. Promotion also
    uses AddNode but has to preserve the existing member's other fields. -/
def restBootAdd [GooseExts] (e : EntryModel) : Prop :=
  e.typ = W32 1 ∧ ∃ cc, ccDecodeV1 e.data = some cc ∧ cc.type = W32 0 ∧
    membership.ccIsPromote cc.context = false

/-- At startup the members already in memory can differ. A bootstrap add
    validates against the buckets and writes the member from its context. -/
theorem restEntry_bk_congr_boot [GooseExts] (c0 : w64) (m : EntryModel) (hm : restBootAdd m)
    (r1 r2 : apply.RestM) (h : r1.bk = r2.bk) :
    (restEntry c0 m r1).bk = (restEntry c0 m r2).bk := by
  obtain ⟨ht, cc, hd, hty, hp⟩ := hm
  have ht' : m.typ ≠ W32 0 := by rw [ht]; decide
  simp only [restEntry, ht', ↓reduceIte, hd, ccRest, hty, hp, true_or, and_self, membership.ccSaved_add cc _ hp, h]
  split <;> simp only [apply.RestM.putIn_bk, h]

/-- The recovered prefix and a fresh start agree on the buckets throughout
    bootstrap. Once bootstrap ends, use equality of the whole rest state. -/
theorem restModelAt_bk_boot [GooseExts] (c0 : w64) (b : List EntryM) (k : Nat) (L : List EntryModel)
    (h : ∀ m ∈ L, restBootAdd m) : (restModelAt c0 b k L).bk = (restModel c0 b L).bk := by
  unfold restModelAt restModel
  suffices H : ∀ (r1 r2 : apply.RestM), r1.bk = r2.bk →
      (L.foldl (fun r m => restEntry c0 m r) r1).bk = (L.foldl (fun r m => restEntry c0 m r) r2).bk from
    H _ _ rfl
  induction L with
  | nil => intro r1 r2 hb; exact hb
  | cons m L ih =>
    intro r1 r2 hb
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) _ _
      (restEntry_bk_congr_boot c0 m (h m List.mem_cons_self) r1 r2 hb)

/-- A put in another bucket leaves a bucket. -/
theorem putIn_other (r : apply.RestM) (n k v n' : GoString) (h : n ≠ n') :
    (r.putIn n k v).bk.lookup n' = r.bk.lookup n' := by
  simp [apply.RestM.putIn, GMap.lookup_insert_eq_iff, h]

/-- (#89 piece E) `SetVersion` leaves the alarm bucket. -/
theorem restSetVersion_alarm [GooseExts] (b : Bool) (s : GoString) (r : apply.RestM) :
    (apply.restSetVersion b s r).bk.lookup go!"alarm" = r.bk.lookup go!"alarm" := by
  unfold apply.restSetVersion
  split
  · exact putIn_other _ _ _ _ _ (by decide)
  · rfl

/-- (#89 piece E) `UpdateAttributes` leaves the alarm bucket. -/
theorem restUpdateAttrs_alarm [GooseExts] (b : Bool) (a : apply.MemberAttrModel) (r : apply.RestM) :
    (apply.restUpdateAttrs b a r).bk.lookup go!"alarm" = r.bk.lookup go!"alarm" := by
  unfold apply.restUpdateAttrs
  split
  · rfl
  · dsimp only
    split
    · exact putIn_other _ _ _ _ _ (by decide)
    · rfl

/-- A delete from another bucket leaves a bucket. -/
theorem delIn_other (r : apply.RestM) (n k n' : GoString) (h : n ≠ n') :
    (r.delIn n k).bk.lookup n' = r.bk.lookup n' := by
  simp [apply.RestM.delIn, GMap.lookup_insert_eq_iff, h]

/-- **An entry changes only the `members`, `members_removed`, `cluster` and (an alarm request, #89 piece E) `alarm`
buckets.** -/
theorem restEntry_keep [GooseExts] (c0 : w64) (m : EntryModel) (r : apply.RestM) (n : GoString)
    (h1 : go!"members" ≠ n) (h2 : go!"cluster" ≠ n) (h3 : go!"members_removed" ≠ n)
    (h4 : go!"alarm" ≠ n) :
    (restEntry c0 m r).bk.lookup n = r.bk.lookup n := by
  have hsv : ∀ v3 s r', (apply.restSetVersion v3 s r').bk.lookup n = r'.bk.lookup n := by
    intro v3 s r'; unfold apply.restSetVersion; split
    · exact putIn_other _ _ _ _ _ h2
    · rfl
  have hua : ∀ v3 a r', (apply.restUpdateAttrs v3 a r').bk.lookup n = r'.bk.lookup n := by
    intro v3 a r'; unfold apply.restUpdateAttrs; split
    · rfl
    · split
      · exact putIn_other _ _ _ _ _ h1
      · rfl
  have hra : ∀ rq v3 r', (apply.restAfter rq v3 r').bk.lookup n = r'.bk.lookup n := by
    intro rq v3 r'; unfold apply.restAfter; split
    · exact hsv _ _ _
    · split
      · exact hua _ _ _
      · exact apply.restAlarmOf_lookup_ne _ _ _ _ (Ne.symm h4)
  have hcc : ∀ v3 cc r', (ccRest v3 cc r').bk.lookup n = r'.bk.lookup n := by
    intro v3 cc r'; unfold ccRest; split
    · split
      · exact putIn_other _ _ _ _ _ h1
      · split
        · rw [putIn_other _ _ _ _ _ h3, delIn_other _ _ _ _ h1]
        · rfl
    · rfl
  unfold restEntry
  split
  · split
    · rfl
    · split
      · exact hra _ _ _
      · rfl
  · split
    · exact hcc _ _ _
    · rfl

theorem restModel_keep [GooseExts] (c0 : w64) (bootLog : List EntryM) (L : List EntryModel)
    (n : GoString) (h1 : go!"members" ≠ n) (h2 : go!"cluster" ≠ n)
    (h3 : go!"members_removed" ≠ n) (h4 : go!"alarm" ≠ n) :
    (restModel c0 bootLog L).bk.lookup n = (restBoot bootLog).bk.lookup n := by
  unfold restModel
  generalize restBoot bootLog = r0
  induction L generalizing r0 with
  | nil => rfl
  | cons m L ih => rw [List.foldl_cons, ih, restEntry_keep _ _ _ _ h1 h2 h3 h4]

/-- An alarm request's step leaves the member buckets' decoding (#89 a1). -/
theorem membersDecode_restAlarmOf [GooseExts] (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM) :
    membership.membersDecode (apply.restAlarmOf rq v3 r).bk ↔ membership.membersDecode r.bk := by
  unfold membership.membersDecode
  rw [apply.restAlarmOf_lookup_ne rq v3 r go!"members" (by decide),
    apply.restAlarmOf_lookup_ne rq v3 r go!"members_removed" (by decide)]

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

theorem restModel_nil [GooseExts] (c0 : w64) (bootLog : List EntryM) :
    restModel c0 bootLog [] = restBoot bootLog := rfl

/-- (2026-10-31, S5) **A fresh backend validates an `AddNode`** (not a promotion): its members buckets are empty
(`membersOfBk_empty`), so no member, no removed one, no peer URL taken. -/
theorem ccValidOn_boot [GooseExts] (m : ConfChangeM) (ht : m.type = W32 0)
    (hp : membership.ccIsPromote m.context = false) :
    membership.ccValidOn restBootBk m = true := by
  unfold membership.ccValidOn membership.membersOfBk
  rw [membership.membersOfBk_empty _ _ (by simp [restBootBk, GMap.lookup_insert_ne, GMap.lookup_insert])
    (by simp [restBootBk, GMap.lookup_insert_ne, GMap.lookup_insert])]
  simp only [decide_eq_true_eq]
  refine ⟨by simp, ?_⟩
  rw [if_pos ht, hp, if_neg (by decide)]
  refine ⟨by simp, fun u _ ⟨k, x, hk, _⟩ => by simp at hk⟩

theorem restModel_append [GooseExts] (c0 : w64) (bootLog : List EntryM) (L : List EntryModel)
    (m : EntryModel) :
    restModel c0 bootLog (L ++ [m]) = restEntry c0 m (restModel c0 bootLog L) := by
  unfold restModel; rw [List.foldl_append]; rfl

/-- (k0, ledger 2026-12-12 "the apply thread's rest model from the recovered members") `restModel_append` at a start
index `k`. -/
theorem restModelAt_append [GooseExts] (c0 : w64) (bootLog : List EntryM) (k : Nat) (L : List EntryModel)
    (m : EntryModel) :
    restModelAt c0 bootLog k (L ++ [m]) = restEntry c0 m (restModelAt c0 bootLog k L) :=
  restModel_append c0 (bootLog.take k) L m

/-- (k0) `restModel_nil` at a start index `k`. -/
theorem restModelAt_nil [GooseExts] (c0 : w64) (bootLog : List EntryM) (k : Nat) :
    restModelAt c0 bootLog k [] = restBootAt bootLog k := rfl

/-- (k0) `restModel_keep` at a start index `k`: the buckets other than the members' are the boot's. -/
theorem restModelAt_keep [GooseExts] (c0 : w64) (bootLog : List EntryM) (k : Nat) (L : List EntryModel)
    (n : GoString) (h1 : go!"members" ≠ n) (h2 : go!"cluster" ≠ n)
    (h3 : go!"members_removed" ≠ n) (h4 : go!"alarm" ≠ n) :
    (restModelAt c0 bootLog k L).bk.lookup n = (restBoot bootLog).bk.lookup n :=
  restModel_keep c0 (bootLog.take k) L n h1 h2 h3 h4

/-- **The entry `m`, applied above `c0`, sets the cluster's version**: a normal entry whose request is a
`ClusterVersionSet` (#102 item 11, 2026-12-22). -/
def clusterVerSets [GooseExts] (c0 : w64) (m : EntryModel) : Prop :=
  m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z c0 < uint.Z m.index ∧
    ∃ rq v, apply.irrDecode m.data = some rq ∧ rq.clusterVersionSet = some v

/-- **A replayed entry that sets the cluster version finds one in the backend** `r` (which holds the entry's effect:
the entry is at or below the consistent index), so the version set without a write (`ApplyV2storeOnly`) is in it. -/
def clusterVerReplay [GooseExts] (m : EntryModel) (r : apply.RestM) : Prop :=
  m.data ≠ [] → ∀ rq v, apply.irrDecode m.data = some rq → rq.clusterVersionSet = some v → apply.clusterVerIn r.bk

/-- A committed entry keeps the `cluster` bucket's version, or puts one. -/
theorem clusterVerIn_restEntry [GooseExts] (c0 : w64) (m : EntryModel) (r : apply.RestM) :
    apply.clusterVerIn (restEntry c0 m r).bk ↔ apply.clusterVerIn r.bk ∨ clusterVerSets c0 m := by
  have hcm : go!"members" ≠ go!"cluster" := by decide
  have hcr : go!"members_removed" ≠ go!"cluster" := by decide
  have keep : ∀ {r' : apply.RestM}, r'.bk.lookup go!"cluster" = r.bk.lookup go!"cluster" →
      ¬ clusterVerSets c0 m → (apply.clusterVerIn r'.bk ↔ apply.clusterVerIn r.bk ∨ clusterVerSets c0 m) := by
    intro r' h hn
    exact ⟨fun hv => Or.inl (apply.clusterVerIn_congr h.symm hv),
      fun hv => hv.elim (apply.clusterVerIn_congr h) (fun h' => absurd h' hn)⟩
  unfold restEntry
  split
  next ht =>
    split
    next hd => exact keep rfl (fun h => h.2.1 hd)
    next hd =>
      split
      next rq hrq =>
        unfold apply.restAfter
        split
        next v hv =>
          unfold apply.restSetVersion
          split
          next h3 =>
            refine ⟨fun _ => Or.inr ⟨ht, hd, of_decide_eq_true h3, rq, v, hrq, hv⟩, fun _ => ?_⟩
            unfold apply.clusterVerIn backend.bktOf
            rw [apply.RestM.putIn_bk]
            unfold apply.bkPut
            rw [GMap.lookup_insert, Option.getD_some, GMap.lookup_insert]
            rfl
          next h3 => exact keep rfl (fun h => h3 (decide_eq_true h.2.2.1))
        next hv =>
          have hns : ¬ clusterVerSets c0 m := by
            rintro ⟨-, -, -, rq', v, hrq', hv'⟩
            rw [hrq] at hrq'; cases hrq'; rw [hv] at hv'; cases hv'
          split
          · unfold apply.restUpdateAttrs
            split
            · exact keep rfl hns
            · split
              · exact keep (putIn_other _ _ _ _ _ hcm) hns
              · exact keep rfl hns
          · exact keep (apply.restAlarmOf_lookup_ne _ _ _ _ (by decide)) hns
      next hrq =>
        refine keep rfl ?_
        rintro ⟨-, -, -, rq', v, hrq', -⟩
        rw [hrq] at hrq'; cases hrq'
  next ht =>
    have hns : ¬ clusterVerSets c0 m := fun h => ht h.1
    split
    · unfold ccRest
      split
      · split
        · exact keep (putIn_other _ _ _ _ _ hcm) hns
        · split
          · exact keep (by rw [putIn_other _ _ _ _ _ hcr, delIn_other _ _ _ _ hcm]) hns
          · exact keep rfl hns
      · exact keep rfl hns
    · exact keep rfl hns

/-- **The committed log's rest buckets hold a cluster version iff an entry of it sets one** (whatever the start's
members): nothing deletes the key. -/
theorem clusterVerIn_restModel [GooseExts] (c0 : w64) (bootLog : List EntryM) (L : List EntryModel) :
    apply.clusterVerIn (restModel c0 bootLog L).bk ↔ ∃ m ∈ L, clusterVerSets c0 m := by
  unfold restModel
  have h : ∀ r : apply.RestM, apply.clusterVerIn (L.foldl (fun r m => restEntry c0 m r) r).bk ↔
      apply.clusterVerIn r.bk ∨ ∃ m ∈ L, clusterVerSets c0 m := by
    induction L with
    | nil => intro r; simp
    | cons m L ih => intro r; rw [List.foldl_cons, ih, clusterVerIn_restEntry]; simp [or_assoc]
  rw [h]
  have hb : ¬ apply.clusterVerIn (restBoot bootLog).bk := by
    unfold apply.clusterVerIn backend.bktOf restBoot restBootBk
    simp [GMap.lookup_insert]
  exact ⟨fun h => h.resolve_left hb, Or.inr⟩

/-- **A longer committed log's rest buckets keep the cluster's version**, whatever the two starts' members. -/
theorem clusterVerIn_restModelAt [GooseExts] (c0 : w64) (bootLog : List EntryM) (k k' : Nat)
    {L L' : List EntryModel} (h : L <+: L') (hv : apply.clusterVerIn (restModelAt c0 bootLog k L).bk) :
    apply.clusterVerIn (restModelAt c0 bootLog k' L').bk := by
  obtain ⟨m, hm, hs⟩ := (clusterVerIn_restModel c0 (bootLog.take k) L).1 hv
  exact (clusterVerIn_restModel c0 (bootLog.take k') L').2 ⟨m, h.subset hm, hs⟩

/-! ## The model's steps -/

/-- **`apply.Apply`'s effect on a covered request** (`plainCover`): it is neither skipped nor
rejected (a covered request has no side-effect-free and no admin field), so the effect is
`dispatch`'s. -/
theorem restOut_plain [GooseExts] (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (r : apply.RestM) (hp : kvCover rq)
    (h : apply.applyStep rq v3 x x' out) :
    apply.restOut rq v3 out r = apply.restAfter rq v3 r := by
  have hns : apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false := by
    unfold kvCover at hp
    cases hk : apply.dispatchKind rq <;> simp only [hk] at hp
    all_goals first
      | exact hp.elim
      | exact hp
  cases out with
  | skipped => exact absurd h.1 (by rw [hns.1]; decide)
  | rejected => exact absurd h.1 (by rw [hns.2]; decide)
  | dispatched o skip => rfl

/-- A normal entry with a request: its effect is `dispatch`'s. -/
theorem restEntry_normal [GooseExts] (c0 : w64) (m : EntryModel) (rq : apply.IRRModel)
    (r : apply.RestM) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq) :
    restEntry c0 m r = apply.restAfter rq (decide (uint.Z c0 < uint.Z m.index)) r := by
  unfold restEntry; rw [if_pos ht, if_neg hd, hdec]

/-- A normal entry with no data does nothing. -/
theorem restEntry_nodata [GooseExts] (c0 : w64) (m : EntryModel) (r : apply.RestM)
    (ht : m.typ = W32 0) (hd : m.data = []) : restEntry c0 m r = r := by
  unfold restEntry; rw [if_pos ht, if_pos hd]

/-- A conf change: `applyConfChange`'s effect. -/
theorem restEntry_cc [GooseExts] (c0 : w64) (m : EntryModel) (cc : ConfChangeM) (r : apply.RestM)
    (ht : m.typ ≠ W32 0) (hdec : ccDecodeV1 m.data = some cc) :
    restEntry c0 m r = ccRest (decide (uint.Z c0 < uint.Z m.index)) cc r := by
  unfold restEntry; rw [if_neg ht, hdec]

/-! ## The real backend's tracked buckets -/

/-- The real instance's tracked buckets are the rest buckets. -/
theorem rbData_real_lookup (d : mvcc.KBReal) (D : backend.Data) (n : GoString)
    (h : n ∈ mvcc.restBuckets) : (backend.rbData d.P D).lookup n = D.lookup n := by
  rw [backend.rbData_lookup]
  have : d.P.RB n = true := by show decide (n ∈ mvcc.restBuckets) = true; simpa using h
  rw [this]; rfl

/-- **The constructors' rest buckets on a fresh data directory** (`bootOk`'s facts): the lessor's,
the auth store's and the alarm store's created (the auth bucket at `authBoot`), the membership's
as `bootstrap` left them: `restBootBk`. -/
theorem restBootBk_of_fresh [GooseExts] (d : mvcc.KBReal) (D : backend.Data)
    (h : (∀ n ∈ mvcc.restBuckets, (D.lookup n).getD ∅ = ∅) ∧ D.lookup go!"members" = some ∅ ∧
      D.lookup go!"members_removed" = some ∅ ∧ D.lookup go!"cluster" = some ∅) :
    ((((((backend.rbData d.P D).insert go!"lease" ∅).insert go!"auth" authBoot).insert
      go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"alarm" ∅) = restBootBk := by
  obtain ⟨-, hm, hmr, hc⟩ := h
  apply GMap.ext
  intro n
  simp only [restBootBk, GMap.lookup_insert_eq_iff]
  by_cases hn : n ∈ mvcc.restBuckets
  · rw [rbData_real_lookup d D n hn]
    simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hm, hmr, hc]
  · rw [backend.rbData_lookup]
    have : d.P.RB n = false := by show decide (n ∈ mvcc.restBuckets) = false; simpa using hn
    rw [this]
    simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
      Ne.symm h8]

/-- **Every member the model keeps has its key as its id** (moved here from `RestMemId.lean`
2026-11-02, the backend-auth-split stage: `srvRestOwn` holds it). -/
def memIdOk (mem : GMap w64 apply.MemberM) : Prop :=
  ∀ id m, mem.lookup id = some m → m.id = id

section present
variable [GooseExts]

/-- **The rest buckets are present in `bk`**: every bucket `NewServer`'s constructors make
(`restBootBk`: `lease`, `alarm`, `auth`, `authUsers`, `authRoles`, `members`, `members_removed`,
`cluster`). Their writers (the cluster's rows and `applyConfChange`; the alarm store's and the
auth store's, through `RW`; the lessor's revocation, an `UnsafeDelete` in `lease`, through `RO`'s
lens) `UnsafePut`/`UnsafeDelete` in them, fatal on a missing bucket
(`batch_tx.go:169-173,229-237`); no Go code deletes a rest bucket at run time. The lessor's put
right, drawn from `RW` without this fact, is a separate follow-up. -/
def restPresent (bk : GMap GoString backend.BktData) : Prop :=
  ∀ n, (restBootBk.lookup n).isSome = true → (bk.lookup n).isSome = true

/-- (invariant **I-R**; restartwalk 2026-12-12, ledgers `ae1048086e`, `d8152dcf9a`) **The apply thread's members
hold the whole boot log**: from the first `k0` boot members, after the applied log `pre ++ A`, at least the boot log's
length (`restModelAt_window`: the members are the first `max k0 |pre ++ A|` boot members). False only at a restart
inside the bootstrap batch (`k0 < bootLen`) until the replay reaches the last boot entry; monotone in `A`. -/
def srvBootPast (γs : ServerRaftNames) (k0 : Nat) (A : List EntryModel) : Prop :=
  γs.raft.boot.length ≤ max k0 (γs.pre ++ A).length

/-- **The voters are members of the rest state** at the applied log `A` (`srvMemOk`'s converse;
the cluster-rows stage, 2026-11-02), (2026-12-12, ledger `ae1048086e`) once the applied log holds the boot log
(`srvBootPast`; inside the bootstrap batch at a restart the members are only the recovered prefix's). -/
def srvMemCover (γs : ServerRaftNames) (c0 : w64) (k0 : Nat) (A : List EntryModel) : Prop :=
  srvBootPast γs k0 A →
    ∀ k, k ∈ γs.raft.cfg → ((restModelAt c0 γs.raft.boot k0 (γs.pre ++ A)).mem !! k).isSome = true

/-- **The glue at `applyEntryNormal`'s call of `apply.Apply`**: the next entry's request, of a
committed log whose attribute requests name voters (`attrEntryOk`, `entryWaitOk`'s), meets the
rest state's premise at the applied log `A`, whose members include the voters (`srvMemCover`,
`srvApRes`'s `srvMemOk`). -/
theorem restReqOk_of_attr (γs : ServerRaftNames) (c0 : w64) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hmc : srvMemCover γs c0 k0 A) (hG : srvBootPast γs k0 A) (ha : attrEntryOk γs.raft.cfg m)
    (ht : m.typ = W32 0) (hne : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq) :
    apply.restReqOk true rq (restModelAt c0 γs.raft.boot k0 (γs.pre ++ A)) := by
  refine ⟨?_, fun h => absurd h (by decide)⟩
  intro hk a ha'
  exact hmc hG _ ((ha ht hne rq hdec hk) a ha')

/-- A normal entry keeps the members' ids (moved here from `InvApRes.lean`, 2026-12-12, member-start lead 11:
`InvCfgView`'s membership row, invariant **I-N**, uses it). -/
theorem restEntry_normal_memKeys (c0 : w64) (m : EntryModel) (r : apply.RestM) (ht : m.typ = W32 0)
    (k : w64) : ((restEntry c0 m r).mem !! k).isSome = (r.mem !! k).isSome := by
  unfold restEntry
  rw [if_pos ht]
  split
  · rfl
  · split
    · rename_i rq _
      unfold apply.restAfter
      split
      · unfold apply.restSetVersion; split <;> rfl
      · split
        · rename_i a _
          unfold apply.restUpdateAttrs
          split
          · rfl
          · rename_i mm hl
            have hins : ((r.mem.insert a.memberID (mm.withAttrs a)) !! k).isSome = (r.mem !! k).isSome := by
              by_cases hk : a.memberID = k
              · subst hk; rw [GMap.lookup_insert, hl]; rfl
              · rw [GMap.lookup_insert_ne _ _ hk]
            split
            · exact hins
            · exact hins
        · rw [apply.restAlarmOf_mem]
    · rfl

end present

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/- `membership.clusterMem` (the cluster's in-memory members) is defined in the membership
package's `Defs.lean` since D43 M5b (2026-10-26; opaque here until then). -/

/-- **The server's `AEnv.RO`** (restated 2026-11-01, the backend-auth-split stage): the backend
`γB`'s tracked buckets at `r.bk` — **the cluster's buckets idle** (`rbOwnIn γB
membership.clusterBkts`: `members`, `members_removed`, `cluster`, which the apply thread's readers
`MustReadMembersFromBackend` and `RaftCluster.Recover` read through read transactions) and the
others as a part (`rbPart γB (¬ clusterBkts ·)`: the lessor's, the auth store's, the alarm store's;
the alarm and auth stores write them through `RW`, only the lessor's revocation through this part,
inside sessions whose contracts give back a part) — and the cluster `c`'s in-memory members
at `r.mem`, each member under its own id (`memIdOk r.mem`, 2026-11-02, round 5: Go saves a member
under `BackendMemberKey(m.ID)`, the model's `restUpdateAttrs` under `memberKey a.memberID`; they
agree because the member under `a.memberID` has that id; true of Go: `c.members` is keyed by each
member's `ID`), and **the rest buckets present** (`restPresent r.bk`, 2026-11-02, the cluster-rows
stage: the rows' `MustSave…`s are fatal on a missing bucket; every rest state of the model has
them, `restModel_present`). Until 2026-11-01 the whole writer's half `rbOwn γB r.bk`. Indexed by
the auth mode `M` since the auth-on snapshot plan's P5 (2026-11-03): the part is over `restSet M`,
which in `on` leaves out the auth store's buckets. (#102 item 11, 2026-12-22) With the in-memory members, the apply
thread's half of the cluster's `version` field, set only if the buckets hold a version (`membership.clusterVerTie`). -/
def srvRestOwn (M : auth.AuthMode) (γB : backend.BNames) (c : Loc) (r : apply.RestM) : IProp GF :=
  iprop(backend.rbOwnIn γB membership.clusterBkts r.bk ∗
    backend.rbPart γB (restSet M) r.bk ∗ (membership.clusterMem c r.mem ∗ membership.clusterVerTie c r.bk) ∗
    ⌜memIdOk r.mem ∧ restPresent r.bk⌝)


/-- **The auth buckets of the buckets `r` decode** (#89 step 1c, 2026-12-05;
`notes/axiom-review/newauthstore-reqclause.md`, A): every value of `authUsers` is a user record's
encoding (`proto.Marshal` of an `authpb.User`) whose roles are valid UTF-8, every value of
`authRoles` a role record's. What every reader of a record needs: `UnsafeGetUser`/`UnsafeGetAllUsers`
and `UnsafeGetRole`/`UnsafeGetAllRoles` `lg.Panic` when `proto.Unmarshal` fails
(`storage/schema/auth_users.go:56-70`, `:96-105`, `auth_roles.go` likewise), and protobuf-go's
decoder refuses a non-UTF-8 proto3 `string` (`User.roles`). True of etcd: the auth store is the only
writer of the two buckets, and it puts only `Marshal`'s output, of roles granted by decoded requests
(`UserGrantRole`'s valid-UTF-8 role). -/
def authRecsOk (r : GMap GoString backend.BktData) : Prop :=
  (∀ n v, ((r.lookup go!"authUsers").getD ∅).lookup n = some v →
    ∃ ur : auth.UserRec, v = auth.userEncode ur ∧ ∀ x ∈ ur.roles, utf8Valid x) ∧
  (∀ n v, ((r.lookup go!"authRoles").getD ∅).lookup n = some v →
    ∃ rr : auth.RoleRec, v = auth.roleEncode rr)

/-- `authRecsOk` reads only the two auth buckets: a put into another bucket keeps it. -/
theorem authRecsOk_insert_ne (r : GMap GoString backend.BktData) (b : GoString) (v : backend.BktData)
    (hu : b ≠ go!"authUsers") (hr : b ≠ go!"authRoles") (h : authRecsOk r) :
    authRecsOk (r.insert b v) := by
  unfold authRecsOk at *
  rw [GMap.lookup_insert_ne _ _ hu, GMap.lookup_insert_ne _ _ hr]
  exact h

/-- `authRecsOk` reads only the two auth buckets: buckets agreeing on them keep it. -/
theorem authRecsOk_congr (r r' : GMap GoString backend.BktData)
    (hu : r.lookup go!"authUsers" = r'.lookup go!"authUsers")
    (hr : r.lookup go!"authRoles" = r'.lookup go!"authRoles") (h : authRecsOk r) :
    authRecsOk r' := by
  unfold authRecsOk at *
  rw [← hu, ← hr]
  exact h

/-- **The server's `AEnv.RW`**: the backend's tracked buckets' client half at some value `r`, **the
rest buckets present** (what the stores' writers the workload does not reach would need:
`SetDowngradeInfo`'s `MustSaveDowngradeToBackend` puts in `cluster`, the alarm store's
`MustPutAlarm` in `alarm`, the auth store's writers in theirs, each fatal on a missing bucket;
2026-11-02, the cluster-rows stage, until then any value; the apply thread holds the half at its model
in `srvRestOwn` and never lends it). (#89 step 1c-A, 2026-12-05, coordinator-E #89 7442619791, option
(1); `notes/axiom-review/newauthstore-reqclause.md`, A, and `newauthstore-1c.md`) **The auth buckets
idle and decodable**: their part is `rbOwnIn` (no write of a session to them pending since the last
`Unlock` handed the part, so a read transaction begun later, `UserGet`'s, `UserList`'s and `RoleGet`'s
`ReadTx`, sees `r` there: `batchTxBuffered.Unlock` writes the puts back into the read buffer and
commits when a delete is pending, etcd-io/etcd#17119, the Go basis `authRecoverOk` also uses) and
`authRecsOk r` (every user record `proto.Unmarshal`s, with UTF-8 roles, every role record does). Every
lender of the right gives the auth buckets back so: the auth store's clauses (each writing method
`Unlock`s, the read-only ones write nothing), and the alarm store, the cluster and the lessor, which
take only their own buckets' parts (`srvRestRW_lend`). Until then the whole half `rbOwn γB r`, any
contents with any write pending: false for `auth.NewAuthStore`'s clauses (a holder could make the
records undecodable, in the writer's contents or only in the read view, and every reader of one
`lg.Panic`s). The other buckets are a part (`rbPart`), any write pending, as before. -/
def srvRestRW (γB : backend.BNames) : IProp GF :=
  iprop(∃ r, backend.rbOwnIn γB auth.authBkts r ∗ backend.rbPart γB (fun n => ¬ auth.authBkts n) r ∗
    ⌜restPresent r ∧ authRecsOk r⌝)

/-- **The cluster's write right** (#89 step 1c-A, 2026-12-05): the part of the cluster's buckets
(`members`, `members_removed`, `cluster`), present (`SetDowngradeInfo`'s `MustSaveDowngradeToBackend`
puts in `cluster`, fatal on a missing bucket). What `clusterApplyOk`'s and `clusterApplyRest`'s write
right lends (until then the whole `srvRestRW`): the cluster's rows write only its buckets. -/
def srvClusterRW (γB : backend.BNames) : IProp GF :=
  iprop(∃ r, backend.rbPart γB membership.clusterBkts r ∗
    ⌜∀ n, membership.clusterBkts n → (r.lookup n).isSome = true⌝)

/-- Contents agreeing with `r'` on the names `L` (present in `r'`) and with `r` elsewhere. -/
theorem rbMerge_exists (r r' : GMap GoString backend.BktData) (L : List GoString)
    (h : ∀ n ∈ L, (r'.lookup n).isSome = true) :
    ∃ m : GMap GoString backend.BktData, (∀ n ∈ L, m.lookup n = r'.lookup n) ∧
      (∀ n, n ∉ L → m.lookup n = r.lookup n) := by
  induction L with
  | nil => exact ⟨r, fun _ hn => absurd hn List.not_mem_nil, fun _ _ => rfl⟩
  | cons a L ih =>
    obtain ⟨m, h1, h2⟩ := ih (fun n hn => h n (List.mem_cons.mpr (Or.inr hn)))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons.mpr (Or.inl rfl)))
    refine ⟨m.insert a v, fun n hn => ?_, fun n hn => ?_⟩
    · by_cases e : n = a
      · subst e; rw [GMap.lookup_insert, hv]
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]
        exact h1 n ((List.mem_cons.mp hn).resolve_left e)
    · have e : n ≠ a := fun e => hn (List.mem_cons.mpr (Or.inl e))
      rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]
      exact h2 n (fun h' => hn (List.mem_cons.mpr (Or.inr h')))

/-- **The write right lends the part of any finite set `S` of buckets not the auth store's**
(#89 step 1c-A), with the rest buckets present, given back at any contents with `S` present: the
auth buckets stay idle and decodable, the others as they were. -/
theorem srvRestRW_lend [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (γB : backend.BNames)
    (S : GoString → Prop) (L : List GoString)
    (hS : ∀ n, S n ↔ n ∈ L) (hA : ∀ n, S n → ¬ auth.authBkts n) :
    srvRestRW (GF := GF) γB ⊢ ∃ r : GMap GoString backend.BktData,
      backend.rbPart γB S r ∗ ⌜restPresent r⌝ ∗
      (∀ r' : GMap GoString backend.BktData, ⌜∀ n, S n → (r'.lookup n).isSome = true⌝ -∗
        backend.rbPart γB S r' -∗ srvRestRW γB) := by
  have hset : ∀ n, (¬ auth.authBkts n) ↔ (S n ∨ (¬ auth.authBkts n ∧ ¬ S n)) := by
    intro n
    by_cases hs : S n
    · exact ⟨fun _ => Or.inl hs, fun _ => hA n hs⟩
    · exact ⟨fun h => Or.inr ⟨h, hs⟩, fun h => h.elim (fun h' => absurd h' hs) And.left⟩
  have hd : ∀ n, S n → (¬ auth.authBkts n ∧ ¬ S n) → False := fun _ h1 h2 => h2.2 h1
  iintro Hrw
  iunfold srvRestRW at Hrw
  icases Hrw with ⟨%r, Ha, Hn, %Hp⟩
  ihave Hn := (backend.rbPart_set (GF := GF) γB (fun n => ¬ auth.authBkts n)
    (fun n => S n ∨ (¬ auth.authBkts n ∧ ¬ S n)) r hset).1 $$ Hn
  icases (backend.rbPart_split (GF := GF) γB S (fun n => ¬ auth.authBkts n ∧ ¬ S n) r hd).1 $$ Hn
    with ⟨HS, Ho⟩
  iexists r
  iframe HS
  isplitr
  · ipureintro; exact Hp.1
  iintro %r' %hr' HS'
  obtain ⟨m, h1, h2⟩ := rbMerge_exists r r' L (fun n hn => hr' n ((hS n).2 hn))
  have hnL : ∀ n, auth.authBkts n → n ∉ L := fun n ha hn => hA n ((hS n).2 hn) ha
  iunfold srvRestRW
  iexists m
  isplitl [Ha]
  · iapply (backend.rbOwnIn_congr (GF := GF) γB auth.authBkts r m (fun n hn => (h2 n (hnL n hn)).symm)).1 $$ Ha
  isplitl [HS' Ho]
  · iapply (backend.rbPart_set (GF := GF) γB (fun n => ¬ auth.authBkts n)
      (fun n => S n ∨ (¬ auth.authBkts n ∧ ¬ S n)) m hset).2
    iapply (backend.rbPart_split (GF := GF) γB S (fun n => ¬ auth.authBkts n ∧ ¬ S n) m hd).2
    isplitl [HS']
    · iapply (backend.rbPart_congr (GF := GF) γB S r' m (fun n hn => (h1 n ((hS n).1 hn)).symm)).1 $$ HS'
    · iapply (backend.rbPart_congr (GF := GF) γB (fun n => ¬ auth.authBkts n ∧ ¬ S n) r m
        (fun n hn => (h2 n (fun hL => hn.2 ((hS n).2 hL))).symm)).1 $$ Ho
  ipureintro
  refine ⟨fun n hn => ?_, authRecsOk_congr r m ?_ ?_ Hp.2⟩
  · by_cases hL : n ∈ L
    · rw [h1 n hL]; exact hr' n ((hS n).2 hL)
    · rw [h2 n hL]; exact Hp.1 n hn
  · exact (h2 _ (hnL _ (Or.inr (Or.inl rfl)))).symm
  · exact (h2 _ (hnL _ (Or.inr (Or.inr rfl)))).symm

/-- **The server's `AEnv.RO` with its objects' backend parts `H`** (D22 receiver epochs, S7c,
2026-10-23): `srvRestOwn` and `H`, the halves of the backend fields of the objects that write the
backend (the alarm store's, the auth store's `authBeOn`), (#89 piece E, 2026-12-24) at the rest state, which the alarm
store's part reads (`srvAlarmTie`: its set is the alarm bucket's): the apply thread holds them
with the rest buckets; the objects' writers' contracts take them in their write right
(`srvRestRWH`), so that each names the backend the object is on, and their `Recover`s replace
them. -/
def srvRestOwnH (M : auth.AuthMode) (γB : backend.BNames) (c : Loc) (H : apply.RestM → IProp GF)
    (r : apply.RestM) : IProp GF :=
  iprop(srvRestOwn M γB c r ∗ H r)

/-- The ordinary rest resource holds one raw part for all non-cluster
buckets. The crash writer separates out the protected lease client. -/
def srvRestPart (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (r : backend.Data) :
    IProp GF :=
  if secured then iprop(backend.rbCell true γB mvcc.leaseName r ∗
    backend.rbPart γB (fun n => restSet M n ∧ n ≠ mvcc.leaseName) r)
  else backend.rbPart γB (restSet M) r

def srvRestOwnAt (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (c : Loc)
    (r : apply.RestM) : IProp GF :=
  iprop(backend.rbOwnIn γB membership.clusterBkts r.bk ∗
    srvRestPart secured M γB r.bk ∗ (membership.clusterMem c r.mem ∗ membership.clusterVerTie c r.bk) ∗
    ⌜memIdOk r.mem ∧ restPresent r.bk⌝)

def srvRestOwnAtH (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (c : Loc) (H : apply.RestM → IProp GF)
    (r : apply.RestM) : IProp GF :=
  iprop(srvRestOwnAt secured M γB c r ∗ H r)

theorem srvRestOwnAtH_false (M : auth.AuthMode) (γB : backend.BNames) (c : Loc) (H : apply.RestM → IProp GF) :
    srvRestOwnAtH false M γB c H = srvRestOwnH M γB c H := rfl

/-- The server's rest predicate records which client owns the lease
bucket. A backend with an ordinary writer always has the raw client. -/
def srvRestShape (E : apply.AEnv GF) (γB : backend.BNames) (cl : Loc) (H : apply.RestM → IProp GF) : Prop :=
  ∃ secured : Bool, E.RO = srvRestOwnAtH secured E.authMode γB cl H ∧
    (E.PrB = (fun _ _ => iprop(True)) → secured = false)

theorem srvRestShape_raw {E : apply.AEnv GF} {γB : backend.BNames} {cl : Loc} {H : apply.RestM → IProp GF}
    (h : E.RO = srvRestOwnH E.authMode γB cl H) : srvRestShape E γB cl H :=
  ⟨false, h, fun _ => rfl⟩

/-- **The server's `AEnv.RW` with its objects' backend parts `H`** (S7c). -/
def srvRestRWH (γB : backend.BNames) (H : IProp GF) : IProp GF := iprop(srvRestRW γB ∗ H)

/-- **`RW` lends `X`** (persistent; S7c): a write right holding the resources `X` a contract's
writes take and give back (`srvRestRWH` lends each object's part). -/
def rwLens (RW X : IProp GF) : IProp GF := iprop(□ (RW -∗ X ∗ (X -∗ RW)))

instance rwLens_persistent (RW X : IProp GF) : Persistent (rwLens RW X) := by
  unfold rwLens; infer_instance

/-- (I-R; G1, D67 lead 21) The unissued write right (`False`, the server's `srvEnvOk`) lends anything. -/
theorem rwLens_false (X : IProp GF) : ⊢ rwLens (GF := GF) iprop(False) X := by
  iunfold rwLens
  iintro !> Hf
  iexfalso; iexact Hf

/-- The schema auth backend `*authBackend` `abl` as an interface value. -/
abbrev authBkIface (abl : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.authBackend.ty)
    #abl

/-- **The auth store `st` is on the real backend at `be`** (D22 receiver epochs, S7c, 2026-10-23;
not persistent): its user's half of `st.be` (the other half `beMu`'s, `auth.beP`), a schema auth
backend over `be` with a logger (read-only). -/
def authBeOn (st be : Loc) : IProp GF :=
  iprop(∃ (abl lg : Loc), ⌜lg ≠ null⌝ ∗
    auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} authBkIface abl ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"be" abl ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #be : GoInterface) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"lg" abl ↦□ lg)

/-- The schema membership backend `*membershipBackend` `mbl` as an interface value. -/
abbrev clusterBkIface (mbl : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty)
    #mbl

/-- **The cluster `c`'s `be` field is on the real backend at `be`** (D22 receiver epochs, S7e,
2026-10-23, then named `clusterBeOn`; not persistent): its `be` field, owned (no lock guards it: the
apply thread is its only reader and writer, `SetBackend` included), a schema membership backend over
`be` with a logger (read-only). -/
def clusterBeField (c be : Loc) : IProp GF :=
  iprop(∃ (mbl lg : Loc), ⌜lg ≠ null⌝ ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"be" c ↦
      clusterBkIface mbl ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"be" mbl ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #be : GoInterface) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"lg" mbl ↦□ lg)

/-- **The cluster `c` is on the real backend at `be`, with the apply thread's share of its version
slot** (not persistent): its `be` field (`clusterBeField`) and (AR-8, 2026-12-02,
`notes/axiom-review/recover-translated.md`) the apply thread's share of the lock's version ghost variable
(`membership.rcVerApp`), which the writers of `c.version` (`SetVersion`, `Recover`) take with the
field. -/
def clusterBeOn (c be : Loc) : IProp GF :=
  iprop(clusterBeField c be ∗ membership.rcVerApp c)

/-- (k0, ledger 2026-12-12, (a′)) **`clusterBeOn` at the lock's URL map `U`**: the `be` field and the apply thread's
share of the version slot of the lock at `U` (`isRaftClusterV c γcv U`): what `RaftCluster.Recover` re-closes the lock
at, so its premise on the loaded members' URLs is about this `U`. -/
def clusterBeOnU (c be : Loc) (U : w64 → Option (List GoString)) : IProp GF :=
  iprop(clusterBeField c be ∗ ∃ (γcv : GName) (b : Bool),
    membership.isRaftClusterV c γcv U ∗ membership.rcVerSh γcv b)

/-- `clusterBeOn` is `clusterBeOnU` at some `U`. -/
theorem clusterBeOn_U (c be : Loc) :
    clusterBeOn (GF := GF) c be ⊣⊢ ∃ U, clusterBeOnU c be U := by
  unfold clusterBeOn clusterBeOnU membership.rcVerApp membership.rcVerAppAt
  constructor
  · iintro ⟨Hf, %γcv, %b, ⟨%U, #Hc⟩, Hg⟩
    iexists U; iframe Hf; iexists γcv, b; iframe Hc Hg
  · iintro ⟨%U, Hf, %γcv, %b, #Hc, Hg⟩
    iframe Hf; iexists γcv, b; iframe Hg; iexists U; iexact Hc

/-- `schema.ClusterDowngradeKeyName` (`server/storage/schema/bucket.go:91`, the `cluster` bucket's key of the
downgrade record). -/
def apply.clusterDowngradeKey : GoString := go!"downgrade"

/-- **The member's strings are valid UTF-8** (its name, peer URLs and client URLs): `json.Marshal` coerces
invalid UTF-8 to U+FFFD, so only then does `json.Unmarshal` of `memberEnc mm` give back `mm`
(`notes/axiom-review/members-decode.md`; `examples/axiomcx/membucketsdef`, `TestInvalidUTF8`). -/
def apply.MemberM.utf8Ok (mm : apply.MemberM) : Prop :=
  utf8Valid mm.name ∧ (∀ u ∈ mm.peerURLs, utf8Valid u) ∧ ∀ u ∈ mm.clientURLs, utf8Valid u

/-- **The membership buckets of an image of the members `ms`** (B1, 2026-12-04, coordinator-E #50
7402647883: defined; from D22 receiver epochs, S8d, W6, 2026-10-25, until then an opaque of the cluster
`c` with no law, `notes/recover-proof.md`, "B1 (2026-12-04)"; review `notes/axiom-review/membuckets-def.md`).
The `members`, `members_removed` and `cluster` buckets (`mem`, `rem`, `cl`; an absent bucket reads empty,
as Go's `UnsafeForEach`/`UnsafeRange` visit nothing in it) are as the apply thread writes them:

* `members`: each member of `ms` under its own id's key (`memberKey id`), its JSON (`memberEnc mm`) with
  its id the key's (`mm.id = id`: otherwise `json.Unmarshal` sets `ID` from the JSON, `TestKeyIdMismatch`)
  and its strings valid UTF-8 (`utf8Ok`), and nothing else: so `MustReadMembersFromBackend` decodes the
  bucket to exactly `ms` (`membersDecode`, a non-nil member per key);
  (recover-proof, 2026-12-04, ledger; #50 7423479027) and its peer-URL nil flag set only on an empty list
  (`peerNil = true → peerURLs = []`): `memberEnc` reads the flag only then (`memberEncB`), so the bytes cannot tell
  a flagged member with peer URLs from an unflagged one, while `memberAt` ties the flag to a nil slice; without it
  `RaftCluster.Recover.spec` was false (`notes/recover-proof.md`, "recover-proof (2026-12-04)"). `restModel`'s
  members satisfy it (`restModel_peerCanon`);
* `members_removed`: empty (no member removed: `rcLockInv`'s empty `removed`);
* `cluster`: no version, or the one `SetVersion` saves (`semverNorm v`) of a version `semver.MustParse`
  parses and `MustDetectDowngrade` accepts for this server (`semverValid`, `semverAtMostServer`), and no
  downgrade record.

(B6, B6′) It says nothing of a cluster: until 2026-12-04 the opaque's docstring also said the members
include `c`'s local member and are the static cluster's with the directory's peer URLs, which no predicate
of the buckets alone can say; `RaftCluster.Recover.spec` takes them as its premise B6′ instead (the
loaded members' peer URLs, so their ids, are the cluster's in-memory ones'). -/
def membership.memBucketsOk (ms : GMap w64 apply.MemberM)
    (mem rem cl : Option backend.BktData) : Prop :=
  -- `members`: each member of `ms` under its own id's key, its JSON, its strings valid UTF-8 ...
  (∀ id mm, ms !! id = some mm →
    mm.id = id ∧ (mem.getD ∅).lookup (apply.memberKey id) = some (apply.memberEnc mm) ∧ mm.utf8Ok ∧
      -- (recover-proof, 2026-12-04) its peer-URL nil flag only on an empty list
      (mm.peerNil = true → mm.peerURLs = [])) ∧
  -- ... and nothing else
  (∀ k v, (mem.getD ∅).lookup k = some v → ∃ id, k = apply.memberKey id ∧ (ms !! id).isSome) ∧
  -- `members_removed`: empty
  (∀ k, (rem.getD ∅).lookup k = none) ∧
  -- `cluster`: no version, or the one `SetVersion` saves for an accepted request version ...
  (∀ s, (cl.getD ∅).lookup apply.clusterVersionKey = some s →
    ∃ v, s = apply.semverNorm v ∧ apply.semverValid v ∧ apply.semverAtMostServer v) ∧
  -- ... and no downgrade record
  (cl.getD ∅).lookup apply.clusterDowngradeKey = none

/-- **The tracked buckets `r` hold an image of the members `ms`** (`memBucketsOk` of its three
membership buckets; what `RaftCluster.Recover`'s axiom takes). (B6, 2026-12-04: until then also of a
cluster `c`, which the opaque took.) -/
def membership.clusterImageOk (r : GMap GoString backend.BktData)
    (ms : GMap w64 apply.MemberM) : Prop :=
  membership.memBucketsOk ms (r.lookup go!"members") (r.lookup go!"members_removed")
    (r.lookup go!"cluster")

/-- (#89 step 3 P2, a8, coordinator-E #89 7603320469 T1; piece E) **The alarm store `al` on `be` at the rest state `r`**:
the store's user's half at the set `S` whose image `r`'s alarm bucket holds (`alarmBk S`), every alarm of it
`NOSPACE` (the alarms this deployment proposes: `apply.alarmActOk`). What the alarm store's calls
(`apply.isAlarmStore`) take from the server's rest resource. -/
def srvAlarmTie (al be : Loc) (r : apply.RestM) : IProp GF :=
  iprop(∃ S : AlarmSet, alarmSt al be S ∗
    ⌜CorruptionCheck.noSpaceOnly S ∧ r.bk.lookup go!"alarm" = some (alarmBk S)⌝)

/-- The tie reads only the rest state's alarm bucket. -/
theorem srvAlarmTie_congr (al be : Loc) {r r' : apply.RestM}
    (h : r'.bk.lookup go!"alarm" = r.bk.lookup go!"alarm") :
    srvAlarmTie (GF := GF) al be r ⊢ srvAlarmTie al be r' := by
  unfold srvAlarmTie
  iintro ⟨%S, HS, %hS⟩
  iexists S; iframe HS; ipureintro; rw [h]; exact hS

/-- **The server's objects on the backend at `be`** (D22 receiver epochs, S7c, S7e): the alarm
store `al`'s tie to the rest state `r`'s alarm bucket (`srvAlarmTie`; #89 piece E, 2026-12-24: until then at no alarm), the auth store `st`'s and the lessor `lp`'s user halves of their backend fields and
the cluster `c`'s field, the server's `H` of its environment's rest resource and write right
(`srvRestOwnH`, `srvRestRWH`). (k0, ledger 2026-12-12, (a′)) The cluster's at its lock's URL map `U`
(`clusterBeOnU`), the servers' at the boot members' (`memUrls (memBoot γ.boot)`), what `RaftCluster.Recover` re-closes. -/
def srvObjsOn (al st lp c be : Loc) (U : w64 → Option (List GoString)) (r : apply.RestM) : IProp GF :=
  iprop(srvAlarmTie al be r ∗ authBeOn st be ∗ lease.lessorBeOn lp be ∗ clusterBeOnU c be U)

/-- The tie at a rest state whose alarm bucket is the store's set's image. -/
theorem srvAlarmTie_intro (al be : Loc) (r : apply.RestM) (S : AlarmSet) (hS : CorruptionCheck.noSpaceOnly S)
    (h : r.bk.lookup go!"alarm" = some (alarmBk S)) :
    alarmSt (GF := GF) al be S ⊢ srvAlarmTie al be r := by
  unfold srvAlarmTie
  iintro H; iexists S; iframe H; ipureintro; exact ⟨hS, h⟩

/-- **The alarm store at the alarm bucket `b`** (#89 piece E): its tie at any rest state whose alarm bucket is `b`. What
a new backend's store is known by before the rest state is assembled (a received snapshot: `b` the image's). -/
def srvAlarmAt (al be : Loc) (b : Option backend.BktData) : IProp GF :=
  iprop(∀ r : apply.RestM, ⌜r.bk.lookup go!"alarm" = b⌝ -∗ srvAlarmTie al be r)

theorem srvAlarmAt_intro (al be : Loc) (b : Option backend.BktData) (S : AlarmSet)
    (hS : CorruptionCheck.noSpaceOnly S) (h : b = some (alarmBk S)) :
    alarmSt (GF := GF) al be S ⊢ srvAlarmAt al be b := by
  unfold srvAlarmAt
  iintro H %r %hr
  iapply srvAlarmTie_intro al be r S hS (hr.trans h) $$ H

/-- The objects of a store at the set `S`, at any rest state holding `S`'s image. -/
theorem srvObjsOn_intro (al st lp c be : Loc) (U : w64 → Option (List GoString)) (S : AlarmSet)
    (hS : CorruptionCheck.noSpaceOnly S) :
    alarmSt (GF := GF) al be S ∗ authBeOn st be ∗ lease.lessorBeOn lp be ∗ clusterBeOnU c be U ⊢
      ∀ r : apply.RestM, ⌜r.bk.lookup go!"alarm" = some (alarmBk S)⌝ -∗ srvObjsOn al st lp c be U r := by
  iintro ⟨Hal, Hr⟩ %r %hr
  unfold srvObjsOn
  iframe Hr
  iapply srvAlarmTie_intro al be r S hS hr $$ Hal

/-- The objects move to a rest state with the same alarm bucket: only the alarm store's part reads the rest state. -/
theorem srvObjsOn_congr (al st lp c be : Loc) (U : w64 → Option (List GoString)) {r r' : apply.RestM}
    (h : r'.bk.lookup go!"alarm" = r.bk.lookup go!"alarm") :
    srvObjsOn (GF := GF) al st lp c be U r ⊢ srvObjsOn al st lp c be U r' := by
  unfold srvObjsOn
  iintro ⟨Hal, Hr⟩
  iframe Hr
  iapply (srvAlarmTie_congr (GF := GF) al be h) $$ Hal

/-- **The server's objects but the alarm store's** (#89 piece E): what the write right holds beside the buckets. -/
def srvObjs0 (st lp c be : Loc) (U : w64 → Option (List GoString)) : IProp GF :=
  iprop(authBeOn st be ∗ lease.lessorBeOn lp be ∗ clusterBeOnU c be U)

/-- **`RO` lends `X`** (persistent; S7e): a rest resource holding, at every value, the resources
`X` a contract's writes take at that value and give back at another (`srvRestOwnH`'s). -/
def roLens (RO X : apply.RestM → IProp GF) : IProp GF :=
  iprop(□ ∀ r : apply.RestM, RO r -∗ X r ∗ (∀ r' : apply.RestM, X r' -∗ RO r'))

instance roLens_persistent (RO X : apply.RestM → IProp GF) : Persistent (roLens RO X) := by
  unfold roLens; infer_instance

/-- **`RO` lends `X`, given back at a value with the same alarm bucket** (persistent; #89 step 3 T1,
2026-12-10): `roLens` for a contract whose writes leave the alarm bucket (the cluster's), so that the
rest resource's alarm tie (`srvRestOwnH`'s `srvAlarmTie`, which reads that bucket) stays with `RO`. -/
def roLensA (RO X : apply.RestM → IProp GF) : IProp GF :=
  iprop(□ ∀ r : apply.RestM, RO r -∗ X r ∗
    (∀ r' : apply.RestM, ⌜r'.bk.lookup go!"alarm" = r.bk.lookup go!"alarm"⌝ -∗ X r' -∗ RO r'))

instance roLensA_persistent (RO X : apply.RestM → IProp GF) : Persistent (roLensA RO X) := by
  unfold roLensA; infer_instance

/-- **The server may grant every lease** (the lease-grant stage, 2.9, S2; persistent): every id is
one its lessor may grant (`leaseGranted`). What `srvRest`'s leased arm carries to `applyEntryNormal`
(`grantPermRq`). True of a server whose cluster grants leases (its guard holds of every id). (The
lease-expiry plan's X2, 2026-11-04: until then also the lessor monotone, `lessorModeIs … true`,
false in the revocable mode.) (X7, 2026-11-04) And the lessor's mode at the environment's lease mode
(`lessorModeIs … (decide (E.lm = .mono))`, `srvSnapRO`'s): revocable at `E.lm = .revocable`, what
`applyEntryNormal` hands a revocation (`revokeOwn`). -/
def srvGrantable (E : apply.AEnv GF) : IProp GF :=
  iprop(□ (∀ id : w64, lease.leaseGranted (mvcc.api.mvccLeases E.γ) id) ∗
    lease.lessorModeIs (mvcc.api.mvccLeases E.γ) (decide (E.lm = .mono)))

instance srvGrantable_persistent (E : apply.AEnv GF) : Persistent (srvGrantable (GF := GF) E) := by
  unfold srvGrantable; infer_instance

/-- **The revocable-mode grant ids of the applied log's entries with data** (E3 (c)): the apply
thread applies no entry without data, so these are the ids it can have granted. -/
def srvGrantLog (A : List EntryModel) : List w64 :=
  logRevGrantIds .revocable (A.filter fun m => decide (m.data ≠ []))

theorem srvGrantLog_snoc_sub (A : List EntryModel) (m : EntryModel) (u : w64)
    (h : u ∈ srvGrantLog A) : u ∈ srvGrantLog (A ++ [m]) := by
  unfold srvGrantLog at h ⊢
  rw [List.filter_append]
  unfold logRevGrantIds at h ⊢
  rw [List.filterMap_append]
  exact List.mem_append_left _ h

theorem srvGrantLog_snoc_data (A : List EntryModel) (m : EntryModel) (hd : m.data ≠ []) :
    srvGrantLog (A ++ [m]) = srvGrantLog A ++ (entryRevGrantId .revocable m).toList := by
  unfold srvGrantLog
  rw [List.filter_append]
  have h1 : [m].filter (fun m => decide (m.data ≠ [])) = [m] := by simp [hd]
  rw [h1]
  exact logRevGrantIds_snoc _ _ _

/-- **The ids the lessor ever had, `U`, at the applied log `A`** (the lease-expiry plan's E3 (c),
2026-11-05): none in a cluster that grants none; in the revocable mode, each the revocable-mode grant
id of an entry of `A` with data (`srvGrantLog`), so that a grant's id, distinct from the log's earlier ones,
is new to `U`. -/
def srvEverOk (E : apply.AEnv GF) (A : List EntryModel) (U : List w64) : Prop :=
  (E.lg = false → U = []) ∧ (E.lm = .revocable → ∀ u ∈ U, u ∈ srvGrantLog A)

/-- **The apply thread's half of the ids the lessor ever had** (E3 (c)): `apply.everOwn` at some
`U` good for `A` (`srvEverOk`). -/
def srvEver (E : apply.AEnv GF) (A : List EntryModel) : IProp GF :=
  iprop(∃ U : List w64, apply.everOwn E U ∗ ⌜srvEverOk E A U⌝)

/-- **The requests of the table `T`'s leases** (the lease-expiry plan's S2–S4, F7, DRAFT
2026-11-05; persistent): every lease of the table was requested at the table's TTL
(`lease.leaseReqIs`), as `Grant` issued it (`grantAnswer`'s). What a snapshot's `Recover` needs of
a record whose id the lessor had before (its request premise). -/
def srvReqs (E : apply.AEnv GF) (T : LeaseTable) : IProp GF :=
  iprop(□ ∀ p : w64 × w64, ⌜p ∈ T⌝ -∗ lease.leaseReqIs (mvcc.api.mvccLeases E.γ) p.1 p.2)

instance srvReqs_persistent (E : apply.AEnv GF) (T : LeaseTable) :
    Persistent (srvReqs (GF := GF) E T) := by
  unfold srvReqs; infer_instance

open Iris.ProofMode in
/-- A smaller table's requests. -/
theorem srvReqs_sub (E : apply.AEnv GF) (T T' : LeaseTable) (h : ∀ p ∈ T', p ∈ T) :
    srvReqs (GF := GF) E T ⊢ srvReqs E T' := by
  unfold srvReqs
  iintro #H !> %p %hp
  iapply H; ipureintro; exact h p hp

open Iris.ProofMode in
/-- The empty table's. -/
theorem srvReqs_nil (E : apply.AEnv GF) : ⊢ srvReqs (GF := GF) E [] := by
  unfold srvReqs
  iintro !> %p %hp
  exact absurd hp List.not_mem_nil

/-- `srvReqs` in a cluster that grants leases, `True` otherwise (persistent). -/
def srvReqsIf (E : apply.AEnv GF) (T : LeaseTable) : IProp GF :=
  if E.lg then srvReqs E T else iprop(True)

instance srvReqsIf_persistent (E : apply.AEnv GF) (T : LeaseTable) :
    Persistent (srvReqsIf (GF := GF) E T) := by
  unfold srvReqsIf; split <;> infer_instance

/-- **The rest buckets at a table `T` and an image `r`** (internal: the laws' common form). (The
lease-expiry plan's S2–S4, Q-S6 (A-ii), 2026-11-05) The records' TTLs `f` at least the table's
requests (`leaseTTLsGeReq`); (F7, DRAFT 2026-11-05) the requests themselves (`srvReqs`). (#90 pg54, approved #84
7606839405) And each the TTL a lessor of the cluster's minimum `E.mt` gives its request (`leaseTTLsMt`). -/
def srvRestAt (E : apply.AEnv GF) (T : LeaseTable) (r : apply.RestM) : IProp GF :=
  if E.lg then
    iprop((∃ f : w64 → w64, ⌜leaseTTLsGeReq T f ∧ leaseTTLsMt E.mt T f⌝ ∗ E.RO (apply.restLeasesWith f T.ids r)) ∗
      apply.ltHalf E T.ids ∗ srvGrantable E ∗ srvReqs E T)
  else E.RO r

/-- (Lease timing S5 stage B, ledger 2026-12-07) **The apply thread's lease-primary claim after the applied
log `A`**: the claim of the committed log through `A` (`kvClaim`; no-mode N3: the auth-on arm, the claim
`dispatch.spec` is called at). -/
def srvClaimM [GooseExts] (γr : ReadNames) (A : List EntryModel) : w64 :=
  kvClaim γr.kv A

/-- (claim tie step 4, A3) With no raft prefix, the claim of `A`. -/
theorem srvClaimM_pre_nil [GooseExts] (γr : ReadNames) (A : List EntryModel)
    (_h : γr.raft.pre = []) : srvClaimM γr A = kvClaim γr.kv A := rfl

/-- **The apply thread's rest buckets at the applied log `A`** (`AEnv.RO` at `restModel` of the
log through `A`, from the start's consistent index and the boot log). (The lease-grant stage, 2.9,
2026-11-03) In a cluster that grants leases (`E.lg`), with the record of every lease of the applied
table (`appliedTable`), at some TTLs (`∃ f`, B1; since S2–S4, Q-S6 (A-ii), at least the
table's requests), the apply thread's half of the lessor's live set
at those ids (`ltHalf`) and `srvGrantable`; at `E.lg = false` what it was (`srvRestB_false`). (The
lease-expiry plan's E3 (c), 2026-11-05) In a cluster that grants leases, also the apply thread's
half of the ids the lessor ever had (`srvEver`). -/
def srvRestB (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (A : List EntryModel) : IProp GF :=
  if E.lg then
    iprop(srvRestAt E (appliedTable γr A) (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) ∗
      srvEver E A)
  else E.RO (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))

/-- In a cluster that grants none, what it was. -/
theorem srvRestB_false (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (h : E.lg = false) :
    srvRestB E γr k0 A = E.RO (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) := by
  unfold srvRestB; rw [h]; rfl

/-- **`srvRestB` at a given lease table `T`** (auth-lease S3a, Draft rev 5 §4, form decided by
etcd-grove-81: the table a parameter, since `InvRest` is below the mode-`on` model; `srvRestM` in
`ApplyRDefs` instantiates it at `appliedTableM`). -/
def srvRestTB (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (T : LeaseTable) (A : List EntryModel) : IProp GF :=
  if E.lg then
    iprop(srvRestAt E T (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) ∗ srvEver E A)
  else E.RO (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))

theorem srvRestB_eq_T (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvRestB E γr k0 A = srvRestTB E γr k0 (appliedTable γr A) A := rfl

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **The apply thread's rest buckets at the
applied log `A`, with its half of the claim ghost** at the claim of the log through `A` (`srvClaimM`): the
rows `srvRestB`. -/
def srvRest (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (A : List EntryModel) : IProp GF :=
  iprop(srvRestB E γr k0 A ∗ apply.claimHalf E (kvClaim γr.kv (γr.raft.pre ++ A)) ∗ srvTag E γr A)

/-- (the claim tie's ghost) **`srvRest` at a given lease table `T` and claim `c`**: the rows `srvRestTB`, the
apply thread's half of the claim ghost at `c`. -/
def srvRestT (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (T : LeaseTable) (c : w64) (A : List EntryModel) :
    IProp GF :=
  iprop(srvRestTB E γr k0 T A ∗ apply.claimHalf E c ∗ srvTag E γr A)

theorem srvRest_eq_T (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvRest E γr k0 A = srvRestT E γr k0 (appliedTable γr A) (kvClaim γr.kv (γr.raft.pre ++ A)) A := rfl

/-- At `E.lg = false` the table does not matter. -/
theorem srvRestTB_lg_false (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (T T' : LeaseTable) (A : List EntryModel)
    (h : E.lg = false) : srvRestTB E γr k0 T A = srvRestTB E γr k0 T' A := by
  unfold srvRestTB; rw [h]; rfl

open Iris.ProofMode in
/-- **The receive side's refutation of the leased arm** (2.9, S-A; the lease-expiry plan's X2,
2026-11-04, mode-generic): a revocable lessor (`applySnapshot`'s pre) whose mode is `decide (m =
mono)` (`lease.srvInv`'s, `srvSnapRO`'s) at a mode `m` other than `revocable` whose grant flag is
the environment's: so `m = none`, the cluster grants none, and the image is what it was. (Until then
`srvGrantable` carried the monotone mode, which refuted a revocable lessor in any granting cluster;
the revocable mode's granting cluster is restored from a snapshot only from S4 on.) -/
theorem srvRestB_revocable [go_etcd_io.etcd.server.v3.lease.Assumptions] (E : apply.AEnv GF)
    (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : lease.Mode) (hm : m ≠ .revocable)
    (hlg : E.lg = decide (m ≠ .none)) :
    lease.lessorModeIs (mvcc.api.mvccLeases E.γ) (decide (m = .mono)) ∗ lease.lessorRevocable (mvcc.api.mvccLeases E.γ) ∗
      srvRestB E γr k0 A ⊢
      ⌜E.lg = false⌝ ∗ E.RO (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) := by
  cases m with
  | none =>
    have h : E.lg = false := by simpa using hlg
    rw [srvRestB_false E γr A h]
    iintro ⟨-, -, H⟩; iframe H; ipureintro; exact h
  | mono =>
    iintro ⟨#Hm, #Hrv, -⟩
    ihave %Hab := lease.lessorModeIs_agree (mvcc.api.mvccLeases E.γ) false (decide (lease.Mode.mono = .mono))
      $$ [$Hrv $Hm]
    simp at Hab
  | revocable => exact absurd rfl hm

open Iris.ProofMode in
/-- In a cluster that grants none, the ids are none. -/
theorem srvEver_false (E : apply.AEnv GF) (A : List EntryModel) (h : E.lg = false) :
    ⊢ srvEver (GF := GF) E A := by
  iunfold srvEver
  iexists []
  rw [apply.everOwn_false E [] h]
  isplitl
  · itrivial
  ipureintro; exact ⟨fun _ => rfl, fun _ u hu => absurd hu List.not_mem_nil⟩

open Iris.ProofMode in
/-- **`srvRestB` at the table and the image, with the ids** (at any `E.lg`). -/
theorem srvRestB_eq_at (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvRestB E γr k0 A ⊣⊢ srvRestAt E (appliedTable γr A)
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) ∗ srvEver E A := by
  unfold srvRestB
  cases h : E.lg
  · have hat : srvRestAt E (appliedTable γr A)
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) =
        E.RO (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) := by
      unfold srvRestAt; rw [h]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hat]
    constructor
    · iintro H; iframe H; iapply srvEver_false E A h
    · iintro ⟨H, -⟩; iexact H
  · simp only [↓reduceIte]
    exact .rfl

/-- **The ids one entry later** (the log only grows: `srvGrantLog_snoc_sub`). -/
theorem srvEverOk_snoc (E : apply.AEnv GF) (A : List EntryModel) (m : EntryModel) (U : List w64)
    (h : srvEverOk E A U) : srvEverOk E (A ++ [m]) U :=
  ⟨h.1, fun hm u hu => srvGrantLog_snoc_sub A m u (h.2 hm u hu)⟩

open Iris.ProofMode in
theorem srvEver_snoc (E : apply.AEnv GF) (A : List EntryModel) (m : EntryModel) :
    srvEver (GF := GF) E A ⊢ srvEver E (A ++ [m]) := by
  iunfold srvEver
  iintro ⟨%U, HU, %Hok⟩
  iexists U
  iframe HU
  ipureintro; exact srvEverOk_snoc E A m U Hok

/-- The ids after `grantIdsA`: those before, and a grant's own. -/
theorem grantIdsA_sub (rq : apply.IRRModel) (v3 : Bool) (out : apply.ApplyOut) (L : List w64)
    (u : w64) (hu : u ∈ apply.grantIdsA rq v3 out L) :
    u ∈ L ∨ (apply.dispatchKind rq = .leaseGrant ∧ ∃ g, rq.leaseGrant = some g ∧ u = g.id) := by
  by_cases hk : apply.dispatchKind rq = .leaseGrant
  · cases hgl : rq.leaseGrant with
    | none => rw [apply.grantIdsA_none _ _ _ _ hgl] at hu; exact .inl hu
    | some g =>
      cases out with
      | skipped => exact .inl hu
      | rejected => exact .inl hu
      | dispatched o sk =>
        simp only [apply.grantIdsA, apply.grantIds, hgl] at hu
        split at hu
        · cases o with
          | rejected e => exact .inl hu
          | applied l ns =>
            rcases List.mem_append.1 hu with hu | hu
            · exact .inl hu
            · exact .inr ⟨hk, g, rfl, List.mem_singleton.1 hu⟩
        · exact .inl hu
  · rw [apply.grantIdsA_nonGrant _ _ _ _ hk] at hu; exact .inl hu

/-- **The ids after a request's grant** (`grantIdsA`): an applied grant's id is the entry's
revocable-mode grant id; a grant only where the cluster grants. -/
theorem srvEverOk_grant (E : apply.AEnv GF) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (v3 : Bool) (out : apply.ApplyOut) (U : List w64)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hlg : apply.dispatchKind rq = .leaseGrant → E.lg = true)
    (h : srvEverOk E A U) : srvEverOk E (A ++ [m]) (apply.grantIdsA rq v3 out U) := by
  refine ⟨fun hf => ?_, fun hm u hu => ?_⟩
  · have hU := h.1 hf
    subst hU
    apply List.eq_nil_iff_forall_not_mem.2
    intro u hu
    rcases grantIdsA_sub rq v3 out [] u hu with hu | ⟨hk, -⟩
    · exact absurd hu List.not_mem_nil
    · rw [hlg hk] at hf; cases hf
  · rw [srvGrantLog_snoc_data A m hd]
    rcases grantIdsA_sub rq v3 out U u hu with hu | ⟨hk, g, hg, rfl⟩
    · exact List.mem_append_left _ (h.2 hm u hu)
    · apply List.mem_append_right
      have he : entryRevGrantId .revocable m = some g.id := by
        unfold entryRevGrantId rqRevGrantId
        rw [if_pos ht, hdec]
        simp [hk, hg]
      rw [he]; simp


/-- The ids the image holds records of: the table's in a cluster that grants leases, none
otherwise. -/
def srvIds (E : apply.AEnv GF) (T : List w64) : List w64 := if E.lg then T else []

/-- In a cluster that grants leases, the image's ids are the table's (auth-lease S3a2 §4). -/
theorem srvIds_lg (E : apply.AEnv GF) (T : List w64) (h : E.lg = true) : srvIds E T = T := by
  unfold srvIds; rw [if_pos h]

/-- `srvGrantable` in a cluster that grants leases, `True` otherwise (persistent). -/
def srvGrantIf (E : apply.AEnv GF) : IProp GF := if E.lg then srvGrantable E else iprop(True)

instance srvGrantIf_persistent (E : apply.AEnv GF) : Persistent (srvGrantIf (GF := GF) E) := by
  unfold srvGrantIf; split <;> infer_instance

open Iris.ProofMode in
/-- **`srvRestAt` opened, at any `E.lg`**: the image of `srvIds` at some `f` (at least the table's
requests where the cluster grants), its half, the permits. -/
theorem srvRestAt_open (E : apply.AEnv GF) (T : LeaseTable) (r : apply.RestM) :
    srvRestAt E T r ⊣⊢ ∃ f : w64 → w64, ⌜E.lg = true → leaseTTLsGeReq T f ∧ leaseTTLsMt E.mt T f⌝ ∗
      E.RO (apply.restLeasesWith f (srvIds E T.ids) r) ∗
      apply.ltHalf E (srvIds E T.ids) ∗ srvGrantIf E ∗ srvReqsIf E T := by
  unfold srvRestAt srvIds srvGrantIf srvReqsIf
  cases h : E.lg
  · simp only [Bool.false_eq_true, ↓reduceIte, apply.restLeasesWith_nil, apply.ltHalf, h]
    constructor
    · iintro H; iexists (fun _ => W64 0); iframe H
      isplitr
      · ipureintro; intro h'; cases h'
      isplitl <;> (try isplitl) <;> itrivial
    · iintro ⟨%_, -, H, -, -⟩; iexact H
  · simp only [↓reduceIte]
    constructor
    · iintro ⟨⟨%f, %Hf, H⟩, HL, #HG, #HQ⟩; iexists f; iframe H HL HG HQ; ipureintro; exact fun _ => Hf
    · iintro ⟨%f, %Hf, H, HL, #HG, #HQ⟩; iframe HL HG HQ; iexists f; iframe H; ipureintro; exact Hf trivial

open Iris.ProofMode in
/-- **The image through a writer that commutes with the lease records** (`g`: a conf change's
`ccRest`, a request's `restAfter`): open the image at some `r'`, close it at `g r'`. -/
theorem srvRestAt_map (E : apply.AEnv GF) (T : LeaseTable) (r : apply.RestM)
    (g : apply.RestM → apply.RestM)
    (hg : ∀ id t r, g (apply.restGrantT id t r) = apply.restGrantT id t (g r)) :
    srvRestAt E T r ⊢ ∃ r' : apply.RestM, E.RO r' ∗ (E.RO (g r') -∗ srvRestAt E T (g r)) := by
  iintro H
  ihave ⟨%f, %Hf, HR, HL, #HG, #HQ⟩ := (srvRestAt_open E T r).1 $$ H
  iexists _
  iframe HR
  iintro HR
  iapply (srvRestAt_open E T (g r)).2
  iexists f
  iframe HL HG HQ
  isplitr
  · ipureintro; exact Hf
  rw [← apply.restLeasesWith_comm g hg]
  iexact HR

open Iris.ProofMode in
/-- **Its permits give a request's** (`grantPermRq`): a grant only where the cluster grants. -/
theorem srvGrantIf_perm [go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions] (E : apply.AEnv GF) (rq : apply.IRRModel)
    (h : apply.dispatchKind rq = .leaseGrant → E.lg = true) :
    srvGrantIf E ⊢ apply.grantPermRq E rq := by
  by_cases hk : apply.dispatchKind rq = .leaseGrant
  · unfold srvGrantIf; rw [h hk]; simp only [↓reduceIte]
    iintro #HG
    iunfold srvGrantable at HG
    icases HG with ⟨#HG, -⟩
    iunfold apply.grantPermRq
    iintro !> %_ %g %_
    iapply HG
  · iintro -; iapply (apply.grantPermRq_of_not_grant E rq hk)

/-- **`srvRestB` opened, at any `E.lg`** (`srvRestAt_open`): what `applyEntryNormal` hands
`apply.Apply` (the image `rs`, the half at `T := srvIds …`, the permits). -/
theorem srvRestB_open (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvRestB E γr k0 A ⊢ ∃ f : w64 → w64, ⌜E.lg = true → leaseTTLsGeReq (appliedTable γr A) f ∧
        leaseTTLsMt E.mt (appliedTable γr A) f⌝ ∗
      E.RO (apply.restLeasesWith f (srvIds E (appliedTable γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))) ∗
      apply.ltHalf E (srvIds E (appliedTable γr A).ids) ∗ srvGrantIf E ∗
      srvReqsIf E (appliedTable γr A) ∗ srvEver E A := by
  iintro H
  ihave ⟨H, HU⟩ := (srvRestB_eq_at E γr A).1 $$ H
  ihave ⟨%f, %Hf, H1, H2, H3, H4⟩ := (srvRestAt_open E _ _).1 $$ H
  iexists f
  iframe H1 H2 H3 H4 HU
  ipureintro; exact Hf

open Iris.ProofMode in
/-- **`srvRestB` closed again** (`srvRestB_open`'s converse). -/
theorem srvRestB_close (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    (∃ f : w64 → w64, ⌜E.lg = true → leaseTTLsGeReq (appliedTable γr A) f ∧
        leaseTTLsMt E.mt (appliedTable γr A) f⌝ ∗
      E.RO (apply.restLeasesWith f (srvIds E (appliedTable γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))) ∗
      apply.ltHalf E (srvIds E (appliedTable γr A).ids) ∗ srvGrantIf E ∗
      srvReqsIf E (appliedTable γr A) ∗ srvEver E A) ⊢
      srvRestB E γr k0 A := by
  iintro ⟨%f, %Hf, H1, H2, H3, H4, HU⟩
  iapply (srvRestB_eq_at E γr A).2
  iframe HU
  iapply (srvRestAt_open E _ _).2
  iexists f
  iframe H1 H2 H3 H4
  ipureintro; exact Hf

open Iris.ProofMode in
/-- **The ids opened** (`srvEver`): the apply thread's half at some `U` good for `A`. -/
theorem srvEver_open (E : apply.AEnv GF) (A : List EntryModel) :
    srvEver (GF := GF) E A ⊢ ∃ U : List w64, apply.everOwn E U ∗ ⌜srvEverOk E A U⌝ := by
  iunfold srvEver; iintro H; iexact H

open Iris.ProofMode in
/-- **The ids closed again, one entry later, after a request** (`grantIdsA`). -/
theorem srvEver_grant (E : apply.AEnv GF) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (v3 : Bool) (out : apply.ApplyOut) (U : List w64)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hlg : apply.dispatchKind rq = .leaseGrant → E.lg = true) (h : srvEverOk E A U) :
    apply.everOwn (GF := GF) E (apply.grantIdsA rq v3 out U) ⊢ srvEver E (A ++ [m]) := by
  iintro HU
  iunfold srvEver
  iexists _
  iframe HU
  ipureintro; exact srvEverOk_grant E A m rq v3 out U ht hd hdec hlg h

open Iris.ProofMode in
/-- **A grant's id is new to the lessor** (`apply.grantFresh`, E3 (c)): in the monotone mode the
lessor's mode (`srvGrantIf`'s `lessorModeIs true`); in the revocable mode the id is new to `U`, whose
ids are the applied log's grant ids (`srvEverOk`), which the id is not (`hfr`); no grant otherwise. -/
theorem srvGrantFresh (E : apply.AEnv GF) (A : List EntryModel) (U : List w64) (rq : apply.IRRModel)
    (h : srvEverOk E A U) (hlg : apply.dispatchKind rq = .leaseGrant → E.lg = true)
    (hfr : E.lm = .revocable → apply.dispatchKind rq = .leaseGrant →
      ∀ g : apply.LeaseGrantModel, rq.leaseGrant = some g → g.id ∉ srvGrantLog A) :
    srvGrantIf E ⊢ apply.grantFresh E rq U := by
  unfold srvGrantIf srvGrantable
  iintro #HG
  iunfold apply.grantFresh
  iintro !> %hk %g %hg
  have hl := hlg hk
  irevert HG
  simp only [hl, ↓reduceIte]
  iintro ⟨-, #Hm⟩
  cases hm : E.lm with
  | none => exact absurd hm (apply.AEnv.lm_of_lg_true hl)
  | mono =>
    ileft
    irevert Hm
    simp only [hm, decide_true]
    iintro #Hm
    iexact Hm
  | revocable =>
    iright
    ipureintro
    intro hu
    exact hfr hm hk g hg (h.2 hm g.id hu)

open Iris.ProofMode in
/-- **The ids closed again, one entry later, unchanged.** -/
theorem srvEver_same (E : apply.AEnv GF) (A : List EntryModel) (m : EntryModel) (U : List w64)
    (h : srvEverOk E A U) :
    apply.everOwn (GF := GF) E U ⊢ srvEver E (A ++ [m]) := by
  iintro HU
  iunfold srvEver
  iexists _
  iframe HU
  ipureintro; exact srvEverOk_snoc E A m U h

open Iris.ProofMode in
/-- **The rest buckets at the start** (`NewServer`, 2.13): with an empty prefix the table is empty,
so the image is the boot's, at any TTLs; (E3 (c)) the lessor has had no lease. -/
theorem srvRestB_init (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (h : γr.raft.pre = []) :
    E.RO (restModelAt γr.kv.c0 γr.raft.raft.boot k0 []) ∗ apply.ltHalf E [] ∗ srvGrantIf E ∗
      apply.everOwn E [] ⊢ srvRestB E γr k0 [] := by
  have hT : srvIds E (appliedTable γr []).ids = [] := by
    unfold srvIds appliedTable; rw [h]; split <;> rfl
  have hT0 : (appliedTable γr []).ids = [] := by unfold appliedTable; rw [h]; rfl
  have hTn : appliedTable γr [] = [] := by unfold appliedTable; rw [h]; rfl
  iintro ⟨HR, HL, HG, HU⟩
  iapply srvRestB_close
  rw [hT, h, List.append_nil]
  iexists (fun _ => W64 0)
  rw [apply.restLeasesWith_nil]
  iframe HR HL HG
  isplitr
  · ipureintro; exact fun _ => ⟨leaseTTLsGeReq_of_ids_nil hT0 _, leaseTTLsMt_of_ids_nil hT0 _⟩
  isplitr
  · rw [hTn]; unfold srvReqsIf; split
    · iapply srvReqs_nil
    · itrivial
  iunfold srvEver
  iexists []
  iframe HU
  ipureintro; exact ⟨fun _ => rfl, fun _ u hu => absurd hu List.not_mem_nil⟩

open Iris.ProofMode in
/-- **The rest buckets one entry later**, of an entry that leaves the lease table (`restEntry`). -/
theorem srvRestB_snoc (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (hT : appliedTable γr (A ++ [m]) = appliedTable γr A) :
    srvRestAt E (appliedTable γr A)
        (restEntry γr.kv.c0 m (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))) ∗
      srvEver E A ⊢ srvRestB E γr k0 (A ++ [m]) := by
  iintro ⟨H, HU⟩
  iapply (srvRestB_eq_at E γr (A ++ [m])).2
  rw [hT, ← List.append_assoc, restModelAt_append]
  iframe H
  iapply srvEver_snoc $$ HU

open Iris.ProofMode in
/-- An entry with no data leaves them. -/
theorem srvRestB_nodata (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hd : m.data = []) : srvRestB E γr k0 A ⊢ srvRestB E γr k0 (A ++ [m]) := by
  iintro H
  ihave ⟨H, HU⟩ := (srvRestB_eq_at E γr A).1 $$ H
  iapply srvRestB_snoc E γr A m (appliedTable_nodata γr A m ht hd)
  rw [restEntry_nodata _ _ _ ht hd]
  iframe H HU

/-- **An applied grant's request** (the lease-expiry plan's S2–S4, F7, DRAFT 2026-11-05;
persistent): if `Apply` applied `rq` as the grant `g` (dispatched with `v3`), the lease's request
at the grant's TTL (`lease.leaseReqIs`, `grantAnswer`'s; `grantReqA_of_res`). -/
def grantReqA (E : apply.AEnv GF) (rq : apply.IRRModel) (v3 : Bool) (out : apply.ApplyOut) :
    IProp GF :=
  iprop(□ ∀ g : apply.LeaseGrantModel, ⌜apply.dispatchKind rq = .leaseGrant ∧ v3 = true ∧
    rq.leaseGrant = some g ∧ ∃ o sk l ns, out = .dispatched o sk ∧ o = .applied l ns⌝ -∗
    lease.leaseReqIs (mvcc.api.mvccLeases E.γ) g.id g.ttl)

instance grantReqA_persistent (E : apply.AEnv GF) (rq : apply.IRRModel) (v3 : Bool)
    (out : apply.ApplyOut) : Persistent (grantReqA (GF := GF) E rq v3 out) := by
  unfold grantReqA; infer_instance

open Iris.ProofMode in
/-- No applied grant, no request needed. -/
theorem grantReqA_vac (E : apply.AEnv GF) (rq : apply.IRRModel) (v3 : Bool) (out : apply.ApplyOut)
    (h : ∀ g : apply.LeaseGrantModel, ¬ (apply.dispatchKind rq = .leaseGrant ∧ v3 = true ∧
      rq.leaseGrant = some g ∧ ∃ o sk l ns, out = .dispatched o sk ∧ o = .applied l ns)) :
    ⊢ grantReqA (GF := GF) E rq v3 out := by
  unfold grantReqA
  iintro !> %g %hg
  exact absurd hg (h g)

theorem grantReqA_nonGrant (E : apply.AEnv GF) (rq : apply.IRRModel) (v3 : Bool)
    (out : apply.ApplyOut) (hk : apply.dispatchKind rq ≠ .leaseGrant) :
    ⊢ grantReqA (GF := GF) E rq v3 out :=
  grantReqA_vac E rq v3 out (fun _ h => hk h.1)

theorem grantReqA_noV3 (E : apply.AEnv GF) (rq : apply.IRRModel) (out : apply.ApplyOut) :
    ⊢ grantReqA (GF := GF) E rq false out :=
  grantReqA_vac E rq false out (fun _ h => Bool.false_ne_true h.2.1)

open Iris.ProofMode in
/-- **The requests one request later** (F7): the table `dispatch` leaves, of a request that
revokes nothing, holds the old table's leases and an applied grant's (`dispatchTableA_mem`). -/
theorem srvReqs_dispatchA (E : apply.AEnv GF) (rq : apply.IRRModel) (v3 : Bool)
    (x x' : apply.ApplyKV) (out : apply.ApplyOut) (lt : LeaseTable)
    (hr : apply.dispatchKind rq ≠ .leaseRevoke)
    (hg : apply.dispatchKind rq = .leaseGrant → apply.grantKindOk rq)
    (hs : apply.applyStep rq v3 x x' out) (hgo : apply.grantOutOkA x.chain rq v3 lt.ids out) :
    srvReqs (GF := GF) E lt ∗ grantReqA E rq v3 out ⊢
      srvReqs E (dispatchTable x.chain rq v3 lt) := by
  unfold srvReqs grantReqA
  iintro ⟨#H, #G⟩ !> %p %hp
  rcases dispatchTableA_mem rq v3 x x' out lt hr hg hs hgo p hp with h | ⟨hk, hv, g, hgl, rfl, ho⟩
  · iapply H; ipureintro; exact h
  · iapply G; ipureintro; exact ⟨hk, hv, hgl, ho⟩

open Iris.ProofMode in
/-- **The rest buckets one entry later, after `apply.Apply`** (the lease-grant stage, 2.9;
generic in `E.lg`, so the auth-on arm uses it too, m5): from `Apply`'s post at the image `rs` of
`srvRestAt_open` (the half, the record at its TTL `t`, the outcome's verdict `grantOutOkA`), a
request that revokes nothing and, if a grant, one the cluster admits (`grantPropOk`), whose rest
effect is `restAfter`'s. -/
theorem srvRestB_applyG (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV) (out : apply.ApplyOut) (f : w64 → w64)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv3 : v3 = decide (uint.Z γr.kv.c0 < uint.Z m.index)) (hch : x.chain = γr.kv.ch0)
    (hrev : apply.dispatchKind rq ≠ .leaseRevoke)
    (hg : apply.dispatchKind rq = .leaseGrant → grantPropOk E.lm rq)
    (hr : ∀ r, apply.restOut rq v3 out r = apply.restAfter rq v3 r)
    (hs : apply.applyStep rq v3 x x' out)
    (hfb : E.lg = true → leaseTTLsGeReq (appliedTable γr A) f ∧ leaseTTLsMt E.mt (appliedTable γr A) f)
    (hc : capEntry γr.kv.c0 (kvAlarms γr.kv.c0 (γr.raft.pre ++ A)) m = m) :
    srvGrantIf E ∗ srvReqsIf E (appliedTable γr A) ∗ grantReqA E rq v3 out ∗
      ⌜apply.grantOutOkA x.chain rq v3 (srvIds E (appliedTable γr A).ids) out⌝ ∗
      apply.ltHalf E (apply.grantIdsA rq v3 out (srvIds E (appliedTable γr A).ids)) ∗
      (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
          ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq v3 o t⌝ ∗
        E.RO (apply.grantRestA t rq v3 out (apply.restOut rq v3 out
        (apply.restLeasesWith f (srvIds E (appliedTable γr A).ids)
          (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)))))) ∗
      srvEver E (A ++ [m]) ⊢
      srvRestB E γr k0 (A ++ [m]) := by
  have hre : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m])) =
      apply.restAfter rq v3 (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) := by
    rw [← List.append_assoc, restModelAt_append, restEntry_normal _ _ rq _ ht hd hdec, ← hv3]
  have hcomm := apply.restLeasesWith_comm (apply.restAfter rq v3)
    (fun id t r => apply.restAfter_restGrantT rq v3 id t r)
  simp only [hr, hcomm]
  iintro ⟨#Hgi, #Hrq, #Hgr, %Hgo, HL, ⟨%t, %Httm, HR⟩, HU⟩
  obtain ⟨Htt, Htm⟩ := Httm
  cases hlg : E.lg
  · have hk : apply.dispatchKind rq ≠ .leaseGrant := fun hk => by
      exact (hg hk).1 (apply.AEnv.lm_of_lg_false hlg)
    rw [srvRestB_false E γr _ hlg, hre]
    simp only [srvIds, hlg, Bool.false_eq_true, ↓reduceIte, apply.restLeasesWith_nil,
      apply.grantRestA_nonGrant _ _ _ _ _ hk]
    iexact HR
  · have hgk : apply.dispatchKind rq = .leaseGrant → apply.grantKindOk rq := fun hk => (hg hk).2
    simp only [srvIds, hlg, ↓reduceIte] at Hgo
    simp only [srvIds, hlg, ↓reduceIte]
    obtain ⟨f', hf', hfT, hfN⟩ := apply.grantRestA_leasesF x.chain t rq v3 out f
      (appliedTable γr A).ids
      (apply.restAfter rq v3 (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))) Hgo
    have hTt : appliedTable γr (A ++ [m]) = dispatchTable x.chain rq v3 (appliedTable γr A) := by
      rw [appliedTable_snoc γr A m (not_revokeSkipped_of_dec hdec hrev) hc]
      unfold kvTable
      rw [if_pos ht, if_neg hd]
      simp only [hdec]
      rw [← hv3, ← hch]
    have hT : apply.grantIdsA rq v3 out (appliedTable γr A).ids = (appliedTable γr (A ++ [m])).ids := by
      rw [hTt]
      exact (dispatchTableA_ids rq v3 x x' out _ hrev hgk hs Hgo).symm
    have hb : leaseTTLsGeReq (appliedTable γr (A ++ [m])) f' ∧
        leaseTTLsMt E.mt (appliedTable γr (A ++ [m])) f' := by
      rw [hTt]
      exact ⟨dispatchTableA_ttls rq v3 x x' out _ hrev hgk hs Hgo f' t
        (leaseTTLsGeReq_congr (hfb hlg).1 hfT) Htt hfN,
        dispatchTableA_mt E.mt rq v3 x x' out _ hrev hgk hs Hgo f' t
        (leaseTTLsMt_congr (hfb hlg).2 hfT) Htm hfN⟩
    unfold srvRestB srvRestAt srvGrantIf
    irevert Hrq
    unfold srvReqsIf
    simp only [hlg, ↓reduceIte]
    iintro #Hrq
    rw [hf', hT, ← hre]
    iframe HL Hgi HU
    isplitl [HR]
    · iexists f'
      iframe HR
      ipureintro; exact hb
    rw [hTt]
    iapply srvReqs_dispatchA E rq v3 x x' out _ hrev hgk hs Hgo
    iframe Hrq Hgr

end defs

section readT
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **The members map `mp` `MustReadMembersFromBackend` returns, whole records** (B3, 2026-12-04,
coordinator-E #50 7419009237): a key for each key of the `members` bucket of `bk` (`memberKey id`),
every value of it decoding (`memDecodeT`, from `Member{ID: id}` with nil URL slices: `ReadMembers`'
`&Member{ID: memberID}` and `json.Unmarshal`), and each record `l` what decoding its value leaves
(`memDecPostT`: every field, the URL slices' nil-ness as decoded), with its `ID` the key (the value's
`"id"`, which `membersDecode` makes the key's). `membersRead` of `membersOfBk bk` follows
(`membersReadT_read`). -/
def membership.membersReadT (mp : Loc) (bk : GMap GoString backend.BktData) : IProp GF :=
  iprop(∃ ml : GMap w64 Loc, mp ↦$ ml ∗
    ⌜∀ id, (ml !! id).isSome = (((bk.lookup go!"members").getD ∅).lookup (apply.memberKey id)).isSome⌝ ∗
    ⌜∀ id (v : GoString), ((bk.lookup go!"members").getD ∅).lookup (apply.memberKey id) = some v →
      (membership.memDecodeT ⟨id, [], false, [], [], true⟩ v).isSome⌝ ∗
    [∗map] id ↦ l ∈ ml, ∃ (v : GoString) (st : membership.MemSt),
      ⌜((bk.lookup go!"members").getD ∅).lookup (apply.memberKey id) = some v ∧
        membership.memDecodeT ⟨id, [], false, [], [], true⟩ v = some st ∧ st.m.id = id⌝ ∗
      membership.memDecPostT l st)

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- A record of `membersReadT` is one of `membersRead`: its ID, peer URLs and learner flag. -/
theorem membership.memDecPostT_readAt (bk : GMap GoString backend.BktData) (k : w64) (l : Loc) :
    (∃ (v : GoString) (st : membership.MemSt),
      ⌜((bk.lookup go!"members").getD ∅).lookup (apply.memberKey k) = some v ∧
        membership.memDecodeT ⟨k, [], false, [], [], true⟩ v = some st ∧ st.m.id = k⌝ ∗
      membership.memDecPostT (GF := GF) l st) ⊢
    ∃ (pus : List GoString) (il : Bool),
      ⌜(membership.membersOfBk bk).1 !! k = some (pus, il)⌝ ∗ membership.memberReadAt l k pus il := by
  iintro ⟨%v, %st, %Hst, Hpost⟩
  obtain ⟨h1, h2, h3⟩ := Hst
  iunfold membership.memDecPostT at Hpost
  icases Hpost with ⟨%v', Hl, Hpus, -, %Hv⟩
  obtain ⟨hid, hil, -, -, -, -⟩ := Hv
  iexists st.m.peerURLs, st.m.isLearner
  isplitr
  · ipureintro
    show ((((bk.lookup go!"members").getD ∅).lookup (apply.memberKey k)).bind _) = _
    rw [h1]; simp [h2]
  iunfold membership.memberReadAt
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamed Hl
  iStructNamed RaftAttributes
  iexists v'.RaftAttributes'.PeerURLs'
  rw [show k = v'.ID' by rw [hid, h3], ← hil]
  iframe
  try (ipureintro; exact Hnn)

/-- **`membersReadT` gives `membersRead` of `membersOfBk bk`**: the IDs, peer URLs and learner flags of
the records (what `buildConfStateFromV3store` and `ValidateConfigurationChange` read). -/
theorem membership.membersReadT_read (mp : Loc) (bk : GMap GoString backend.BktData) :
    membership.membersReadT (GF := GF) mp bk ⊢ membership.membersRead mp (membership.membersOfBk bk).1 := by
  iintro Hr
  iunfold membership.membersReadT at Hr
  icases Hr with ⟨%ml, Hmp, %Hdom, %Hdec, Hb⟩
  iunfold membership.membersRead
  iexists ml
  iframe Hmp
  isplitr
  · ipureintro
    intro k
    rw [Hdom k]
    show _ = ((((bk.lookup go!"members").getD ∅).lookup (apply.memberKey k)).bind _).isSome
    cases e : ((bk.lookup go!"members").getD ∅).lookup (apply.memberKey k) with
    | none => rfl
    | some v =>
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp (Hdec k v e)
      simp [hst]
  iapply (BigSepM.bigSepM_mono (fun {k l} _ => membership.memDecPostT_readAt bk k l)) $$ Hb

end readT

end EtcdGrove
end Perennial
