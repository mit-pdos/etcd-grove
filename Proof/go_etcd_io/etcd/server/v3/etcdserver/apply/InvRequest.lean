/-
The raft request as the apply package reads it (`server/v3/etcdserver/apply`): the shared
vocabulary of the package's specs. Lean-first (no Rocq counterpart); plan: `notes/decisions.md`,
"The server's apply: the hook through mvcc, the chain as triples, compaction out of the model".

The request as a pure value (`IRRModel`) and its decoding (`irrDecode`) are in `IrrModel.lean`.

**In the heap** (`internalRaftRequestIs p rq`, persistent): the struct at `p` holds `rq`, every
field read-only (the package only reads them), each set request pointer not nil and holding its
model (`txn.rangeRequestIs`, `putRequestIs`, `deleteRangeRequestIs`, `txnRequestIs` for the KV
four), an unset one nil.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.server.v3.auth.Requests
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrModel
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrUf
public import Proof.github_com.Masterminds.semver.v3.Parse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.Accepts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.StorageBound

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- **`s` parses**: `semver.NewVersion(s)` returns a version (`semver.parseFields`, its model;
`semver.MustParse` returns a version for it, and panics otherwise). The premise of a
`ClusterVersionSet` request (its `Ver` parses: the server proposes only versions it parsed). (B7,
2026-12-04: until then an opaque, `notes/axiom-review/semver-parse.md`.) -/
def semverValid (s : GoString) : Prop := (semver.parseFields s).isSome = true

instance : DecidablePred semverValid := fun s => by unfold semverValid; infer_instance

/-- `semverValid` is `semver.parse`'s success. -/
theorem semverValid_iff_parse [GooseExts] (s : GoString) :
    semverValid s ↔ (semver.parse s).isSome = true := by
  unfold semverValid semver.parse
  cases semver.parseFields s <;> simp

theorem semverValid_of_parse [GooseExts] {s : GoString} {x : github_com.Masterminds.semver.v3.Version}
    (h : semver.parse s = some x) : semverValid s :=
  (semverValid_iff_parse s).2 (by rw [h]; rfl)

theorem not_semverValid_of_parse [GooseExts] {s : GoString} (h : semver.parse s = none) :
    ¬ semverValid s := fun hv => by
  have := (semverValid_iff_parse s).1 hv
  rw [h] at this
  cases this

/-- **`x`'s `major.minor` is one a cluster of this binary has** (#102 item 10, 2026-12-22): that of `MinClusterVersion`
(`3.0`), or that of this server (`serverVersionStr`, `3.8` at the fork pin). In particular never the version below this
server's, which is a downgrade's only allowed target there: a change that admits downgrades has to widen this definition
as well as `version.dgRecOk` (`version/MonitorDefs.lean`).

**A version bump needs this reviewed again.** The bound names `serverVersionStr`, which moves with etcd's `version.Version`, and
is a fact only while every member runs this binary from a fresh start: a data directory written by another version may hold
a version that is neither. The four `bootstrap` axioms return a cluster whose version has it (`membership.rcVerSlot`); Go test
`examples/axiomcx/clusterversion`. The downgrade workload's `dgSame` names the same version, and is reviewed with it. -/
def clusterMMOk [GooseExts] (x : github_com.Masterminds.semver.v3.Version) : Prop :=
  (x.major' = W64 3 ∧ x.minor' = W64 0) ∨
    ∃ xs, semver.parse serverVersionStr = some xs ∧ x.major' = xs.major' ∧ x.minor' = xs.minor'

/-- `serverVersionStr`, parsed. -/
theorem parse_serverVersionStr [GooseExts] :
    semver.parse serverVersionStr = some ⟨W64 3, W64 8, W64 0, go!"alpha.0", go!"", serverVersionStr⟩ := by
  unfold semver.parse
  rw [show semver.parseFields serverVersionStr = some (W64 3, W64 8, W64 0, go!"alpha.0", go!"") by decide]
  rfl

/-- `clusterMMOk`, in numbers. -/
theorem clusterMMOk_cases [GooseExts] {x : github_com.Masterminds.semver.v3.Version} (h : clusterMMOk x) :
    x.major' = W64 3 ∧ (x.minor' = W64 0 ∨ x.minor' = W64 8) := by
  rcases h with h | ⟨xs, hxs, h1, h2⟩
  · exact ⟨h.1, Or.inl h.2⟩
  · obtain rfl := Option.some.inj (parse_serverVersionStr.symm.trans hxs)
    exact ⟨h1, Or.inr h2⟩

/-- **`s` parses to a version whose `major.minor` is one a cluster of this binary has** (`clusterMMOk`). -/
def clusterStrOk [GooseExts] (s : GoString) : Prop :=
  ∃ x, semver.parse s = some x ∧ clusterMMOk x

theorem clusterStrOk.valid [GooseExts] {s : GoString} (h : clusterStrOk s) : semverValid s :=
  let ⟨_, hx, _⟩ := h; semverValid_of_parse hx

/-- **The version `MustParse(s)` is not above this server's, and its `String()` parses back**:
`MustDetectDowngrade(lg, MustParse(version.Version), MustParse(s))` does not panic (`svAccepts`:
not greater, `semver.Version.LessThan`, SemVer's order, prerelease below release, than the major and
minor version of `version.Version` with patch `0`, `3.8.0` at the fork pin: `MustDetectDowngrade`
compares `semver.New(sv.Major(), sv.Minor(), 0, "", "")` with `cv` and panics when it is less,
`server/etcdserver/version/downgrade.go:42-54`), and the string `SetVersion` saves (`render x`,
`semverNorm s`) is within `MaxVersionLen`, so the restart's `ClusterVersionFromBackend` parses it (a
256-byte `s` with a `v` or missing parts renders longer:
`nonissues/etcd-cluster-version-string-reload-too-long.md`). The premise of a
`ClusterVersionSet` request, which only the leader's monitor proposes, of the minimum of the
members' server versions with patch `0` (`version.Monitor.UpdateClusterVersionIfNeeded`), or
`MinClusterVersion` (`3.0.0`) while the cluster has no version and a member does not answer: the
leader's own `version.Version` is among the versions (`getMembersVersions` records the local
member's, the local member being in `c.members`), which bounds the proposal by the proposer's
major.minor. The applying member's bound is the proposer's because every member runs this binary
(the model's deployment: one program, the verified one); a member restarted on an older binary
between the proposal and its apply panics, by design (`MustDetectDowngrade`). The monitor's
downgrade branch proposes an enabled downgrade's target, which is within the bound (`version.targetOk`, a fact of every
enabled downgrade record). Proved of `EtcdServer.monitorClusterVersions`'s body, through `monitorReq` (#102 item 11,
2026-12-22; until then its axiom's). (B7, 2026-12-04: until then an opaque,
without the length bound, `notes/axiom-review/semver-parse.md`.) (#102 item 10, 2026-12-22) And its `major.minor` is
`3.0` or this server's (`clusterMMOk`): the monitor's two proposals above, every member running this binary. -/
def semverAtMostServer [GooseExts] (s : GoString) : Prop :=
  ∃ x xs, semver.parse s = some x ∧ semver.parse serverVersionStr = some xs ∧
    version.svAccepts xs x ∧ (semver.render x).length ≤ 256 ∧ clusterMMOk x

/-- The request's id as `apply.Apply` computes it: `ID`, or the header's if `ID` is 0; `none`
if neither (`Apply` panics: a pre-3.0 entry without a header). -/
def irrId (rq : IRRModel) : Option w64 :=
  if rq.id ≠ W64 0 then some rq.id else rq.header.map HeaderModel.id

/-- The requests `dispatch` handles, in its order. -/
inductive ReqKind where
  | clusterVersionSet | clusterMemberAttrSet | downgradeInfoSet | downgradeVersionTest
  | range | put | deleteRange | txn | compaction | leaseGrant | leaseRevoke | leasePrimary | leaseCheckpoint
  | alarm | authenticate | authEnable | authDisable | authStatus | authUserAdd | authUserDelete
  | authUserChangePassword | authUserGrantRole | authUserGet | authUserRevokeRole | authRoleAdd
  | authRoleGrantPermission | authRoleGet | authRoleRevokePermission | authRoleDelete
  | authUserList | authRoleList
  /-- No field set: `dispatch`'s `default` (`lg.Panic("not implemented apply")`). -/
  | none
  deriving DecidableEq

/-- **What `dispatch` does with `rq`**: the first set field in its order (its two `switch`es:
the cluster requests and `DowngradeVersionTest` first, whatever `shouldApplyV3`; then the
others). No premise that at most one is set: the code's order decides. -/
def dispatchKind (rq : IRRModel) : ReqKind :=
  if rq.clusterVersionSet.isSome then .clusterVersionSet
  else if rq.clusterMemberAttrSet.isSome then .clusterMemberAttrSet
  else if rq.downgradeInfoSet.isSome then .downgradeInfoSet
  else if rq.downgradeVersionTest then .downgradeVersionTest
  else if rq.range.isSome then .range
  else if rq.put.isSome then .put
  else if rq.deleteRange.isSome then .deleteRange
  else if rq.txn.isSome then .txn
  else if rq.compaction.isSome then .compaction
  else if rq.leaseGrant.isSome then .leaseGrant
  else if rq.leaseRevoke.isSome then .leaseRevoke
  else if rq.leasePrimary.isSome then .leasePrimary
  else if rq.leaseCheckpoint.isSome then .leaseCheckpoint
  else if rq.alarm.isSome then .alarm
  else if rq.authenticate.isSome then .authenticate
  else if rq.authEnable then .authEnable
  else if rq.authDisable then .authDisable
  else if rq.authStatus then .authStatus
  else if rq.authUserAdd.isSome then .authUserAdd
  else if rq.authUserDelete.isSome then .authUserDelete
  else if rq.authUserChangePassword.isSome then .authUserChangePassword
  else if rq.authUserGrantRole.isSome then .authUserGrantRole
  else if rq.authUserGet.isSome then .authUserGet
  else if rq.authUserRevokeRole.isSome then .authUserRevokeRole
  else if rq.authRoleAdd.isSome then .authRoleAdd
  else if rq.authRoleGrantPermission.isSome then .authRoleGrantPermission
  else if rq.authRoleGet.isSome then .authRoleGet
  else if rq.authRoleRevokePermission.isSome then .authRoleRevokePermission
  else if rq.authRoleDelete.isSome then .authRoleDelete
  else if rq.authUserList then .authUserList
  else if rq.authRoleList then .authRoleList
  else .none

/-- A choice between kinds other than `k` is not `k`. -/
theorem ite_kind_ne {c : Prop} [Decidable c] {a b k : ReqKind} (ha : a ≠ k) (hb : b ≠ k) : (if c then a else b) ≠ k := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha
  · rw [if_neg hc]; exact hb

/-- A request with no `F` is not dispatched to it. -/
theorem dispatchKind_ne_ver {rq : IRRModel} (h : rq.clusterVersionSet = none) : dispatchKind rq ≠ .clusterVersionSet := by
  unfold dispatchKind
  simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  repeat (refine ite_kind_ne (by decide) ?_)
  decide

theorem dispatchKind_ne_attr {rq : IRRModel} (h : rq.clusterMemberAttrSet = none) :
    dispatchKind rq ≠ .clusterMemberAttrSet := by
  unfold dispatchKind
  simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  repeat (refine ite_kind_ne (by decide) ?_)
  decide

theorem dispatchKind_ne_alarm {rq : IRRModel} (h : rq.alarm = none) : dispatchKind rq ≠ .alarm := by
  unfold dispatchKind
  simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  repeat (refine ite_kind_ne (by decide) ?_)
  decide

/-- A request dispatched to `ClusterVersionSet` carries one. -/
theorem clusterVersionSet_of_kind {rq : IRRModel} (h : dispatchKind rq = .clusterVersionSet) :
    ∃ v, rq.clusterVersionSet = some v := by
  by_cases hs : rq.clusterVersionSet.isSome
  · exact Option.isSome_iff_exists.1 hs
  · refine absurd h ?_
    unfold dispatchKind
    rw [if_neg hs]
    have hi : ∀ {c : Prop} [Decidable c] {a b k : ReqKind}, a ≠ k → b ≠ k → (if c then a else b) ≠ k := by
      intro c _ a b k ha hb; by_cases hc : c
      · rw [if_pos hc]; exact ha
      · rw [if_neg hc]; exact hb
    repeat (refine hi (by decide) ?_)
    decide

theorem ite_eq_iff' {α : Sort _} {c : Prop} [Decidable c] {a b k : α} :
    (if c then a else b) = k ↔ (c ∧ a = k) ∨ (¬c ∧ b = k) := by
  by_cases h : c <;> simp [h]

theorem dispatchKind_authenticate (rq : IRRModel) (h : dispatchKind rq = .authenticate) :
    rq.authenticate.isSome = true := by
  simp only [dispatchKind, ite_eq_iff', reduceCtorEq, and_false, false_or, or_false] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `noSideEffect(r)` (`apply.go`): a range, a user or role get, or the auth status: `Apply`
skips such a request when no one waits for its result. -/
def noSideEffect (rq : IRRModel) : Bool :=
  [rq.range.isSome, rq.authUserGet.isSome, rq.authRoleGet.isSome, rq.authStatus].or

/-- `needAdminPermission(r)` (`auth.go`): the auth requests that change users or roles, enable
or disable auth, or list users or roles. -/
def needAdminPermission (rq : IRRModel) : Bool :=
  [rq.authEnable, rq.authDisable, rq.authUserAdd.isSome, rq.authUserDelete.isSome,
    rq.authUserChangePassword.isSome, rq.authUserGrantRole.isSome, rq.authUserRevokeRole.isSome,
    rq.authRoleAdd.isSome, rq.authRoleGrantPermission.isSome,
    rq.authRoleRevokePermission.isSome, rq.authRoleDelete.isSome, rq.authUserList, rq.authRoleList].or

/-- A KV request: what the txn package applies (and the corrupt applier rejects). -/
def isKVKind : ReqKind → Bool
  | .range | .put | .deleteRange | .txn => true
  | _ => false

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The request in the heap -/

section typeRepr
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `TypeRepr` of `InternalRaftRequest` (named and underlying), straight from its
`TypeAssumptions` (as `InvRaftpb.lean` does for `raftpb`'s, `Cache/InvStore.lean` for the
cache's messages): the decoder's spec owns the whole struct (`apply.Apply` allocates it). -/
instance (priority := high) internalRaftRequest_typeRepr :
    TypeRepr etcdserverpb.InternalRaftRequest.ty etcdserverpb.InternalRaftRequest :=
  go.type_repr_underlying (u := etcdserverpb.InternalRaftRequest.underlying)

instance (priority := high) internalRaftRequest_typeRepr_u :
    TypeRepr etcdserverpb.InternalRaftRequest.underlying etcdserverpb.InternalRaftRequest :=
  go.type_repr_underlying (u := etcdserverpb.InternalRaftRequest.underlying)

end typeRepr

/-- An optional request field `l`: `nil` if unset, else `P l a` (which says `l ≠ nil`). -/
def optReqIs {α : Type} (l : Loc) (o : Option α) (P : Loc → α → IProp GF) : IProp GF :=
  match o with
  | none => iprop(⌜l = null⌝)
  | some a => P l a

instance optReqIs_persistent {α : Type} (l : Loc) (o : Option α) (P : Loc → α → IProp GF)
    [∀ l a, Persistent (P l a)] : Persistent (optReqIs l o P) := by
  unfold optReqIs; cases o <;> infer_instance

/-- A request field the package passes on unread: set (`b`) iff not nil. -/
def presentIs (l : Loc) (b : Bool) : IProp GF :=
  iprop(⌜l ≠ null ↔ b = true⌝)

instance presentIs_persistent (l : Loc) (b : Bool) : Persistent (presentIs (GF := GF) l b) := by
  unfold presentIs; infer_instance

/-- The `*pb.RequestHeader` `h` (not nil) holds `hm`, read-only. -/
def headerIs (h : Loc) (hm : HeaderModel) : IProp GF :=
  iprop(⌜h ≠ null⌝ ∗
    structFieldRef etcdserverpb.RequestHeader go!"ID" h ↦□ hm.id ∗
    structFieldRef etcdserverpb.RequestHeader go!"Username" h ↦□ hm.username ∗
    structFieldRef etcdserverpb.RequestHeader go!"AuthRevision" h ↦□ hm.authRevision)

/-- The `*pb.CompactionRequest` `c` (not nil): its `Revision`, read-only. -/
def compactionIs (c : Loc) (rev : w64) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ structFieldRef etcdserverpb.CompactionRequest go!"Revision" c ↦□ rev)

/-- The `*pb.CompactionRequest` `c`'s `Physical`, read-only at some value: what `proto.Marshal` reads of it
beyond `compactionIs` (kvscw-r1, 2026-12-06, `internalRaftRequestFullIs`; the model keeps no `Physical`: the
apply does not read it). -/
def compactionPhysIs (c : Loc) : IProp GF :=
  iprop(∃ phys : Bool, structFieldRef etcdserverpb.CompactionRequest go!"Physical" c ↦□ phys)

instance compactionPhysIs_persistent (c : Loc) : Persistent (compactionPhysIs (GF := GF) c) := by
  unfold compactionPhysIs; infer_instance

/-- The `InternalRaftRequest`'s `DowngradeVersionTest` field `d`: `nil` unless set (`b`), and if set its `Ver`,
read-only at some value: what `proto.Marshal` reads of it beyond `presentIs` (kvscw-r1, 2026-12-06,
`internalRaftRequestFullIs`; the model keeps only its presence: the apply does nothing with it). -/
def downgradeVersionTestIs (d : Loc) (b : Bool) : IProp GF :=
  match b with
  | false => iprop(⌜d = null⌝)
  | true => iprop(⌜d ≠ null⌝ ∗
      ∃ v : GoString, structFieldRef etcdserverpb.DowngradeVersionTestRequest go!"Ver" d ↦□ v)

instance downgradeVersionTestIs_persistent (d : Loc) (b : Bool) :
    Persistent (downgradeVersionTestIs (GF := GF) d b) := by
  unfold downgradeVersionTestIs; cases b <;> infer_instance

/-- `downgradeVersionTestIs` gives `presentIs`. -/
theorem downgradeVersionTestIs_present (d : Loc) (b : Bool) :
    downgradeVersionTestIs (GF := GF) d b ⊢ presentIs d b := by
  cases b with
  | false => simp only [downgradeVersionTestIs, presentIs]; iintro %h; ipureintro; simp [h]
  | true => simp only [downgradeVersionTestIs, presentIs]; iintro ⟨%h, -⟩; ipureintro; simp [h]

/-- The hidden `unknownFields` of the message of Go struct type `T` at `l`, read-only at some value
(`EtcdPb.pbUfRo`; kvscw-r1d, 2026-12-06): what `proto.Marshal` reads (and copies) of a presence-only request
(`AuthEnableRequest`, `AuthDisableRequest`, `AuthStatusRequest`, `AuthUserListRequest`, `AuthRoleListRequest`:
no exported field), which `proto.UnmarshalPbReuse` (proved) could otherwise rewrite concurrently
(`notes/axiom-review/marshalirr-uf-gotest/`). -/
def ufRoIs (T : Type) (l : Loc) : IProp GF :=
  iprop(∃ u : List w8, EtcdPb.pbUfRo T l u)

instance ufRoIs_persistent (T : Type) (l : Loc) : Persistent (ufRoIs (GF := GF) T l) := by
  unfold ufRoIs; infer_instance

/-- A nil `unknownFields` cell, read-only, gives `ufRoIs` (a message the program allocates). -/
theorem ufRoIs_of_eq_nil (T : Type) (l : Loc) (s : GoSlice) (hs : s = slice.nil) :
    (l.[T, go!"unknownFields"] ↦□ s) ⊢ ufRoIs (GF := GF) T l := by
  iintro #H
  ihave #Hp := EtcdPb.pbUfRo_of_eq_nil T l s hs $$ H
  unfold ufRoIs
  iexists _
  iexact Hp

theorem ufRoIs_intro (T : Type) (l : Loc) (u : List w8) :
    EtcdPb.pbUfRo (GF := GF) T l u ⊢ ufRoIs T l := by
  iintro #H
  unfold ufRoIs
  iexists u
  iexact H

theorem ufRoIs_of_cells (T : Type) (l : Loc) (s : GoSlice) (u : List w8) :
    (l.[T, go!"unknownFields"] ↦□ s) ∗ s ↦*□ u ⊢ ufRoIs (GF := GF) T l := by
  iintro ⟨#H, #Hs⟩
  unfold ufRoIs EtcdPb.pbUfRo
  iexists u, s
  iframe H Hs

/-- A presence-only request field `l` of Go struct type `T` (kvscw-r1d, 2026-12-06): `nil` unless set (`b`), and if
set its `unknownFields` read-only (`ufRoIs`): what `proto.Marshal` reads of it beyond `presentIs`. -/
def presentUfIs (T : Type) (l : Loc) (b : Bool) : IProp GF :=
  match b with
  | false => iprop(⌜l = null⌝)
  | true => iprop(⌜l ≠ null⌝ ∗ ufRoIs T l)

instance presentUfIs_persistent (T : Type) (l : Loc) (b : Bool) :
    Persistent (presentUfIs (GF := GF) T l b) := by
  unfold presentUfIs; cases b <;> infer_instance

/-- `presentUfIs` gives `presentIs`. -/
theorem presentUfIs_present (T : Type) (l : Loc) (b : Bool) :
    presentUfIs (GF := GF) T l b ⊢ presentIs l b := by
  cases b with
  | false => simp only [presentUfIs, presentIs]; iintro %h; ipureintro; simp [h]
  | true => simp only [presentUfIs, presentIs]; iintro ⟨%h, -⟩; ipureintro; simp [h]

/-- The `*pb.LeaseGrantRequest` `l` (not nil): its `ID` and `TTL`, read-only. -/
def leaseGrantIs (l : Loc) (g : LeaseGrantModel) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseGrantRequest go!"ID" l ↦□ g.id ∗
    structFieldRef etcdserverpb.LeaseGrantRequest go!"TTL" l ↦□ g.ttl)

/-- The `*pb.LeaseRevokeRequest` `l` (not nil): its `ID`, read-only. -/
def leaseRevokeIs (l : Loc) (id : w64) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseRevokeRequest go!"ID" l ↦□ id)

/-- The `*pb.LeasePrimaryRequest` `l` (not nil): its `MemberId`, read-only. -/
def leasePrimaryIs (l : Loc) (member : w64) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ structFieldRef etcdserverpb.LeasePrimaryRequest go!"MemberId" l ↦□ member)

/-- The `*pb.AlarmRequest` `a` (not nil): its `Action`, `Alarm` and `MemberID`, read-only. -/
def alarmRequestIs (a : Loc) (am : AlarmModel) : IProp GF :=
  iprop(⌜a ≠ null⌝ ∗ structFieldRef etcdserverpb.AlarmRequest go!"Action" a ↦□ am.action ∗
    structFieldRef etcdserverpb.AlarmRequest go!"Alarm" a ↦□ am.alarm ∗
    structFieldRef etcdserverpb.AlarmRequest go!"MemberID" a ↦□ am.memberID)

/-- The `*pb.LeaseCheckpoint` `c` (not nil): its `ID` and `Remaining_TTL`, read-only. -/
def checkpointIs (c : Loc) (cm : CheckpointModel) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseCheckpoint go!"ID" c ↦□ cm.id ∗
    structFieldRef etcdserverpb.LeaseCheckpoint go!"Remaining_TTL" c ↦□ cm.remainingTTL)

/-- The `*pb.LeaseCheckpointRequest` `l` (not nil): its `Checkpoints`, each not nil (`LeaseCheckpoint`
dereferences them). -/
def leaseCheckpointIs (l : Loc) (cms : List CheckpointModel) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.LeaseCheckpointRequest go!"Checkpoints" l ↦□ sl ∗
    sl ↦*□ ps ∗ ⌜ps.length = cms.length⌝ ∗
    [∗list] pc ∈ ps.zip cms, checkpointIs pc.1 pc.2)

/-- The `*pb.InternalAuthenticateRequest` `a` (not nil): its fields, read-only. -/
def authenticateIs (a : Loc) (am : AuthenticateModel) : IProp GF :=
  iprop(⌜a ≠ null⌝ ∗
    structFieldRef etcdserverpb.InternalAuthenticateRequest go!"Name" a ↦□ am.name ∗
    structFieldRef etcdserverpb.InternalAuthenticateRequest go!"Password" a ↦□ am.password ∗
    structFieldRef etcdserverpb.InternalAuthenticateRequest go!"SimpleToken" a ↦□ am.simpleToken)

/-- The `*pb.AuthUserGetRequest` `u` (not nil): its `Name`, read-only. -/
def authUserGetIs (u : Loc) (name : GoString) : IProp GF :=
  iprop(⌜u ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserGetRequest go!"Name" u ↦□ name)

/-- The `*pb.AuthRoleGetRequest` `r` (not nil): its `Role`, read-only. -/
def authRoleGetIs (r : Loc) (role : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthRoleGetRequest go!"Role" r ↦□ role)

/-- **The bytes `bs` of a committed entry decode to the request `rq`**, and are at most `2 ^ 27` of them (what the
proposer's size check gives, the log invariant's `entryPutsOk`): the length bounds every field of the decoded request,
the unknown ones included, which the auth store's records keep (`auth.reqFieldMax`; #91, landing B2, 2026-12-23). -/
def irrDecodeLe (bs : List w8) (rq : IRRModel) : Prop := irrDecode bs = some rq ∧ bs.length ≤ 2 ^ 27

/-- The `*pb.AuthUserAddRequest` `u` (not nil): its `Name` (unit N4, 2026-10-17), its passwords
and its options' `NoPassword` (the auth plan's E2n and E2t, 2026-10-26), read-only, the hash's text and the
options' unknown fields at most `auth.reqFieldMax` bytes (what the store keeps of them, B2 2026-12-23). It gives the
auth store's request model (`auth.userAddReqIs`, `authUserAddIs_req`), which its `UserAdd` reads. -/
def authUserAddIs (u : Loc) (m : UserAddModel) : IProp GF :=
  iprop(⌜u ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserAddRequest go!"Name" u ↦□ m.name ∗
    structFieldRef etcdserverpb.AuthUserAddRequest go!"Password" u ↦□ m.password ∗
    structFieldRef etcdserverpb.AuthUserAddRequest go!"HashedPassword" u ↦□ m.hashed ∗
    ⌜m.hashed.length ≤ auth.reqFieldMax⌝ ∗
    ∃ o : Loc, structFieldRef etcdserverpb.AuthUserAddRequest go!"Options" u ↦□ o ∗
      auth.userOptsLe o m.noPassword)

/-- The request model gives the auth store's (`auth.userAddReqIs`). -/
theorem authUserAddIs_req (u : Loc) (m : UserAddModel) :
    authUserAddIs (GF := GF) u m ⊢ auth.userAddReqIs u m.name m.noPassword := by
  unfold authUserAddIs auth.userAddReqIs
  iintro ⟨%hu, #Hn, #Hp, #Hh, %hle, %o, #Ho, #Hb⟩
  isplit; · ipureintro; exact hu
  isplit; · iexact Hn
  isplit
  · iexists m.password, m.hashed
    iframe Hp Hh
    ipureintro; exact hle
  iexists o; isplit <;> iassumption

/-- A request whose model's password choice cannot fail gives the auth store's `userAddSure`
(the auth plan's E2u: `UserAdd.specSure`). -/
theorem authUserAddIs_sure (u : Loc) (m : UserAddModel) (h : m.pwSure) :
    authUserAddIs (GF := GF) u m ⊢ auth.userAddSure u := by
  unfold authUserAddIs auth.userAddSure
  iintro ⟨%hu, #Hn, #Hp, #Hh, %hle, %o, #Ho, #Hb'⟩
  ihave #Hb := auth.userOptsLe_at _ _ $$ Hb'
  iexists m.password, m.hashed, o, m.noPassword
  iframe Hp Hh Ho Hb
  ipureintro; exact h

/-- The `*pb.AuthRoleAddRequest` `r` (not nil): its `Name`, read-only (unit N4, 2026-10-17). -/
def authRoleAddIs (r : Loc) (name : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthRoleAddRequest go!"Name" r ↦□ name)

/-- The `*pb.AuthUserGrantRoleRequest` `r` (not nil): its `User` and `Role`, read-only (the auth
store's request model, `auth.userGrantRoleReqIs`; the auth plan's E2n). -/
def authUserGrantRoleIs (r : Loc) (ur : GoString × GoString) : IProp GF :=
  auth.userGrantRoleReqIs r ur.1 ur.2

/-- The `*pb.AuthRoleGrantPermissionRequest` `r` (not nil): its `Name` and its `Perm`, read-only
(`auth.roleGrantPermissionReqIs`; the auth plan's E2n). -/
def authRoleGrantPermissionIs (r : Loc) (nw : GoString × Option auth.PermW) : IProp GF :=
  auth.roleGrantPermissionReqIs r nw.1 nw.2

instance authUserGrantRoleIs_persistent (r : Loc) (ur : GoString × GoString) :
    Persistent (authUserGrantRoleIs (GF := GF) r ur) := by
  unfold authUserGrantRoleIs; infer_instance

instance authRoleGrantPermissionIs_persistent (r : Loc) (nw : GoString × Option auth.PermW) :
    Persistent (authRoleGrantPermissionIs (GF := GF) r nw) := by
  unfold authRoleGrantPermissionIs; infer_instance

theorem authUserGrantRoleIs_nn (l : Loc) (ur : GoString × GoString) :
    authUserGrantRoleIs (GF := GF) l ur ⊢ ⌜l ≠ null⌝ := by
  unfold authUserGrantRoleIs auth.userGrantRoleReqIs; iintro ⟨%h, -⟩; ipureintro; exact h

theorem authRoleGrantPermissionIs_nn (l : Loc) (nw : GoString × Option auth.PermW) :
    authRoleGrantPermissionIs (GF := GF) l nw ⊢ ⌜l ≠ null⌝ := by
  unfold authRoleGrantPermissionIs auth.roleGrantPermissionReqIs; iintro ⟨%h, -⟩; ipureintro; exact h

/-- The `*pb.AuthUserDeleteRequest` `r` (not nil): its `Name`, read-only (the auth store's request
model, `auth.userDeleteReqIs`; nomode D3, 2026-11-28, as the four below). -/
def authUserDeleteIs (r : Loc) (name : GoString) : IProp GF :=
  auth.userDeleteReqIs r name

/-- The `*pb.AuthUserChangePasswordRequest` `u` (not nil): its `Name`, `Password` and
`HashedPassword`, read-only, the hash's text at most `auth.reqFieldMax` bytes. It gives the auth store's request model
(`auth.userChangePasswordReqIs`, `authUserChangePasswordIs_req`). -/
def authUserChangePasswordIs (u : Loc) (m : ChangePasswordModel) : IProp GF :=
  iprop(⌜u ≠ null⌝ ∗
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Name" u ↦□ m.name ∗
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Password" u ↦□ m.password ∗
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"HashedPassword" u ↦□ m.hashed ∗
    ⌜m.hashed.length ≤ auth.reqFieldMax⌝)

/-- The `*pb.AuthUserRevokeRoleRequest` `r` (not nil): its `Name` and `Role`, read-only
(`auth.userRevokeRoleReqIs`). -/
def authUserRevokeRoleIs (r : Loc) (nr : GoString × GoString) : IProp GF :=
  auth.userRevokeRoleReqIs r nr.1 nr.2

/-- The `*pb.AuthRoleDeleteRequest` `r` (not nil): its `Role`, read-only (`auth.roleDeleteReqIs`). -/
def authRoleDeleteIs (r : Loc) (role : GoString) : IProp GF :=
  auth.roleDeleteReqIs r role

/-- The `*pb.AuthRoleRevokePermissionRequest` `r` (not nil): its `Role`, and its `Key` and
`RangeEnd` holding the key and the range end, read-only (`auth.roleRevokePermissionReqIs`). -/
def authRoleRevokePermissionIs (r : Loc) (rke : GoString × GoString × GoString) : IProp GF :=
  auth.roleRevokePermissionReqIs r rke.1 rke.2.1 rke.2.2

/-- The request model gives the auth store's (`auth.userChangePasswordReqIs`). -/
theorem authUserChangePasswordIs_req (u : Loc) (m : ChangePasswordModel) :
    authUserChangePasswordIs (GF := GF) u m ⊢
      auth.userChangePasswordReqIs u m.name m.password m.hashed := by
  unfold authUserChangePasswordIs auth.userChangePasswordReqIs
  iintro H; iexact H

instance authUserDeleteIs_persistent (r : Loc) (name : GoString) :
    Persistent (authUserDeleteIs (GF := GF) r name) := by
  unfold authUserDeleteIs; infer_instance

instance authUserChangePasswordIs_persistent (u : Loc) (m : ChangePasswordModel) :
    Persistent (authUserChangePasswordIs (GF := GF) u m) := by
  unfold authUserChangePasswordIs; infer_instance

instance authUserRevokeRoleIs_persistent (r : Loc) (nr : GoString × GoString) :
    Persistent (authUserRevokeRoleIs (GF := GF) r nr) := by
  unfold authUserRevokeRoleIs; infer_instance

instance authRoleDeleteIs_persistent (r : Loc) (role : GoString) :
    Persistent (authRoleDeleteIs (GF := GF) r role) := by
  unfold authRoleDeleteIs; infer_instance

instance authRoleRevokePermissionIs_persistent (r : Loc) (rke : GoString × GoString × GoString) :
    Persistent (authRoleRevokePermissionIs (GF := GF) r rke) := by
  unfold authRoleRevokePermissionIs; infer_instance

theorem authUserDeleteIs_nn (l : Loc) (n : GoString) :
    authUserDeleteIs (GF := GF) l n ⊢ ⌜l ≠ null⌝ := by
  unfold authUserDeleteIs auth.userDeleteReqIs; iintro ⟨%h, -⟩; ipureintro; exact h

theorem authUserChangePasswordIs_nn (l : Loc) (m : ChangePasswordModel) :
    authUserChangePasswordIs (GF := GF) l m ⊢ ⌜l ≠ null⌝ := by
  unfold authUserChangePasswordIs; iintro ⟨%h, -⟩; ipureintro; exact h

theorem authUserRevokeRoleIs_nn (l : Loc) (nr : GoString × GoString) :
    authUserRevokeRoleIs (GF := GF) l nr ⊢ ⌜l ≠ null⌝ := by
  unfold authUserRevokeRoleIs auth.userRevokeRoleReqIs; iintro ⟨%h, -⟩; ipureintro; exact h

theorem authRoleDeleteIs_nn (l : Loc) (r : GoString) :
    authRoleDeleteIs (GF := GF) l r ⊢ ⌜l ≠ null⌝ := by
  unfold authRoleDeleteIs auth.roleDeleteReqIs; iintro ⟨%h, -⟩; ipureintro; exact h

theorem authRoleRevokePermissionIs_nn (l : Loc) (rke : GoString × GoString × GoString) :
    authRoleRevokePermissionIs (GF := GF) l rke ⊢ ⌜l ≠ null⌝ := by
  unfold authRoleRevokePermissionIs auth.roleRevokePermissionReqIs; iintro ⟨%h, -⟩; ipureintro; exact h

/-- The `*membershippb.ClusterVersionSetRequest` `c` (not nil): its `Ver`, read-only. -/
def clusterVersionSetIs (c : Loc) (ver : GoString) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗
    structFieldRef membershippb.ClusterVersionSetRequest go!"Ver" c ↦□ ver)

/-- The `*membershippb.ClusterMemberAttrSetRequest` `c` (not nil): its `Member_ID` and its
`MemberAttributes` (not nil: `ClusterMemberAttrSet` dereferences it), read-only. -/
def memberAttrSetIs (c : Loc) (m : MemberAttrModel) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ ∃ (a : Loc) (sl : GoSlice),
    structFieldRef membershippb.ClusterMemberAttrSetRequest go!"Member_ID" c ↦□ m.memberID ∗
    structFieldRef membershippb.ClusterMemberAttrSetRequest go!"MemberAttributes" c ↦□ a ∗
    ⌜a ≠ null⌝ ∗ structFieldRef membershippb.Attributes go!"Name" a ↦□ m.name ∗
    structFieldRef membershippb.Attributes go!"ClientUrls" a ↦□ sl ∗ sl ↦*□ m.clientURLs)

/-- **A `*membershippb.ClusterMemberAttrSetRequest`'s and its `MemberAttributes`' `unknownFields`, read-only** (F1's
fix, 2026-12-06; the attributes' pointer read-only too): what `proto.Marshal` reads of it beyond `memberAttrSetIs`. -/
def memberAttrUfIs (l : Loc) : IProp GF :=
  iprop(ufRoIs membershippb.ClusterMemberAttrSetRequest l ∗
    ∃ a : Loc, structFieldRef membershippb.ClusterMemberAttrSetRequest go!"MemberAttributes" l ↦□ a ∗
      ufRoIs membershippb.Attributes a)

instance memberAttrUfIs_persistent (l : Loc) : Persistent (memberAttrUfIs (GF := GF) l) := by
  unfold memberAttrUfIs; infer_instance

/-- The `*membershippb.DowngradeInfoSetRequest` `d` (not nil): its `Enabled` and `Ver`,
read-only. -/
def downgradeInfoSetIs (d : Loc) (dm : DowngradeModel) : IProp GF :=
  iprop(⌜d ≠ null⌝ ∗
    structFieldRef membershippb.DowngradeInfoSetRequest go!"Enabled" d ↦□ dm.enabled ∗
    structFieldRef membershippb.DowngradeInfoSetRequest go!"Ver" d ↦□ dm.ver)

instance headerIs_persistent (h : Loc) (hm : HeaderModel) : Persistent (headerIs (GF := GF) h hm) := by
  unfold headerIs; infer_instance

instance compactionIs_persistent (c : Loc) (rev : w64) : Persistent (compactionIs (GF := GF) c rev) := by
  unfold compactionIs; infer_instance

instance leaseGrantIs_persistent (l : Loc) (g : LeaseGrantModel) : Persistent (leaseGrantIs (GF := GF) l g) := by
  unfold leaseGrantIs; infer_instance

instance leaseRevokeIs_persistent (l : Loc) (id : w64) : Persistent (leaseRevokeIs (GF := GF) l id) := by
  unfold leaseRevokeIs; infer_instance

instance leasePrimaryIs_persistent (l : Loc) (m : w64) : Persistent (leasePrimaryIs (GF := GF) l m) := by
  unfold leasePrimaryIs; infer_instance

instance alarmRequestIs_persistent (a : Loc) (am : AlarmModel) : Persistent (alarmRequestIs (GF := GF) a am) := by
  unfold alarmRequestIs; infer_instance

instance leaseCheckpointIs_persistent (l : Loc) (cms : List CheckpointModel) : Persistent (leaseCheckpointIs (GF := GF) l cms) := by
  unfold leaseCheckpointIs checkpointIs; infer_instance

instance authenticateIs_persistent (a : Loc) (am : AuthenticateModel) : Persistent (authenticateIs (GF := GF) a am) := by
  unfold authenticateIs; infer_instance

instance authUserGetIs_persistent (u : Loc) (name : GoString) : Persistent (authUserGetIs (GF := GF) u name) := by
  unfold authUserGetIs; infer_instance

instance authRoleGetIs_persistent (r : Loc) (role : GoString) : Persistent (authRoleGetIs (GF := GF) r role) := by
  unfold authRoleGetIs; infer_instance

instance authUserAddIs_persistent (u : Loc) (m : UserAddModel) : Persistent (authUserAddIs (GF := GF) u m) := by
  unfold authUserAddIs; infer_instance

instance authRoleAddIs_persistent (r : Loc) (name : GoString) : Persistent (authRoleAddIs (GF := GF) r name) := by
  unfold authRoleAddIs; infer_instance

instance clusterVersionSetIs_persistent (c : Loc) (ver : GoString) : Persistent (clusterVersionSetIs (GF := GF) c ver) := by
  unfold clusterVersionSetIs; infer_instance

instance memberAttrSetIs_persistent (c : Loc) (m : MemberAttrModel) : Persistent (memberAttrSetIs (GF := GF) c m) := by
  unfold memberAttrSetIs; infer_instance

instance downgradeInfoSetIs_persistent (d : Loc) (dm : DowngradeModel) : Persistent (downgradeInfoSetIs (GF := GF) d dm) := by
  unfold downgradeInfoSetIs; infer_instance

/-- An `InternalRaftRequest` field: its value `l` and what it holds. -/
abbrev irrField (p : Loc) (f : GoString) (Q : Loc → IProp GF) : IProp GF :=
  iprop(∃ l : Loc, structFieldRef etcdserverpb.InternalRaftRequest f p ↦□ l ∗ Q l)

/-- A presence-only field with its unknown fields gives the field's presence (kvscw-r1d). -/
theorem irrField_presentUf (p : Loc) (f : GoString) (T : Type) (b : Bool) :
    irrField (GF := GF) p f (fun l => presentUfIs T l b) ⊢ irrField p f (fun l => presentIs l b) := by
  iintro ⟨%l, #Hl, #Hu⟩
  iexists l
  iframe Hl
  iapply presentUfIs_present
  iexact Hu

/-- **The `*pb.InternalRaftRequest` `p` (not nil) holds `rq`**: every field read-only. -/
def internalRaftRequestIs (p : Loc) (rq : IRRModel) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗
    structFieldRef etcdserverpb.InternalRaftRequest go!"ID" p ↦□ rq.id ∗
    irrField p go!"Header" (fun l => optReqIs l rq.header headerIs) ∗
    irrField p go!"Range" (fun l => optReqIs l rq.range txn.rangeRequestIs) ∗
    irrField p go!"Put" (fun l => optReqIs l rq.put txn.putRequestIs) ∗
    irrField p go!"DeleteRange" (fun l => optReqIs l rq.deleteRange txn.deleteRangeRequestIs) ∗
    irrField p go!"Txn" (fun l => optReqIs l rq.txnW txn.txnRequestIsW) ∗
    irrField p go!"Compaction" (fun l => optReqIs l rq.compaction compactionIs) ∗
    irrField p go!"LeaseGrant" (fun l => optReqIs l rq.leaseGrant leaseGrantIs) ∗
    irrField p go!"LeaseRevoke" (fun l => optReqIs l rq.leaseRevoke leaseRevokeIs) ∗
    irrField p go!"Alarm" (fun l => optReqIs l rq.alarm alarmRequestIs) ∗
    irrField p go!"LeaseCheckpoint" (fun l => optReqIs l rq.leaseCheckpoint leaseCheckpointIs) ∗
    structFieldRef etcdserverpb.InternalRaftRequest go!"LeaseRevokeClaim" p ↦□ rq.leaseRevokeClaim ∗
    irrField p go!"LeasePrimary" (fun l => optReqIs l rq.leasePrimary leasePrimaryIs) ∗
    irrField p go!"AuthEnable" (fun l => presentIs l rq.authEnable) ∗
    irrField p go!"AuthDisable" (fun l => presentIs l rq.authDisable) ∗
    irrField p go!"AuthStatus" (fun l => presentIs l rq.authStatus) ∗
    irrField p go!"Authenticate" (fun l => optReqIs l rq.authenticate authenticateIs) ∗
    irrField p go!"AuthUserAdd" (fun l => optReqIs l rq.authUserAdd authUserAddIs) ∗
    irrField p go!"AuthUserDelete" (fun l => optReqIs l rq.authUserDelete authUserDeleteIs) ∗
    irrField p go!"AuthUserGet" (fun l => optReqIs l rq.authUserGet authUserGetIs) ∗
    irrField p go!"AuthUserChangePassword"
      (fun l => optReqIs l rq.authUserChangePassword authUserChangePasswordIs) ∗
    irrField p go!"AuthUserGrantRole" (fun l => optReqIs l rq.authUserGrantRole authUserGrantRoleIs) ∗
    irrField p go!"AuthUserRevokeRole" (fun l => optReqIs l rq.authUserRevokeRole authUserRevokeRoleIs) ∗
    irrField p go!"AuthUserList" (fun l => presentIs l rq.authUserList) ∗
    irrField p go!"AuthRoleList" (fun l => presentIs l rq.authRoleList) ∗
    irrField p go!"AuthRoleAdd" (fun l => optReqIs l rq.authRoleAdd authRoleAddIs) ∗
    irrField p go!"AuthRoleDelete" (fun l => optReqIs l rq.authRoleDelete authRoleDeleteIs) ∗
    irrField p go!"AuthRoleGet" (fun l => optReqIs l rq.authRoleGet authRoleGetIs) ∗
    irrField p go!"AuthRoleGrantPermission"
      (fun l => optReqIs l rq.authRoleGrantPermission authRoleGrantPermissionIs) ∗
    irrField p go!"AuthRoleRevokePermission"
      (fun l => optReqIs l rq.authRoleRevokePermission authRoleRevokePermissionIs) ∗
    irrField p go!"ClusterVersionSet" (fun l => optReqIs l rq.clusterVersionSet clusterVersionSetIs) ∗
    irrField p go!"ClusterMemberAttrSet"
      (fun l => optReqIs l rq.clusterMemberAttrSet memberAttrSetIs) ∗
    irrField p go!"DowngradeInfoSet" (fun l => optReqIs l rq.downgradeInfoSet downgradeInfoSetIs) ∗
    irrField p go!"DowngradeVersionTest" (fun l => presentIs l rq.downgradeVersionTest))

instance internalRaftRequestIs_persistent (p : Loc) (rq : IRRModel) :
    Persistent (internalRaftRequestIs (GF := GF) p rq) := by
  unfold internalRaftRequestIs headerIs compactionIs leaseGrantIs leaseRevokeIs leasePrimaryIs alarmRequestIs
    leaseCheckpointIs checkpointIs authenticateIs authUserGetIs authRoleGetIs authUserAddIs
    authRoleAddIs authUserGrantRoleIs authRoleGrantPermissionIs clusterVersionSetIs
    memberAttrSetIs downgradeInfoSetIs
  infer_instance

/-- A set field's predicate that is a separating conjunction, persistent, split (kvscw-r1). -/
theorem optReqIs_sep {α : Type} (l : Loc) (o : Option α) (P Q : Loc → α → IProp GF) :
    optReqIs (GF := GF) l o (fun l a => iprop(P l a ∗ Q l a)) ⊢ optReqIs l o P ∗ optReqIs l o Q := by
  cases o with
  | none =>
    simp only [optReqIs]
    iintro %h
    isplit
    · ipureintro; exact h
    · ipureintro; exact h
  | some a =>
    simp only [optReqIs]
    iintro ⟨H1, H2⟩
    isplitl [H1]
    · iexact H1
    · iexact H2

/-- **Every level's `unknownFields` of the request `p` holding `rq`, but its header's, read-only** (F1's fix, 2026-12-06,
coordinator-E #84 7460644362, option A; `notes/specs-only/ledger.md`): the request's own (`ufRoIs`), and for each
set sub-request its own and its nested messages' (the transaction's every level, `EtcdPb.txnReqUfRo`; a lease
checkpoint's checkpoints, `EtcdPb.leaseCheckpointReqUfRo`; a lease-primary claim's own, since 2026-12-08, coordinator-E #90
7511145239; a member's attributes, `memberAttrUfIs`; a user addition's
options and a permission grant's permission are their requests' predicates', `auth.userOptsAt`, `auth.ownPermW`), and
`DowngradeVersionTest`'s (`presentUfIs`); the five presence-only sub-messages' are `internalRaftRequestIs`'s already. What `proto.Marshal`
reads (and copies) of every reachable message beyond its exported fields; with it no spec writing a lone
`unknownFields` can run concurrently with `proto.MarshalIRR`. The proposer allocates the request and owns its own
cell; each sub-request's come from the gRPC request model (`recv`) or from the proposer's own allocation. -/
def irrUfNoHdrIs (p : Loc) (rq : IRRModel) : IProp GF :=
  iprop(ufRoIs etcdserverpb.InternalRaftRequest p ∗
    irrField p go!"Range" (fun l => optReqIs l rq.range (fun l _ => ufRoIs etcdserverpb.RangeRequest l)) ∗
    irrField p go!"Put" (fun l => optReqIs l rq.put (fun l _ => ufRoIs etcdserverpb.PutRequest l)) ∗
    irrField p go!"DeleteRange" (fun l => optReqIs l rq.deleteRange (fun l _ => ufRoIs etcdserverpb.DeleteRangeRequest l)) ∗
    irrField p go!"Txn" (fun l => optReqIs l rq.txnW (fun l _ => ∃ c, EtcdPb.txnReqUfRo l c)) ∗
    irrField p go!"Compaction" (fun l => optReqIs l rq.compaction (fun l _ => ufRoIs etcdserverpb.CompactionRequest l)) ∗
    irrField p go!"LeaseGrant" (fun l => optReqIs l rq.leaseGrant (fun l _ => ufRoIs etcdserverpb.LeaseGrantRequest l)) ∗
    irrField p go!"LeaseRevoke" (fun l => optReqIs l rq.leaseRevoke (fun l _ => ufRoIs etcdserverpb.LeaseRevokeRequest l)) ∗
    irrField p go!"Alarm" (fun l => optReqIs l rq.alarm (fun l _ => ufRoIs etcdserverpb.AlarmRequest l)) ∗
    irrField p go!"LeaseCheckpoint" (fun l => optReqIs l rq.leaseCheckpoint
      (fun l _ => ∃ x, EtcdPb.leaseCheckpointReqUfRo l x)) ∗
    irrField p go!"LeasePrimary" (fun l => optReqIs l rq.leasePrimary
      (fun l _ => ufRoIs etcdserverpb.LeasePrimaryRequest l)) ∗
    irrField p go!"Authenticate" (fun l => optReqIs l rq.authenticate
      (fun l _ => ufRoIs etcdserverpb.InternalAuthenticateRequest l)) ∗
    irrField p go!"AuthUserAdd" (fun l => optReqIs l rq.authUserAdd
      (fun l _ => ufRoIs etcdserverpb.AuthUserAddRequest l)) ∗
    irrField p go!"AuthUserDelete" (fun l => optReqIs l rq.authUserDelete
      (fun l _ => ufRoIs etcdserverpb.AuthUserDeleteRequest l)) ∗
    irrField p go!"AuthUserGet" (fun l => optReqIs l rq.authUserGet (fun l _ => ufRoIs etcdserverpb.AuthUserGetRequest l)) ∗
    irrField p go!"AuthUserChangePassword" (fun l => optReqIs l rq.authUserChangePassword
      (fun l _ => ufRoIs etcdserverpb.AuthUserChangePasswordRequest l)) ∗
    irrField p go!"AuthUserGrantRole" (fun l => optReqIs l rq.authUserGrantRole
      (fun l _ => ufRoIs etcdserverpb.AuthUserGrantRoleRequest l)) ∗
    irrField p go!"AuthUserRevokeRole" (fun l => optReqIs l rq.authUserRevokeRole
      (fun l _ => ufRoIs etcdserverpb.AuthUserRevokeRoleRequest l)) ∗
    irrField p go!"AuthRoleAdd" (fun l => optReqIs l rq.authRoleAdd (fun l _ => ufRoIs etcdserverpb.AuthRoleAddRequest l)) ∗
    irrField p go!"AuthRoleDelete" (fun l => optReqIs l rq.authRoleDelete
      (fun l _ => ufRoIs etcdserverpb.AuthRoleDeleteRequest l)) ∗
    irrField p go!"AuthRoleGet" (fun l => optReqIs l rq.authRoleGet (fun l _ => ufRoIs etcdserverpb.AuthRoleGetRequest l)) ∗
    irrField p go!"AuthRoleGrantPermission" (fun l => optReqIs l rq.authRoleGrantPermission
      (fun l _ => ufRoIs etcdserverpb.AuthRoleGrantPermissionRequest l)) ∗
    irrField p go!"AuthRoleRevokePermission" (fun l => optReqIs l rq.authRoleRevokePermission
      (fun l _ => ufRoIs etcdserverpb.AuthRoleRevokePermissionRequest l)) ∗
    irrField p go!"ClusterVersionSet" (fun l => optReqIs l rq.clusterVersionSet
      (fun l _ => ufRoIs membershippb.ClusterVersionSetRequest l)) ∗
    irrField p go!"ClusterMemberAttrSet" (fun l => optReqIs l rq.clusterMemberAttrSet
      (fun l _ => memberAttrUfIs l)) ∗
    irrField p go!"DowngradeInfoSet" (fun l => optReqIs l rq.downgradeInfoSet
      (fun l _ => ufRoIs membershippb.DowngradeInfoSetRequest l)) ∗
    irrField p go!"DowngradeVersionTest"
      (fun l => presentUfIs etcdserverpb.DowngradeVersionTestRequest l rq.downgradeVersionTest))

instance irrUfNoHdrIs_persistent (p : Loc) (rq : IRRModel) :
    Persistent (irrUfNoHdrIs (GF := GF) p rq) := by
  unfold irrUfNoHdrIs; infer_instance

/-- **What `proto.Marshal` reads of the request `p` beyond `internalRaftRequestIs`** (kvscw-r1, 2026-12-06;
kvscw-r1d, the same day): read-only at some value, its compaction's `Physical` (`compactionPhysIs`), its
`DowngradeVersionTest`'s `Ver` (`downgradeVersionTestIs`), and the `unknownFields` of its five presence-only
sub-messages (`presentUfIs`: `AuthEnable`, `AuthDisable`, `AuthStatus`, `AuthUserList`, `AuthRoleList`, which have
no exported field), and (F1's fix, 2026-12-06, coordinator-E #84 7460644362, `notes/specs-only/ledger.md`) the
`unknownFields` of every other message the request reaches: its own and every sub-message's (`irrUfNoHdrIs`), and
its header's. With `internalRaftRequestIs`, every exported field and every `unknownFields` `Marshal` reads is owned,
so no spec that writes any of them, a message whole or its `unknownFields` alone (protobuf-go's `proto.Merge` of a
message holding only unknown fields), can run on the request concurrently. What it does not own: the `state` and
`sizeCache` cells, which a concurrent `Marshal` or `proto.Size` writes atomically to a value fixed by the content. The reviews: `notes/axiom-review/marshalirr-errarm.md` (a torn concurrent write of `Ver` faults
`Marshal`), `notes/axiom-review/marshalirr-uf-gotest/` (a concurrent `proto.Unmarshal` into an `AuthEnableRequest`
does). -/
def irrMarshalExtraIs (p : Loc) (rq : IRRModel) : IProp GF :=
  iprop(irrField p go!"Compaction" (fun l => optReqIs l rq.compaction (fun c _ => compactionPhysIs c)) ∗
    irrField p go!"AuthEnable" (fun l => presentUfIs etcdserverpb.AuthEnableRequest l rq.authEnable) ∗
    irrField p go!"AuthDisable" (fun l => presentUfIs etcdserverpb.AuthDisableRequest l rq.authDisable) ∗
    irrField p go!"AuthStatus" (fun l => presentUfIs etcdserverpb.AuthStatusRequest l rq.authStatus) ∗
    irrField p go!"AuthUserList" (fun l => presentUfIs etcdserverpb.AuthUserListRequest l rq.authUserList) ∗
    irrField p go!"AuthRoleList" (fun l => presentUfIs etcdserverpb.AuthRoleListRequest l rq.authRoleList) ∗
    irrField p go!"DowngradeVersionTest" (fun l => downgradeVersionTestIs l rq.downgradeVersionTest) ∗
    irrUfNoHdrIs p rq ∗
    irrField p go!"Header" (fun l => optReqIs l rq.header (fun l _ => ufRoIs etcdserverpb.RequestHeader l)))

instance irrMarshalExtraIs_persistent (p : Loc) (rq : IRRModel) :
    Persistent (irrMarshalExtraIs (GF := GF) p rq) := by
  unfold irrMarshalExtraIs; infer_instance

/-- **The `*pb.InternalRaftRequest` `p` holds `rq`, with every exported field `proto.Marshal` reads read-only, and
the presence-only sub-messages' `unknownFields`** (kvscw-r1, 2026-12-06, R1 narrowed, coordinator-E #84 7457326070
option (b′); kvscw-r1d the same day, the `unknownFields`; kvscw-r1a, option (a′), the applier side):
`internalRaftRequestIs` and `irrMarshalExtraIs` (which says what it leaves unowned). The precondition of
the warnings `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` (whose `String()` formats
the whole request); the decoder gives it
(`MustUnmarshalMessage.specIRR`), through the uber-applier's `Apply`/`dispatch` (`irrWrapperFullIs`) and the server
state's packaged contracts `uberKVC`/`uberAdmC`. The chain's view (`irrWrapperIs`, `applierTriples`/`cmpTriple`)
keeps `internalRaftRequestIs`: this predicate gives it (`internalRaftRequestFullIs_weak`). -/
def internalRaftRequestFullIs (p : Loc) (rq : IRRModel) : IProp GF :=
  iprop(internalRaftRequestIs p rq ∗ irrMarshalExtraIs p rq)

instance internalRaftRequestFullIs_persistent (p : Loc) (rq : IRRModel) :
    Persistent (internalRaftRequestFullIs (GF := GF) p rq) := by
  unfold internalRaftRequestFullIs; infer_instance

/-- **The full predicate gives the applier's** (`internalRaftRequestIs`: two conjuncts dropped). -/
theorem internalRaftRequestFullIs_weak (p : Loc) (rq : IRRModel) :
    internalRaftRequestFullIs (GF := GF) p rq ⊢ internalRaftRequestIs p rq := by
  unfold internalRaftRequestFullIs; iintro ⟨H, -⟩; iexact H

/-- **The request's `Txn` field, in the model's terms** (E3e): the wire transaction's
`txnRequestIsW` gives its model's `txnRequestIs`, when its puts name the lease `0` under `IgnoreLease`
(`wireOk`, kvscw P5: of a committed entry, `rqOk`'s). -/
theorem optReqIs_txnW (l : Loc) (rq : IRRModel) (hz : ∀ tw, rq.txnW = some tw → tw.wireOk) :
    optReqIs (GF := GF) l rq.txnW txn.txnRequestIsW ⊢ optReqIs l rq.txn txn.txnRequestIs := by
  unfold IRRModel.txn
  cases h : rq.txnW with
  | none => simp only [optReqIs, Option.map]; iintro H; iexact H
  | some tw => simp only [optReqIs, Option.map]; iapply txn.txnRequestIsW_plain _ _ (hz tw h)

/-- **The request's `Txn` field is `nil` exactly when it has none** (of the wire's `txnRequestIsW`; what
the type switches read, without `optReqIs_txnW`'s premise). -/
theorem optReqIs_txnW_null (l : Loc) (rq : IRRModel) :
    optReqIs (GF := GF) l rq.txnW txn.txnRequestIsW ⊢ ⌜l = null ↔ rq.txn = none⌝ := by
  unfold IRRModel.txn
  cases rq.txnW with
  | none => simp only [optReqIs, Option.map]; iintro %h; ipureintro; simp [h]
  | some tw =>
    simp only [optReqIs, Option.map]
    unfold txn.txnRequestIsW
    iintro ⟨%h, -⟩
    ipureintro; simp [h]

/-- **Every level's unknown fields of the request `rq` at `p`, read-only, as decoded** (#81 F7, 2026-12-05):
the decoded content `c` of `rq` (`irrOfC c = rq`), each of its messages' unknown fields read-only at `c`'s bytes,
following the pointers from `p` (`EtcdPb.irrUfRo`), and each level's bytes parse as protowire fields at its schema
(`irrUfValid c`). What prototext reads, and needs well-formed, when it formats the request
(`InternalRaftStringer.String`, in the server's warnings `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest`); the
decoder gives it (`apply.irrDecSt_is`, `irrDecodeC_valid`). Also (#81 F7 follow-up, 2026-12-05) the decoder's depth
bound on the transaction (`irrWTxn.marshals`: its nesting at most protobuf-go's recursion limit less one, as
`Unmarshal` checks; `irrDecodeC_valid`'s `irrStrOk`): formatting recurses once per nested transaction level
(`txnRequestStringer.String` ↔ `requestOpStringer.String`), and an unbounded nesting overflows Go's goroutine stack
(≈ 1.9 M levels at the 1 GB default), which Perennial's semantics does not model. Also (2026-12-28) its transaction
frozen (`EtcdPb.txnReqRoC`), which the redacting stringer reads, and the request's size (`auth.reqFieldMax`), which bounds
the length of the text. -/
def irrUfIs (p : Loc) (rq : IRRModel) : IProp GF :=
  iprop(∃ c : EtcdPb.IrrC, EtcdPb.irrUfRo p c ∗
    EtcdPb.irrUfField p go!"Txn" (fun q => EtcdPb.optUfRo (fun q (x : EtcdPb.irrWTxn.C) => EtcdPb.txnReqRoC q x) q c.txn) ∗
    ⌜EtcdPb.irrUfValid c ∧ (∀ x, c.txn = some x → EtcdPb.irrWTxn.marshals x) ∧ irrOfC c = rq ∧
      EtcdPb.irrSize c ≤ auth.reqFieldMax⌝)

instance irrUfIs_persistent (p : Loc) (rq : IRRModel) : Persistent (irrUfIs (GF := GF) p rq) := by
  haveI := fun (c : EtcdPb.IrrC) q => EtcdPb.optUfRo_pers (GF := GF) (fun q (x : EtcdPb.irrWTxn.C) => EtcdPb.txnReqRoC q x)
    (fun p x => EtcdPb.txnReqRoC_persistent p x) q c.txn
  unfold irrUfIs; infer_instance

/-- **The `*InternalRaftRequestWrapper` `r`** (not nil; `apply.Apply` builds it): its request
`rq` and its `SkipRangeExecution` `skip`, read-only; (S0's F4) `rq` decoded, so its auth strings
valid UTF-8 (`irrUtf8`, from `irrDecode_utf8`); (#81 F7) its unknown fields at every level read-only and
well-formed (`irrUfIs`, from the decoder). -/
def irrWrapperIs (r : Loc) (rq : IRRModel) (skip : Bool) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ ∃ p : Loc,
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.InternalRaftRequestWrapper
      go!"InternalRaftRequest" r ↦□ p ∗ internalRaftRequestIs p rq ∗ irrUfIs p rq ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.InternalRaftRequestWrapper
      go!"SkipRangeExecution" r ↦□ skip ∗ ⌜irrUtf8 rq⌝)

instance irrWrapperIs_persistent (r : Loc) (rq : IRRModel) (skip : Bool) :
    Persistent (irrWrapperIs (GF := GF) r rq skip) := by
  unfold irrWrapperIs; infer_instance

/-- **`irrWrapperIs` with the request's full predicate** (kvscw-r1, 2026-12-06): `internalRaftRequestFullIs` in
place of `internalRaftRequestIs`. The uber-applier's own triples (`uberApplier.Apply`, `dispatch`, and `apply.Apply`'s
method contract) take it, since `dispatch`'s deferred warnings need it; the chain's (`applierTriples`) keep
`irrWrapperIs`, which it gives (`irrWrapperFullIs_weak`). -/
def irrWrapperFullIs (r : Loc) (rq : IRRModel) (skip : Bool) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ ∃ p : Loc,
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.InternalRaftRequestWrapper
      go!"InternalRaftRequest" r ↦□ p ∗ internalRaftRequestFullIs p rq ∗ irrUfIs p rq ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.InternalRaftRequestWrapper
      go!"SkipRangeExecution" r ↦□ skip ∗ ⌜irrUtf8 rq⌝)

instance irrWrapperFullIs_persistent (r : Loc) (rq : IRRModel) (skip : Bool) :
    Persistent (irrWrapperFullIs (GF := GF) r rq skip) := by
  unfold irrWrapperFullIs; infer_instance

/-- **The full wrapper gives the applier's** (`irrWrapperIs`). -/
theorem irrWrapperFullIs_weak (r : Loc) (rq : IRRModel) (skip : Bool) :
    irrWrapperFullIs (GF := GF) r rq skip ⊢ irrWrapperIs r rq skip := by
  unfold irrWrapperFullIs irrWrapperIs
  iintro ⟨%Hr, %p, #Hp, #Hf, #Hu, #Hs, %Hutf⟩
  isplitr
  · ipureintro; exact Hr
  iexists p
  isplitr
  · iexact Hp
  isplitr
  · iapply internalRaftRequestFullIs_weak; iexact Hf
  isplitr
  · iexact Hu
  isplitr
  · iexact Hs
  ipureintro; exact Hutf

end defs

end apply
end EtcdGrove
end Perennial
