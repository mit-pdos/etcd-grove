/-
The membership package's predicates (unit P1b, 2026-10-14): what the server's request path
knows of its `*RaftCluster`. Lean-first (no Rocq counterpart).

* `clusterCid c cid`: `c.cid` is `cid`, read-only (written once, by `SetID` at bootstrap, before
  the server serves requests).
* `memberIs m id`: a `*Member` `m` owned, field by field (the embedded `RaftAttributes` and
  `Attributes` split), its `ID` `id`, its two URL slices owned; `ownMember m`: some id.
* `isRaftCluster c` (persistent): `c`'s embedded `sync.Mutex` guards the `members` map, whose
  values are owned members and which has an entry for the local member `c.localID` (read-only;
  2026-10-18: `localKept`, until then an axiomatized predicate) (`RaftCluster`'s other fields,
  also guarded, are not described: `Members` reads only the map). The map's size is at most `2 ^ 62` (`sort.Sort`'s bound; a
  cluster has a handful of members). A contract of names-only code (the cluster's mutators,
  `AddMember` etc., are not translated): a premise of the server's start.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Perennial.Proof.sync
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.MemberModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs
public import Proof.github_com.Masterminds.semver.v3.Str
public import Perennial.Ghost.MonoNat
public import Perennial.Ghost.DGhostVar

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

abbrev membership.mIDAddr (m : Loc) : Loc := structFieldRef membership.Member go!"ID" m
abbrev membership.mRaftAttrAddr (m : Loc) : Loc :=
  structFieldRef membership.Member go!"RaftAttributes" m
abbrev membership.mAttrAddr (m : Loc) : Loc := structFieldRef membership.Member go!"Attributes" m
abbrev membership.mPeerURLsAddr (m : Loc) : Loc :=
  structFieldRef membership.RaftAttributes go!"PeerURLs" (membership.mRaftAttrAddr m)
abbrev membership.mIsLearnerAddr (m : Loc) : Loc :=
  structFieldRef membership.RaftAttributes go!"IsLearner" (membership.mRaftAttrAddr m)
abbrev membership.mNameAddr (m : Loc) : Loc :=
  structFieldRef membership.Attributes go!"Name" (membership.mAttrAddr m)
abbrev membership.mClientURLsAddr (m : Loc) : Loc :=
  structFieldRef membership.Attributes go!"ClientURLs" (membership.mAttrAddr m)

abbrev membership.rcMutexAddr (c : Loc) : Loc := structFieldRef membership.RaftCluster go!"Mutex" c
abbrev membership.rcMembersAddr (c : Loc) : Loc :=
  structFieldRef membership.RaftCluster go!"members" c
abbrev membership.rcLocalIDAddr (c : Loc) : Loc :=
  structFieldRef membership.RaftCluster go!"localID" c
abbrev membership.rcVersionChangedAddr (c : Loc) : Loc :=
  structFieldRef membership.RaftCluster go!"versionChanged" c
abbrev membership.rcRemovedAddr (c : Loc) : Loc :=
  structFieldRef membership.RaftCluster go!"removed" c
abbrev membership.rcLgAddr (c : Loc) : Loc := structFieldRef membership.RaftCluster go!"lg" c
abbrev membership.rcBeAddr (c : Loc) : Loc := structFieldRef membership.RaftCluster go!"be" c
abbrev membership.rcCidAddr (c : Loc) : Loc := structFieldRef membership.RaftCluster go!"cid" c
abbrev membership.rcVersionAddr (c : Loc) : Loc :=
  structFieldRef membership.RaftCluster go!"version" c
abbrev membership.rcDowngradeInfoAddr (c : Loc) : Loc :=
  structFieldRef membership.RaftCluster go!"downgradeInfo" c

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `c.cid` holds `cid`, read-only (persistent). -/
def membership.clusterCid (c : Loc) (cid : w64) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"cid" c
    ↦□ cid)

instance membership.clusterCid_persistent (c : Loc) (cid : w64) :
    Persistent (membership.clusterCid (GF := GF) c cid) := by
  unfold membership.clusterCid; infer_instance

-- (2026-12-11, `notes/specs-only/ledger.md`, "`membership.peerURLsOk` …") the opaque `membership.peerURLsOk`
-- (unit N4, D14e, 2026-10-17: "`types.NewURLs(us)` returns no error") deleted: false for a host without a port,
-- which `bootGo.bootURLsPlain` admits (`NewURLs(["http://a"])` fails: `URL address does not have the form "host:port"`, go1.27.3), and used by no proof.

/-- The member `m`, owned, with the id `id` (its fields, and its URL slices' elements; until D43
M5e, 2026-10-26, also its peer URLs parsing, `peerURLsOk`, which no reader of the cluster used:
`NewServer` takes it from the bootstrap contract's directory facts). -/
def membership.memberIs (m : Loc) (id : w64) : IProp GF :=
  iprop(⌜m ≠ null⌝ ∗ ∃ (pu cu : GoSlice) (il : Bool) (nm : GoString) (pus cus : List GoString),
    membership.mIDAddr m ↦ id ∗ membership.mPeerURLsAddr m ↦ pu ∗
    membership.mIsLearnerAddr m ↦ il ∗ membership.mNameAddr m ↦ nm ∗
    membership.mClientURLsAddr m ↦ cu ∗ pu ↦* pus ∗ cu ↦* cus)

/-- **The member `m` at the fraction `q`, with the value `mm`** (D43 M5b, 2026-10-26): its fields
and its peer URLs' elements at `q`, its client URLs' elements read-only (2026-11-02, the
cluster-rows stage, until then at `q`: `UpdateAttributes` stores the request's attributes in the
member, `m.Attributes = attr`, `cluster.go:472`, so the member's `ClientURLs` is then the request's
array, which the apply thread holds read-only; no Go code writes the elements of a member's client
URLs: `Clone` copies them, the writers replace the slice). (No `peerURLsOk` since D43 M5e, as
`memberIs`.) The cluster's lock holds half of each member it lists (`rcLockInv`, through `memAt`),
the apply thread (`clusterMem`) the other half; both carry the read-only client URLs. Its peer-URL
slice is nil exactly when `mm.peerNil` (B3, 2026-12-04, coordinator-E #50 7419009237: what
`json.Marshal` writes, `null` or `[]`, `apply.memberEnc`). The addresses of its two embedded structs
(`RaftAttributes`, `Attributes`) are not nil (msm-noax, 2026-12-04: what puts the fields back together
into the record's points-to, `typedPointsto_combine`, for `MustSaveMemberToBackend`'s
`json.Marshal(m)`; every member comes from a record's points-to, which gives them). -/
def membership.memberAt (m : Loc) (q : Qp) (mm : apply.MemberM) : IProp GF :=
  iprop(⌜m ≠ null⌝ ∗ ∃ (pu cu : GoSlice),
    membership.mIDAddr m ↦{DFrac.own q} mm.id ∗ membership.mPeerURLsAddr m ↦{DFrac.own q} pu ∗
    membership.mIsLearnerAddr m ↦{DFrac.own q} mm.isLearner ∗
    membership.mNameAddr m ↦{DFrac.own q} mm.name ∗
    membership.mClientURLsAddr m ↦{DFrac.own q} cu ∗ pu ↦*{DFrac.own q} mm.peerURLs ∗
    cu ↦*□ mm.clientURLs ∗ ⌜(mm.peerNil = true ↔ pu = slice.nil) ∧
      membership.mRaftAttrAddr m ≠ null ∧ membership.mAttrAddr m ≠ null⌝)

/-- A member record `l` the backend's read made, with its ID `id` (bootstrap restart S1, 2026-11-29: the
map key, which `buildConfStateFromV3store`'s `confStateFromMembers` reads), its peer URLs `pus` and (route B,
2026-11-25) its learner flag `il`. -/
def membership.memberReadAt (l : Loc) (id : w64) (pus : List GoString) (il : Bool) : IProp GF :=
  iprop(∃ pu : GoSlice, ⌜l ≠ null⌝ ∗ membership.mIDAddr l ↦ id ∗
    membership.mPeerURLsAddr l ↦ pu ∗ pu ↦* pus ∗ membership.mIsLearnerAddr l ↦ il)

/-- The members map `mp` the backend's read returns, of the members' peer URLs and learner flags
`mems`; each record's ID is its key. -/
def membership.membersRead (mp : Loc) (mems : GMap w64 (List GoString × Bool)) : IProp GF :=
  iprop(∃ ml : GMap w64 Loc, mp ↦$ ml ∗ ⌜∀ k, (ml !! k).isSome = (mems !! k).isSome⌝ ∗
    [∗map] k ↦ l ∈ ml, ∃ (pus : List GoString) (il : Bool), ⌜mems !! k = some (pus, il)⌝ ∗
      membership.memberReadAt l k pus il)

/-- The members map and their values have the same keys (and so the same size). -/
def membership.memDom (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) : Prop :=
  (∀ k, (ms !! k).isSome = (mem !! k).isSome) ∧ GMap.size ms = GMap.size mem

/-- **The cluster `c`'s members map at the fraction `q`** (D43 M5b, 2026-10-26): `c.members` is
`mp`, holding the members `ms`, each member at `q` with its value in `mem` (the two maps with the
same keys). The cluster's lock holds it at half; the apply thread's `clusterMem` the other half. -/
def membership.memAt (c : Loc) (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) :
    IProp GF :=
  iprop(∃ mp : Loc, membership.rcMembersAddr c ↦{DFrac.own q} mp ∗ mp ↦${DFrac.own q} ms ∗
    ⌜membership.memDom ms mem⌝ ∗
    [∗map] k ↦ m ∈ ms, membership.memberAt m q ((mem !! k).getD default))

/-- **The cluster `c`'s in-memory members are `mem`** (exclusive; D22, 2026-10-23, option (i) of
"D22c decided": `c.members`, each member as the record its JSON unmarshals to; opaque until D43
M5b, 2026-10-26, now defined, the user's decision): the apply thread's half of the members map
(`memAt`), whose other half the cluster's lock holds. `bootstrap`'s contract gives it at the boot
log's members (`memBoot`); the cluster's writers take it and give it back changed. -/
def membership.clusterMem (c : Loc) (mem : GMap w64 apply.MemberM) : IProp GF :=
  iprop(∃ ms : GMap w64 Loc, membership.memAt c (1 : Qp).half ms mem)

/-- **`clusterMem` with the location of one member** (D43 M5e, 2026-10-26): the apply thread's
half of the members map, the member `id`'s record at `m` (`AddMember`'s answer, whose fields
`applyConfChange` reads afterwards). -/
def membership.clusterMemIn (c : Loc) (mem : GMap w64 apply.MemberM) (id : w64) (m : Loc) :
    IProp GF :=
  iprop(∃ ms : GMap w64 Loc, membership.memAt c (1 : Qp).half ms mem ∗ ⌜ms !! id = some m⌝)

/-- The member `m`, owned (some id), the addresses of its two nested structs non-null (`Clone` gives
them: what joining its fields back into one `Member` points-to takes, `typedPointsto_combine`; #85,
the members handler's `json.Encode`, 2026-12-05). -/
def membership.ownMember (m : Loc) : IProp GF :=
  iprop(∃ id : w64, membership.memberIs m id ∗
    ⌜membership.mRaftAttrAddr m ≠ null ∧ membership.mAttrAddr m ≠ null⌝)

/-- The slice `sl` of members `ms`, owned (`Members()`' result). -/
def membership.membersAt (sl : GoSlice) (ms : List Loc) : IProp GF :=
  iprop(sl ↦* ms ∗ [∗list] m ∈ ms, membership.ownMember m)

/-- **The local member `lid` in the cluster** (pure; F12 F-1, E1′, 2026-12-10, coordinator-E #84 7593848300,
`notes/specs-only/ledger.md`): in the members map `ms`, or a member of the cluster's URL map `U` (a boot
member: `U` is fixed when the mutex is made, at a restart the boot log's members' URLs) never removed (`rm`).
Go's restart from an image inside the bootstrap batch loads only the first boot members (`Recover`), and the
replay of the rest of the batch adds the others, the local one among them; until then it is absent from the
map (the fork's `IsLocalMemberLearner` answers `false` for it). Until 2026-12-10: `ms !! lid ≠ none`. -/
def membership.localIn (U : w64 → Option (List GoString)) (lid : w64) (ms : GMap w64 Loc)
    (rm : GMap w64 Bool) : Prop :=
  ms !! lid ≠ none ∨ (U lid ≠ none ∧ rm !! lid = none)

/-- The local member's entry (persistent): `c.localID` holds `lid`, read-only (`SetID` writes it
at bootstrap, before the cluster is shared), and (F12 F-1, 2026-12-10) it is in the cluster
(`localIn`: in the members map `ms`, or a boot member of `U` not in the removed map `rm`). -/
def membership.rcLocalIn (c : Loc) (U : w64 → Option (List GoString)) (ms : GMap w64 Loc)
    (rm : GMap w64 Bool) : IProp GF :=
  iprop(∃ lid : w64, membership.rcLocalIDAddr c ↦□ lid ∗ ⌜membership.localIn U lid ms rm⌝)

instance membership.rcLocalIn_persistent (c : Loc) (U : w64 → Option (List GoString))
    (ms : GMap w64 Loc) (rm : GMap w64 Bool) :
    Persistent (membership.rcLocalIn (GF := GF) c U ms rm) := by
  unfold membership.rcLocalIn; infer_instance

/-- **One of the two shares of the version slot's ghost variable `γcv`** at `b`, whether the cluster's version is set
(#102 item 11, 2026-12-22; until then half of a `ghostVar`, which both holders together moved either way): half of it
while it is not, and once it is, the persistent `true` (`rcVerSh_persistent`). Two shares agree
(`rcVerSh_agree`), and two together move only from `false` to `true` (`rcVerSh_update`): a set version is never
unset. -/
def membership.rcVerSh (γcv : GName) : Bool → IProp GF
  | true => dghostVar γcv DFrac.discard true
  | false => dghostVar γcv (DFrac.own (1 : Qp).half) false

instance membership.rcVerSh_persistent (γcv : GName) : Persistent (membership.rcVerSh (GF := GF) γcv true) := by
  unfold membership.rcVerSh; infer_instance

theorem membership.rcVerSh_agree (γcv : GName) (b b' : Bool) :
    membership.rcVerSh (GF := GF) γcv b ⊢ membership.rcVerSh γcv b' -∗ ⌜b = b'⌝ := by
  iintro H1 H2
  cases b <;> cases b' <;> unfold membership.rcVerSh <;> iapply dghostVar_agree $$ H1 H2

/-- The two shares, moved to `nb`, which is `true` if they were. -/
theorem membership.rcVerSh_update (γcv : GName) (b b' nb : Bool) (h : b = true → nb = true) :
    membership.rcVerSh (GF := GF) γcv b ∗ membership.rcVerSh γcv b' ⊢ |==>
      (membership.rcVerSh (GF := GF) γcv nb ∗ membership.rcVerSh γcv nb : IProp GF) := by
  iintro ⟨H1, H2⟩
  ihave %Hbb := membership.rcVerSh_agree γcv b b' $$ H1 H2
  subst Hbb
  cases b
  · cases nb
    · imodintro; iframe
    · unfold membership.rcVerSh
      imod dghostVar_update_halves true γcv false false $$ H1 H2 with ⟨H1, -⟩
      imod dghostVar_persist γcv _ true $$ H1 with #H1
      imodintro
      isplitr <;> iexact H1
  · obtain rfl := h rfl
    imodintro; iframe

theorem membership.rcVerSh_alloc (b : Bool) :
    ⊢ |==> ∃ γcv : GName, membership.rcVerSh (GF := GF) γcv b ∗ membership.rcVerSh γcv b := by
  imod dghostVar_alloc (GF := GF) false with ⟨%γcv, H⟩
  have h := dghostVar_split (GF := GF) γcv false (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at h
  ihave ⟨H1, H2⟩ := h $$ H
  imod membership.rcVerSh_update γcv false false b (by simp) $$ [H1 H2] with H
  · unfold membership.rcVerSh; iframe
  imodintro
  iexists γcv
  iexact H

/-- **The apply thread's half of the cluster `c`'s `version` field, tied to the tracked buckets `bk`** (#102 item 11,
2026-12-22): if the version is set, the buckets hold one (`apply.clusterVerIn`). Of the buckets of the log applied so
far; a snapshot's are of a longer committed log, which holds the key too, so `Recover` (`UnsafeLoad`) does not load
nil over a set version. The lock holds the field's other half (`rcVerSlot`): a writer of `c.version` takes both. -/
def membership.clusterVerTie (c : Loc) (bk : GMap GoString backend.BktData) : IProp GF :=
  iprop(∃ vp : Loc, membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp ∗ ⌜vp ≠ null → apply.clusterVerIn bk⌝)

theorem membership.clusterVerTie_mono (c : Loc) {bk bk' : GMap GoString backend.BktData}
    (h : apply.clusterVerIn bk → apply.clusterVerIn bk') :
    membership.clusterVerTie (GF := GF) c bk ⊢ membership.clusterVerTie c bk' := by
  unfold membership.clusterVerTie
  iintro ⟨%vp, Hv, %Hk⟩
  iexists vp
  iframe Hv
  ipureintro; exact fun hv => h (Hk hv)

/-- The version field whole, from its two halves. -/
theorem membership.rcVersion_join (c vp vp' : Loc) :
    membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp ∗
      membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp' ⊢
    (⌜vp = vp'⌝ ∗ membership.rcVersionAddr c ↦ vp : IProp GF) := by
  iintro ⟨H1, H2⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ vp vp' $$ H1 H2
  subst Hag
  isplitr
  · ipureintro; rfl
  iapply (typedPointsto_half_split (membership.rcVersionAddr c) vp 1).2
  iframe

theorem membership.rcVersion_halve (c vp : Loc) :
    (membership.rcVersionAddr c ↦ vp : IProp GF) ⊢
      membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp ∗
        membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp :=
  (typedPointsto_half_split (membership.rcVersionAddr c) vp 1).1

/-- **The cluster `c`'s version slot at the ghost name `γcv`** (prove-ps2-bootstage1, 2026-11-23, #34
stage 1, `notes/bootstrap-proof-plan.md` §7.1 I1; AR-8, 2026-12-02, `notes/axiom-review/recover-translated.md`:
until then the whole authority of a monotone counter, which `Recover` could not keep): `c.version` is `vp`
(half of the field, #102 item 11, 2026-12-22: the apply thread holds the other, `clusterVerTie`),
and the slot holds a share of the ghost variable `γcv` (`rcVerSh`), whether the version is known (`b`): either `vp` is nil
and `b = false`, or `b = true` and `vp` points read-only to a version `x` whose rendering parses
(`Version`'s `semver.MustParse(c.version.String())` does not panic), to a version whose `major.minor` is `3.0` or
this server's (`apply.clusterStrOk (semver.render x)`; #102 item 10, 2026-12-22). The
apply thread holds the other share (`membership.rcVerAppAt`, in `clusterBeOn`): the two agree on `b`, so the
apply thread knows whether `Version()` returns nil (`Version`'s spec, with the share), and only a holder
of both moves it, from `false` to `true` only: the writers of `c.version`, under the lock, are `NewCluster`'s literal (nil,
`rcLockInv_boot`), `SetVersion` (a parsed version: `b := true`) and `Recover`/`UnsafeLoad`
(`ClusterVersionFromBackend`: `MustParse` of the stored string, or nil, which over a set version the buckets
exclude, `clusterVerTie`), both run by the apply thread. -/
def membership.rcVerSlot (c : Loc) (γcv : GName) : IProp GF :=
  iprop(∃ (vp : Loc) (b : Bool), membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp ∗
    membership.rcVerSh γcv b ∗
    (⌜vp = null ∧ b = false⌝ ∨ ⌜b = true⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version,
      vp ↦□ x ∗ ⌜apply.clusterStrOk (semver.render x)⌝))

/-- **The cluster `c`'s downgrade slot** (#85 dgver, 2026-12-04, coordinator-E #85 7398828516 Q1;
`notes/specs-only/ledger.md`): `c.downgradeInfo` is `dp`, nil or pointing read-only to a record. Its
writers, all under the lock, store nil or a fresh pointer nothing writes afterwards: `NewCluster`'s
literal (`&version.DowngradeInfo{Enabled: false}`), `UnsafeLoad` from `Recover`
(`DowngradeInfoFromBackend`: nil, or a fresh `&d` filled by `json.Unmarshal`) and `SetDowngradeInfo`
(its argument, `DowngradeInfoSet`'s fresh `&d`). `DowngradeInfo()` reads it. (#102 item 11, 2026-12-22) An
enabled record's target is one the version monitor may take (`version.targetOk`: it parses, and this server accepts
its `major.minor.0`). -/
def membership.rcDgSlot (c : Loc) : IProp GF :=
  iprop(∃ dp : Loc, membership.rcDowngradeInfoAddr c ↦ dp ∗
    (⌜dp = null⌝ ∨ ∃ d : go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo, dp ↦□ d ∗
      ⌜d.Enabled' = true → version.targetOk d.TargetVersion'⌝))

/-- **The members' peer URLs are `U`'s** (T4 of `notes/ttlhttp-plan.md`, 2026-12-05, coordinator-E #89
7438601593; `notes/specs-only/ledger.md`): every member's peer URLs are what `U` gives its id. `U` is fixed
when the cluster's mutex is made (`bootstrappedCluster.Finalize`: the first members' URLs) and nothing
changes it: a static cluster's members keep their peer URLs (`committed_peerURLs`, `AddMember`'s premise;
`Recover`'s B6′; `PromoteMember` and the attribute updates keep them). -/
def membership.memUrlsOk (U : w64 → Option (List GoString)) (mem : GMap w64 apply.MemberM) : Prop :=
  ∀ k mm, mem !! k = some mm → U k = some mm.peerURLs

/-- **The peer URLs of the members `mem`, by id** (T4): the `U` a cluster's mutex is made with, of its
first members (`bootstrappedCluster.Finalize`). -/
def membership.memUrls (mem : GMap w64 apply.MemberM) : w64 → Option (List GoString) :=
  fun k => (mem !! k).map apply.MemberM.peerURLs

theorem membership.memUrlsOk_self (mem : GMap w64 apply.MemberM) :
    membership.memUrlsOk (membership.memUrls mem) mem := by
  intro k mm h
  simp [membership.memUrls, h]

/-- (F12 F-1, 2026-12-10) A member of `mem` is a member of its URL map (`bootstrappedCluster.Finalize.spec`'s
restart premise at `memUrls mem`). -/
theorem membership.memUrls_ne_none (mem : GMap w64 apply.MemberM) (k : w64) (h : (mem !! k).isSome) :
    membership.memUrls mem k ≠ none := by
  unfold membership.memUrls
  cases hm : mem !! k with
  | none => rw [hm] at h; simp at h
  | some mm => simp

/-- The lock invariant's pure part: the members map's size bound, and (T4, 2026-12-05) the URL clause
(`memUrlsOk`). -/
def membership.memSzOk (U : w64 → Option (List GoString)) (ms : GMap w64 Loc)
    (mem : GMap w64 apply.MemberM) : Prop :=
  GMap.size ms ≤ 2 ^ 62 ∧ membership.memUrlsOk U mem

/-- **Every member a voter** (#84 (ii), 2026-12-05): no member of `mem` is a learner. Of the static
cluster's members (`rcLockInv`, `rcStatic`): a new cluster's members are voters (`bootGo.memberOf`),
the committed log's conf changes add voters or promote (`ccApplyOk`), and a recovered image's members
are a committed log's rest model's (`RestConf.memOk`). -/
def membership.allVoters (mem : GMap w64 apply.MemberM) : Prop :=
  ∀ k mm, mem !! k = some mm → mm.isLearner = false

/-- **The learner flag of the member `id`** (#84 (ii), 2026-12-05): `false` when `id` is not a
member, as `IsLocalMemberLearner` answers then (the fork's fix). -/
def membership.learnerOf (mem : GMap w64 apply.MemberM) (id : w64) : Bool :=
  ((mem !! id).map apply.MemberM.isLearner).getD false

/-- Of members all voters, no learner. -/
theorem membership.learnerOf_allVoters (mem : GMap w64 apply.MemberM) (id : w64)
    (h : membership.allVoters mem) : membership.learnerOf mem id = false := by
  unfold membership.learnerOf
  cases hm : mem !! id with
  | none => rfl
  | some mm => simp only [Option.map_some, Option.getD_some]; exact h id mm hm

/-- A voter added to members all voters. -/
theorem membership.allVoters_insert (mem : GMap w64 apply.MemberM) (id : w64) (mm : apply.MemberM)
    (h : membership.allVoters mem) (hmm : mm.isLearner = false) :
    membership.allVoters (GMap.insert id mm mem) := by
  intro k x hk
  by_cases he : id = k
  · subst he; rw [GMap.lookup_insert] at hk; cases hk; exact hmm
  · rw [GMap.lookup_insert_ne _ _ he] at hk; exact h k x hk

/-- Members all voters, one removed. -/
theorem membership.allVoters_delete (mem : GMap w64 apply.MemberM) (id : w64)
    (h : membership.allVoters mem) : membership.allVoters (GMap.delete id mem) := by
  intro k x hk
  by_cases he : id = k
  · subst he; simp at hk
  · rw [GMap.lookup_delete_ne _ he] at hk; exact h k x hk

/-- What `c`'s mutex guards (of it, what `Members`, `IsLocalMemberLearner` and `IsIDRemoved`
read): the members map, its members (since D43 M5b, 2026-10-26, half of the map and of each member,
`memAt`: the apply thread's `clusterMem` holds the other half, which its writers combine with this
one under the lock; owned whole until then), the local member among them or (F12 F-1, 2026-12-10) a boot member
not yet added (`rcLocalIn`: `membership.localKept`); and (D21 M2, 2026-10-19) the removed members' map, empty: a static
cluster booted once removes none (`removed`'s writers, `RemoveMember` and `UnsafeLoad` from
`Recover` -- a restart or an applied snapshot -- are outside the run; `NewClusterFromURLsMap`
makes it empty); and (#34 stage 1, 2026-11-23) the version slot (`rcVerSlot c γcv`); and (#85, 2026-12-04)
the downgrade slot (`rcDgSlot c`); and (T4, 2026-12-05) the members' peer URLs `U`'s (`memSzOk`); and
(#84 (ii), 2026-12-05) every member a voter (`allVoters mem`): `IsLocalMemberLearner` answers `false`. -/
def membership.rcLockInv (c : Loc) (γcv : GName) (U : w64 → Option (List GoString)) : IProp GF :=
  iprop(∃ (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
    membership.memAt c (1 : Qp).half ms mem ∗ ⌜membership.memSzOk U ms mem⌝ ∗ ⌜membership.allVoters mem⌝ ∗
    membership.rcLocalIn c U ms ∅ ∗
    ∃ rp : Loc, membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ (∅ : GMap w64 Bool) ∗
      membership.rcVerSlot c γcv ∗ membership.rcDgSlot c)

/-- **The cluster `c` at the version name `γcv` and the URLs `U`** (persistent): its mutex, guarding
`rcLockInv c γcv U`. -/
def membership.isRaftClusterV (c : Loc) (γcv : GName) (U : w64 → Option (List GoString)) : IProp GF :=
  (∃ γm, sync.isMutex γm (membership.rcMutexAddr c) (membership.rcLockInv c γcv U))

instance membership.isRaftClusterV_persistent (c : Loc) (γcv : GName) (U : w64 → Option (List GoString)) :
    Persistent (membership.isRaftClusterV (GF := GF) c γcv U) := by
  unfold membership.isRaftClusterV; infer_instance

/-- **The apply thread's share of the cluster `c`'s version slot, at the version name `γcv` and the
value `b`** (AR-8, 2026-12-02, `notes/axiom-review/recover-translated.md`): the cluster's lock at `γcv`
(`isRaftClusterV`) and the share of the slot's ghost variable its lock invariant does not hold
(`rcVerSlot` holds the other): the two shares agree on `b` (whether `c.version` is set), and
changing it takes both, so the writers of `c.version` (`SetVersion`, `Recover`, both called by the apply
thread under the lock) hold this. Persistent at `true`. -/
def membership.rcVerAppAt (c : Loc) (γcv : GName) (b : Bool) : IProp GF :=
  iprop((∃ U, membership.isRaftClusterV c γcv U) ∗ membership.rcVerSh γcv b)

instance membership.rcVerAppAt_persistent (c : Loc) (γcv : GName) :
    Persistent (membership.rcVerAppAt (GF := GF) c γcv true) := by
  unfold membership.rcVerAppAt; infer_instance

/-- **The apply thread's share of the cluster `c`'s version slot**, at some version name and value
(`rcVerAppAt`; AR-8): part of `clusterBeOn`, the apply thread's owned part of the cluster. -/
def membership.rcVerApp (c : Loc) : IProp GF :=
  iprop(∃ (γcv : GName) (b : Bool), membership.rcVerAppAt c γcv b)

/-- **What a caller of `Version()` lends** (AR-8): nothing (`none`), or the apply thread's share of
the version slot at `γcv` and `b` (`some (γcv, b)`, `rcVerAppAt`), with which the answer is nil exactly
when `b` is false (`verRet`). -/
def membership.rcVerTok (c : Loc) : Option (GName × Bool) → IProp GF
  | none => iprop(True)
  | some (γcv, b) => membership.rcVerAppAt c γcv b

theorem membership.rcVerTok_some (c : Loc) (γcv : GName) (b : Bool) :
    membership.rcVerTok (GF := GF) c (some (γcv, b)) = membership.rcVerAppAt c γcv b := rfl

/-- **`Version()`'s answer `v` against what its caller lent** (AR-8): with the apply thread's share at
`b`, `v` is nil exactly when `b` is false. -/
def membership.verRet (v : Loc) (h : Option (GName × Bool)) : Prop :=
  ∀ (γcv : GName) (b : Bool), h = some (γcv, b) → (v = null ↔ b = false)

/-- **A cluster with a version keeps one** (persistent; #102 item 11, 2026-12-22): of an answer `v` of `Version()` that is
not nil, what a later call is lent (`rcVerTok`) to answer one again (`verRet`). `getMembersVersions` and
`updateClusterVersionV3` read `Version()` twice and dereference the second answer. -/
def membership.verKept (c v : Loc) : IProp GF :=
  iprop(⌜v = null⌝ ∨ ∃ γcv : GName, □ membership.rcVerTok c (some (γcv, true)))

instance membership.verKept_persistent (c v : Loc) : Persistent (membership.verKept (GF := GF) c v) := by
  unfold membership.verKept; infer_instance

/-- **The cluster `c` with the members' peer URLs `U`** (persistent; T4, 2026-12-05): its mutex, guarding
`rcLockInv c γcv U` at some version name `γcv`. -/
def membership.isRaftClusterU (c : Loc) (U : w64 → Option (List GoString)) : IProp GF :=
  iprop(∃ γcv : GName, membership.isRaftClusterV c γcv U)

instance membership.isRaftClusterU_persistent (c : Loc) (U : w64 → Option (List GoString)) :
    Persistent (membership.isRaftClusterU (GF := GF) c U) := by
  unfold membership.isRaftClusterU; infer_instance

/-- **The cluster `c`** (persistent): its mutex, guarding `rcLockInv c γcv U` at some version name
`γcv` (#34 stage 1: `isRaftClusterV`) and some URLs `U` (T4: `isRaftClusterU`). -/
def membership.isRaftCluster (c : Loc) : IProp GF :=
  iprop(∃ U, membership.isRaftClusterU c U)

instance membership.isRaftCluster_persistent (c : Loc) :
    Persistent (membership.isRaftCluster (GF := GF) c) := by
  unfold membership.isRaftCluster; infer_instance

/-- **The cluster `c`'s local member stays in its members map** (persistent; until 2026-10-18 an
axiomatized predicate, unit P3b): `c` is the cluster whose mutex guards a members map that has an
entry for `c.localID` whenever the mutex is free (`rcLockInv`'s `rcLocalIn`). So
`RaftCluster.IsLocalMemberLearner`, which panics (`c.lg.Panic`) when `c.members` has no entry for
`c.localID`, does not panic. A fact that holds forever by construction: `bootstrap`'s contract
gives the cluster with its local member (a new cluster's members are the boot peers, the local
one among them: `NewClusterFromURLsMap`, `SetID`), and no writer of the map in the verified run
removes it -- the only removal, `applyConfChange`'s `RemoveNode`, is outside the changes the
server takes (`ccApplyOk`, audit B3: an `AddNode` of a member, `AddMember` of it, which keeps the
entry). In general etcd the local member is removed when the server applies its own removal, after
which it stops (`issues/etcd-unary-interceptor-learner-removed.md`: the server's unary
interceptor's `IsMemberExist(MemberID()) && IsLearner()` races with that removal); that run is
outside this model. The same fact as `isRaftCluster c` (`localKept_of_isRaftCluster`), named for
the specs that rely on it (`EtcdServer.IsLearner`'s and the interceptors'). (F12 F-1, 2026-12-10, ledger) At a
restart inside the bootstrap batch the local member is absent until the replay applies its boot entry: the
lock invariant then keeps it a boot member never removed (`localIn`), and the fork's `IsLocalMemberLearner`
answers `false` for it rather than panic (upstream panics: `issues/etcd-unary-interceptor-learner-removed.md`,
second trigger). -/
def membership.localKept (c : Loc) : IProp GF := membership.isRaftCluster c

instance membership.localKept_persistent (c : Loc) :
    Persistent (membership.localKept (GF := GF) c) := by
  unfold membership.localKept; infer_instance

theorem membership.localKept_of_isRaftCluster (c : Loc) :
    membership.isRaftCluster (GF := GF) c ⊢ membership.localKept c := .rfl

/-- The type of the lock invariant's side condition: of the local id, the members map, the members'
values (#84 (ii), 2026-12-05: `rcStatic`'s `allVoters`) and the removed map. -/
abbrev membership.RcSide (GF : BundledGFunctors) :=
  w64 → GMap w64 Loc → GMap w64 apply.MemberM → GMap w64 Bool → IProp GF

/-- **The cluster's lock invariant, generally** (D43 M4, 2026-10-26): `rcLockInv` with the side
condition `RM` of the local id (`c.localID`, read-only: `SetID` writes it at bootstrap), the
members map and the removed map (`rcLockInv` is the static instance, `rcStatic`; the dynamic one
tracks the removed map, `rcDyn`); half of the members (`memAt`, D43 M5b, as `rcLockInv`). -/
def membership.rcLockInvG (c : Loc) (RM : membership.RcSide GF) (γcv : GName)
    (U : w64 → Option (List GoString)) : IProp GF :=
  iprop(∃ (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
    membership.memAt c (1 : Qp).half ms mem ∗ ⌜membership.memSzOk U ms mem⌝ ∗
    ∃ (lid : w64) (rp : Loc) (rm : GMap w64 Bool), membership.rcLocalIDAddr c ↦□ lid ∗
      membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ rm ∗ RM lid ms mem rm ∗ membership.rcVerSlot c γcv ∗
      membership.rcDgSlot c)

/-- **The cluster `c`, generally, with the members' peer URLs `U`** (persistent; T4, 2026-12-05): its
mutex, guarding `rcLockInvG c RM γcv U` at some version name `γcv` (#34 stage 1). -/
def membership.isRaftClusterGU (c : Loc) (RM : membership.RcSide GF) (U : w64 → Option (List GoString)) :
    IProp GF :=
  iprop(∃ γcv : GName, (∃ γm, sync.isMutex γm (membership.rcMutexAddr c) (membership.rcLockInvG c RM γcv U)))

instance membership.isRaftClusterGU_persistent (c : Loc) (RM : membership.RcSide GF)
    (U : w64 → Option (List GoString)) :
    Persistent (membership.isRaftClusterGU (GF := GF) c RM U) := by
  unfold membership.isRaftClusterGU; infer_instance

/-- **The cluster `c`, generally** (persistent): `isRaftClusterGU` at some URLs `U`. -/
def membership.isRaftClusterG (c : Loc) (RM : membership.RcSide GF) : IProp GF :=
  iprop(∃ U, membership.isRaftClusterGU c RM U)

instance membership.isRaftClusterG_persistent (c : Loc) (RM : membership.RcSide GF) :
    Persistent (membership.isRaftClusterG (GF := GF) c RM) := by
  unfold membership.isRaftClusterG; infer_instance

/-- The static side condition at the URL map `U`: the local member in the map or (F12 F-1, 2026-12-10)
a boot member of `U` never removed (`localIn`), the removed map empty, (#84 (ii), 2026-12-05) every
member a voter. -/
def membership.rcStatic (U : w64 → Option (List GoString)) : membership.RcSide GF :=
  fun lid ms mem rm => iprop(⌜membership.localIn U lid ms rm ∧ rm = ∅ ∧ membership.allVoters mem⌝)

/-- The dynamic side condition: the removed map, half of it the apply thread's
(`membership.rcRemovedOwn`), which `RemoveMember` extends. -/
def membership.rcDyn (γ : GName) : membership.RcSide GF :=
  fun _ _ _ rm => dghostVar γ (DFrac.own (1 : Qp).half) rm

/-- The writer's half of the removed map (the apply thread's, in the dynamic instance). -/
def membership.rcRemovedOwn (γ : GName) (rm : GMap w64 Bool) : IProp GF :=
  dghostVar γ (DFrac.own (1 : Qp).half) rm

/-- `rcLockInv` is the static instance. -/
theorem membership.rcLockInv_static (c : Loc) (γcv : GName) (U : w64 → Option (List GoString)) :
    membership.rcLockInv (GF := GF) c γcv U ⊣⊢ membership.rcLockInvG c (membership.rcStatic U) γcv U := by
  unfold membership.rcLockInv membership.rcLockInvG membership.rcStatic membership.rcLocalIn
  constructor
  · iintro ⟨%ms, %mem, Hmems, %Hsz, %Hv, ⟨%lid, #Hlid, %Hin⟩, %rp, Hrf, Hrm, Hver, Hdg⟩
    iexists ms, mem
    iframe Hmems
    isplitr
    · ipureintro; exact Hsz
    iexists lid, rp, ∅
    iframe Hrf Hrm Hlid Hver Hdg
    ipureintro; exact ⟨Hin, rfl, Hv⟩
  · iintro ⟨%ms, %mem, Hmems, %Hsz, %lid, %rp, %rm, #Hlid, Hrf, Hrm, %Hside, Hver, Hdg⟩
    obtain ⟨Hin, Hrm0, Hv⟩ := Hside
    subst Hrm0
    iexists ms, mem
    iframe Hmems
    isplitr
    · ipureintro; exact Hsz
    isplitr
    · ipureintro; exact Hv
    isplitr
    · iexists lid; iframe Hlid; ipureintro; exact Hin
    iexists rp
    iframe

/-- `isRaftCluster` is the static instance. -/
theorem membership.isRaftClusterU_static (c : Loc) (U : w64 → Option (List GoString)) :
    membership.isRaftClusterU (GF := GF) c U ⊣⊢ membership.isRaftClusterGU c (membership.rcStatic U) U := by
  unfold membership.isRaftClusterU membership.isRaftClusterV membership.isRaftClusterGU
  constructor
  · iintro ⟨%γcv, H⟩
    iexists γcv
    rw [(membership.rcLockInv_static c γcv U).to_eq]
    iexact H
  · iintro ⟨%γcv, H⟩
    iexists γcv
    rw [(membership.rcLockInv_static c γcv U).to_eq]
    iexact H

/-- `isRaftCluster` is the static instance (at its URL map `U`, F12 F-1). -/
theorem membership.isRaftCluster_static (c : Loc) :
    membership.isRaftCluster (GF := GF) c ⊣⊢
      ∃ U, membership.isRaftClusterGU c (membership.rcStatic U) U := by
  unfold membership.isRaftCluster
  constructor
  · iintro ⟨%U, H⟩
    iexists U
    rw [← (membership.isRaftClusterU_static c U).to_eq]
    iexact H
  · iintro ⟨%U, H⟩
    iexists U
    rw [(membership.isRaftClusterU_static c U).to_eq]
    iexact H

/-- `isRaftCluster` gives the general form at the static side condition of some URL map (F12 F-1). -/
theorem membership.isRaftCluster_staticG (c : Loc) :
    membership.isRaftCluster (GF := GF) c ⊢ ∃ U, membership.isRaftClusterG c (membership.rcStatic U) := by
  iintro H
  ihave ⟨%U, H⟩ := (membership.isRaftCluster_static c).1 $$ H
  iexists U
  unfold membership.isRaftClusterG
  iexists U
  iexact H

/-- **The version slot at boot** (#34 stage 1, I2): `NewCluster`'s literal leaves `c.version` nil;
a fresh ghost variable at `false` makes the slot, and (AR-8) the apply thread's share of it, with (#102 item 11)
its half of the field. -/
theorem membership.rcVerSlot_boot (c : Loc) :
    membership.rcVersionAddr c ↦ (null : Loc) ⊢ |==> ∃ γcv : GName,
      membership.rcVerSlot (GF := GF) c γcv ∗ membership.rcVerSh γcv false ∗
        membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} (null : Loc) := by
  iintro Hv
  imod membership.rcVerSh_alloc (GF := GF) false with ⟨%γcv, Ha, Ha'⟩
  icases membership.rcVersion_halve c null $$ Hv with ⟨Hv, Hv'⟩
  imodintro
  iexists γcv
  iframe Ha' Hv'
  unfold membership.rcVerSlot
  iexists null, false
  iframe Hv Ha
  ileft
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The downgrade slot of a fresh record** (#85, 2026-12-04), whose target the version monitor may take if it is
enabled: `NewCluster`'s literal `&DowngradeInfo{Enabled: false}`, made read-only. -/
theorem membership.rcDgSlot_fresh (c dp : Loc)
    (d : go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo)
    (hd : d.Enabled' = true → version.targetOk d.TargetVersion') :
    membership.rcDowngradeInfoAddr c ↦ dp ∗ dp ↦ d ⊢ |==> membership.rcDgSlot (GF := GF) c := by
  iintro ⟨Hf, Hd⟩
  ipersist Hd
  imodintro
  unfold membership.rcDgSlot
  iexists dp
  iframe Hf
  iright
  iexists d
  iframe Hd
  ipureintro; exact hd

/-- **The downgrade slot when nil** (#85): `Recover` of an image with no downgrade key. -/
theorem membership.rcDgSlot_null (c : Loc) :
    membership.rcDowngradeInfoAddr c ↦ (null : Loc) ⊢ membership.rcDgSlot (GF := GF) c := by
  iintro Hf
  unfold membership.rcDgSlot
  iexists null
  iframe Hf
  ileft
  ipureintro; rfl

/-- **The lock invariant at boot** (#34 stage 1, `notes/bootstrap-proof-plan.md` §7.1 I2): the
other fields as before, and `c.version` nil; (AR-8) with the apply thread's share of the version
slot's ghost variable, at `false`, and its half of the field; (#85) and the downgrade slot; (#84 (ii), 2026-12-05) of members
all voters (`bootGo.memberOf`'s). -/
theorem membership.rcLockInv_boot (c : Loc) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM)
    (U : w64 → Option (List GoString)) (rp : Loc) (hsz : membership.memSzOk U ms mem)
    (hv : membership.allVoters mem) :
    membership.memAt (GF := GF) c (1 : Qp).half ms mem ∗ membership.rcLocalIn c U ms ∅ ∗
      membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ (∅ : GMap w64 Bool) ∗
      membership.rcVersionAddr c ↦ (null : Loc) ∗ membership.rcDgSlot c ⊢
    |==> ∃ γcv : GName, membership.rcLockInv c γcv U ∗ membership.rcVerSh γcv false ∗
      membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} (null : Loc) := by
  iintro ⟨Hmem, #Hloc, Hrf, Hrm, Hv, Hdg⟩
  imod membership.rcVerSlot_boot c $$ Hv with ⟨%γcv, Hslot, Ha, Hv⟩
  imodintro
  iexists γcv
  iframe Ha Hv
  unfold membership.rcLockInv
  iexists ms, mem
  iframe Hmem Hloc
  isplitr
  · ipureintro; exact hsz
  isplitr
  · ipureintro; exact hv
  iexists rp
  iframe

/-- The URL clause after an insert at `k` of a member whose URLs are `U`'s at `k`. -/
theorem membership.memUrlsOk_insert {U : w64 → Option (List GoString)} {mem : GMap w64 apply.MemberM}
    {k : w64} {mm : apply.MemberM} (h : membership.memUrlsOk U mem) (hk : U k = some mm.peerURLs) :
    membership.memUrlsOk U (GMap.insert k mm mem) := by
  intro j mj hj
  by_cases hjk : k = j
  · subst hjk
    rw [GMap.lookup_insert] at hj
    cases hj
    exact hk
  · rw [GMap.lookup_insert_ne _ _ hjk] at hj
    exact h j mj hj

/-- The URL clause after an insert at `k` of a member with the URLs of the member already at `k`
(`AddMember` of a boot member: T4). -/
theorem membership.memUrlsOk_insert_same {U : w64 → Option (List GoString)}
    {mem : GMap w64 apply.MemberM} {k : w64} {mm : apply.MemberM} (h : membership.memUrlsOk U mem)
    (hk : (mem !! k).map apply.MemberM.peerURLs = some mm.peerURLs) :
    membership.memUrlsOk U (GMap.insert k mm mem) := by
  apply membership.memUrlsOk_insert h
  cases hm : mem !! k with
  | none => rw [hm] at hk; simp at hk
  | some mo =>
    rw [hm] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    rw [h k mo hm, hk]

/-- The URL clause after a delete. -/
theorem membership.memUrlsOk_delete {U : w64 → Option (List GoString)} {mem : GMap w64 apply.MemberM}
    (k : w64) (h : membership.memUrlsOk U mem) : membership.memUrlsOk U (GMap.delete k mem) := by
  intro j mj hj
  by_cases hjk : k = j
  · subst hjk
    simp at hj
  · rw [GMap.lookup_delete_ne _ hjk] at hj
    exact h j mj hj

/-- The URL clause carried to members with the same peer URLs by id (`Recover`'s B6′). -/
theorem membership.memUrlsOk_of_map {U : w64 → Option (List GoString)}
    {mem mem' : GMap w64 apply.MemberM} (h : membership.memUrlsOk U mem)
    (hp : ∀ k, (mem' !! k).map apply.MemberM.peerURLs = (mem !! k).map apply.MemberM.peerURLs) :
    membership.memUrlsOk U mem' := by
  intro k mm hk
  have := hp k
  rw [hk] at this
  cases hm : mem !! k with
  | none => rw [hm] at this; simp at this
  | some mo =>
    rw [hm] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [h k mo hm, this]

end defs


section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A member's `ID` field, borrowed. -/
theorem membership.memberIs_id_acc (m : Loc) (id : w64) :
    membership.memberIs (GF := GF) m id ⊢
      membership.mIDAddr m ↦ id ∗ (membership.mIDAddr m ↦ id -∗ membership.memberIs m id) := by
  unfold membership.memberIs
  iintro ⟨%Hnn, %pu, %cu, %il, %nm, %pus, %cus, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  iframe Hid
  iintro Hid
  isplitr
  · ipureintro; exact Hnn
  iexists pu, cu, il, nm, pus, cus
  iframe

/-- One member of a list of (pointer, id) members, borrowed. -/
theorem membership.membersL_acc (l : List (Loc × w64)) (k : Nat) (x : Loc × w64)
    (h : l[k]? = some x) :
    ([∗list] p ∈ l, membership.memberIs (GF := GF) p.1 p.2) ⊢
      membership.memberIs x.1 x.2 ∗
        (membership.memberIs x.1 x.2 -∗ [∗list] p ∈ l, membership.memberIs p.1 p.2) := by
  have hs : l.set k x = l := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_set]
    split
    · rename_i hn; subst hn; rw [h]; simp [(List.getElem?_eq_some_iff.1 h).1]
    · rfl
  refine (BigSepL.bigSepL_lookup_acc (PROP := IProp GF)
    (Φ := fun (_ : Nat) (y : Loc × w64) => membership.memberIs (GF := GF) y.1 y.2) h).1.trans ?_
  iintro ⟨H, Hw⟩
  iframe H
  iintro H
  ihave Hr := Hw $$ %x H
  rw [hs]
  iexact Hr

/-- The (pointer, id) members, as owned members. -/
theorem membership.membersL_own (l : List (Loc × w64))
    (hn : ∀ p ∈ l, membership.mRaftAttrAddr p.1 ≠ null ∧ membership.mAttrAddr p.1 ≠ null) :
    ([∗list] p ∈ l, membership.memberIs (GF := GF) p.1 p.2) ⊢
      [∗list] m ∈ l.map Prod.fst, membership.ownMember m := by
  induction l with
  | nil =>
    iintro -
    simp only [List.map_nil]
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons x l ih =>
    iintro Hl
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hx, Hl⟩
    simp only [List.map_cons]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hx]
    · iunfold membership.ownMember; iexists x.2; iframe Hx; ipureintro; exact hn x (by simp)
    · iapply (ih (fun p hp => hn p (by simp [hp]))) $$ Hl

/-- A member at `q1 + q2` is two parts. -/
theorem membership.memberAt_split (m : Loc) (q1 q2 : Qp) (mm : apply.MemberM) :
    membership.memberAt (GF := GF) m (q1 + q2) mm ⊣⊢
      membership.memberAt m q1 mm ∗ membership.memberAt m q2 mm := by
  unfold membership.memberAt
  have hpt := fun {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) =>
    typedPointsto_frac_add (GF := GF) l v q1 q2
  have hsl := fun {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (sl : GoSlice) (vs : List V) =>
    (ownSlice_fractional (GF := GF) sl vs).fractional q1 q2
  refine ⟨?_, ?_⟩
  · iintro ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, #Hcus, %Hpn⟩
    icases (hpt _ _).1 $$ Hid with ⟨Hid1, Hid2⟩
    icases (hpt _ _).1 $$ Hpu with ⟨Hpu1, Hpu2⟩
    icases (hpt _ _).1 $$ Hil with ⟨Hil1, Hil2⟩
    icases (hpt _ _).1 $$ Hnm with ⟨Hnm1, Hnm2⟩
    icases (hpt _ _).1 $$ Hcu with ⟨Hcu1, Hcu2⟩
    icases (hsl _ _).1 $$ Hpus with ⟨Hpus1, Hpus2⟩
    isplitl [Hid1 Hpu1 Hil1 Hnm1 Hcu1 Hpus1]
    · isplitr; (ipureintro; exact Hnn)
      iexists pu, cu; iframe; iframe Hcus; try (ipureintro; exact Hpn)
    · isplitr; (ipureintro; exact Hnn)
      iexists pu, cu; iframe; iframe Hcus; try (ipureintro; exact Hpn)
  · iintro ⟨⟨%Hnn, %pu, %cu, Hid1, Hpu1, Hil1, Hnm1, Hcu1, Hpus1, #Hcus1, %Hpn⟩,
      ⟨-, %pu', %cu', Hid2, Hpu2, Hil2, Hnm2, Hcu2, Hpus2, -, -⟩⟩
    ihave %Hpu := typedPointsto_agree_wand _ _ _ _ _ $$ Hpu1 Hpu2
    ihave %Hcu := typedPointsto_agree_wand _ _ _ _ _ $$ Hcu1 Hcu2
    subst Hpu Hcu
    isplitr; (ipureintro; exact Hnn)
    iexists pu, cu
    isplitl [Hid1 Hid2]; (iapply (hpt _ _).2; iframe)
    isplitl [Hpu1 Hpu2]; (iapply (hpt _ _).2; iframe)
    isplitl [Hil1 Hil2]; (iapply (hpt _ _).2; iframe)
    isplitl [Hnm1 Hnm2]; (iapply (hpt _ _).2; iframe)
    isplitl [Hcu1 Hcu2]; (iapply (hpt _ _).2; iframe)
    isplitl [Hpus1 Hpus2]; (iapply (hsl _ _).2; iframe)
    iframe Hcus1; try (ipureintro; exact Hpn)

/-- Two parts of a member agree on its value. -/
theorem membership.memberAt_agree (m : Loc) (q1 q2 : Qp) (mm1 mm2 : apply.MemberM) :
    membership.memberAt (GF := GF) m q1 mm1 ∗ membership.memberAt m q2 mm2 ⊢ ⌜mm1 = mm2⌝ := by
  unfold membership.memberAt
  iintro ⟨⟨-, %pu, %cu, Hid1, Hpu1, Hil1, Hnm1, Hcu1, Hpus1, Hcus1, %Hpn1⟩,
    ⟨-, %pu', %cu', Hid2, Hpu2, Hil2, Hnm2, Hcu2, Hpus2, Hcus2, %Hpn2⟩⟩
  ihave %Hpu := typedPointsto_agree_wand _ _ _ _ _ $$ Hpu1 Hpu2
  ihave %Hcu := typedPointsto_agree_wand _ _ _ _ _ $$ Hcu1 Hcu2
  subst Hpu Hcu
  ihave %Hid := typedPointsto_agree_wand _ _ _ _ _ $$ Hid1 Hid2
  ihave %Hil := typedPointsto_agree_wand _ _ _ _ _ $$ Hil1 Hil2
  ihave %Hnm := typedPointsto_agree_wand _ _ _ _ _ $$ Hnm1 Hnm2
  ihave %Hpus := ownSlice_agree _ _ _ _ _ $$ Hpus1 Hpus2
  ihave %Hcus := ownSlice_agree _ _ _ _ _ $$ Hcus1 Hcus2
  ipureintro
  have Hpn : mm1.peerNil = mm2.peerNil := Bool.eq_iff_iff.mpr (Hpn1.1.trans Hpn2.1.symm)
  cases mm1; cases mm2
  simp_all

/-- **A member's client URLs made read-only** (an update; the cluster-rows stage): a member whose
fields and URL slices are owned at `q` (`memberAt`'s form until 2026-11-02, as `applyConfChange`
assembles the unmarshalled member) is a member at `q`. -/
theorem membership.memberAt_of_owned (m : Loc) (q : Qp) (mm : apply.MemberM) (pu cu : GoSlice)
    (hnn : m ≠ null) (hpn : mm.peerNil = true ↔ pu = slice.nil)
    (hra : membership.mRaftAttrAddr m ≠ null) (hat : membership.mAttrAddr m ≠ null) :
    membership.mIDAddr m ↦{DFrac.own q} mm.id ∗ membership.mPeerURLsAddr m ↦{DFrac.own q} pu ∗
      membership.mIsLearnerAddr m ↦{DFrac.own q} mm.isLearner ∗
      membership.mNameAddr m ↦{DFrac.own q} mm.name ∗
      membership.mClientURLsAddr m ↦{DFrac.own q} cu ∗ pu ↦*{DFrac.own q} mm.peerURLs ∗
      cu ↦*{DFrac.own q} mm.clientURLs ⊢
    |==> membership.memberAt (GF := GF) m q mm := by
  unfold membership.memberAt
  iintro ⟨Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  imod ownSlice_persist $$ Hcus with #Hcus
  imodintro
  isplitr; (ipureintro; exact hnn)
  iexists pu, cu
  iframe
  first
  | (isplitl; iexact Hcus; ipureintro; exact ⟨hpn, hra, hat⟩)
  | iexact Hcus

/-- The members map at `q1 + q2` is two parts. -/
theorem membership.memAt_split (c : Loc) (q1 q2 : Qp) (ms : GMap w64 Loc)
    (mem : GMap w64 apply.MemberM) :
    membership.memAt (GF := GF) c (q1 + q2) ms mem ⊣⊢
      membership.memAt c q1 ms mem ∗ membership.memAt c q2 ms mem := by
  unfold membership.memAt
  have hmf := (ownMap_fractional (GF := GF) (V := Loc) (K := w64))
  refine ⟨?_, ?_⟩
  · iintro ⟨%mp, Hf, Hm, %Hdom, Hms⟩
    icases (typedPointsto_frac_add (GF := GF) _ _ q1 q2).1 $$ Hf with ⟨Hf1, Hf2⟩
    icases ((hmf mp ms).fractional q1 q2).1 $$ Hm with ⟨Hm1, Hm2⟩
    ihave Hms' := BigSepM.bigSepM_mono (Ψ := fun k m => iprop(
        membership.memberAt (GF := GF) m q1 ((mem !! k).getD default) ∗
        membership.memberAt m q2 ((mem !! k).getD default)))
      (fun _ => (membership.memberAt_split _ q1 q2 _).1) $$ Hms
    icases (BiEntails.of_eq BigSepM.bigSepM_sep_eq).1 $$ Hms' with ⟨Hms1, Hms2⟩
    isplitl [Hf1 Hm1 Hms1]
    · iexists mp; iframe; ipureintro; exact Hdom
    · iexists mp; iframe; ipureintro; exact Hdom
  · iintro ⟨⟨%mp, Hf1, Hm1, %Hdom, Hms1⟩, ⟨%mp', Hf2, Hm2, -, Hms2⟩⟩
    ihave %Hmp := typedPointsto_agree_wand _ _ _ _ _ $$ Hf1 Hf2
    subst Hmp
    iexists mp
    isplitl [Hf1 Hf2]; (iapply (typedPointsto_frac_add (GF := GF) _ _ q1 q2).2; iframe)
    isplitl [Hm1 Hm2]; (iapply ((hmf mp ms).fractional q1 q2).2; iframe)
    isplitr; (ipureintro; exact Hdom)
    ihave Hms := (BiEntails.of_eq (BigSepM.bigSepM_sep_eq
        (Φ := fun k m => membership.memberAt (GF := GF) m q1 ((mem !! k).getD default))
        (Ψ := fun k m => membership.memberAt (GF := GF) m q2 ((mem !! k).getD default))
        (m := ms))).2 $$ [Hms1 Hms2]
    · iframe
    iapply BigSepM.bigSepM_mono (fun _ => (membership.memberAt_split _ q1 q2 _).2) $$ Hms

/-- Two parts of the members map agree on the members and their values. -/
theorem membership.memAt_agree (c : Loc) (q1 q2 : Qp) (ms ms' : GMap w64 Loc)
    (mem mem' : GMap w64 apply.MemberM) :
    membership.memAt (GF := GF) c q1 ms mem ∗ membership.memAt c q2 ms' mem' ⊢
      ⌜ms = ms' ∧ mem = mem'⌝ := by
  unfold membership.memAt
  iintro ⟨⟨%mp, Hf1, Hm1, %Hdom, Hms1⟩, ⟨%mp', Hf2, Hm2, %Hdom', Hms2⟩⟩
  ihave %Hmp := typedPointsto_agree_wand _ _ _ _ _ $$ Hf1 Hf2
  subst Hmp
  ihave %Hms := ownMap_agree mp _ _ ms ms' $$ [Hm1 Hm2]
  · iframe
  subst Hms
  ihave Hb := (BiEntails.of_eq (BigSepM.bigSepM_sep_eq
      (Φ := fun k m => membership.memberAt (GF := GF) m q1 ((mem !! k).getD default))
      (Ψ := fun k m => membership.memberAt (GF := GF) m q2 ((mem' !! k).getD default))
      (m := ms))).2 $$ [Hms1 Hms2]
  · iframe
  ihave %Hall := (BigSepM.bigSepM_mono (Ψ := fun k _ =>
      iprop(⌜(mem !! k).getD default = (mem' !! k).getD default⌝ : IProp GF))
    (fun _ => membership.memberAt_agree _ _ _ _ _)).trans BigSepM.bigSepM_pure_intro $$ Hb
  ipureintro
  refine ⟨rfl, GMap.ext fun k => ?_⟩
  have hd := Hdom.1 k
  have hd' := Hdom'.1 k
  cases hk : ms !! k with
  | none =>
    rw [hk] at hd hd'
    cases h1 : mem.lookup k <;> cases h2 : mem'.lookup k <;> simp_all [GMap.lookup]
  | some m =>
    have := Hall k m hk
    rw [hk] at hd hd'
    cases h1 : mem.lookup k <;> cases h2 : mem'.lookup k <;> simp_all [GMap.lookup]

/-- A member's `IsLearner` field at `q`, borrowed. -/
theorem membership.memberAt_isLearner_acc (m : Loc) (q : Qp) (mm : apply.MemberM) :
    membership.memberAt (GF := GF) m q mm ⊢
      membership.mIsLearnerAddr m ↦{DFrac.own q} mm.isLearner ∗
      (membership.mIsLearnerAddr m ↦{DFrac.own q} mm.isLearner -∗ membership.memberAt m q mm) := by
  unfold membership.memberAt
  iintro ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus, %Hpn⟩
  iframe Hil
  iintro Hil
  isplitr; (ipureintro; exact Hnn)
  iexists pu, cu; iframe; try (ipureintro; exact Hpn)

/-- The members map's half, opened: its map and members, and the way back. -/
theorem membership.memAt_open (c : Loc) (q : Qp) (ms : GMap w64 Loc)
    (mem : GMap w64 apply.MemberM) :
    membership.memAt (GF := GF) c q ms mem ⊢ ∃ mp : Loc,
      membership.rcMembersAddr c ↦{DFrac.own q} mp ∗ mp ↦${DFrac.own q} ms ∗
      ([∗map] k ↦ m ∈ ms, membership.memberAt m q ((mem !! k).getD default)) ∗
      (membership.rcMembersAddr c ↦{DFrac.own q} mp -∗ mp ↦${DFrac.own q} ms -∗
        ([∗map] k ↦ m ∈ ms, membership.memberAt m q ((mem !! k).getD default)) -∗
        membership.memAt c q ms mem) := by
  unfold membership.memAt
  iintro ⟨%mp, Hf, Hm, %Hdom, Hms⟩
  iexists mp
  iframe Hf Hm Hms
  iintro Hf Hm Hms
  iexists mp; iframe; ipureintro; exact Hdom

/-- The members map's two maps have the same keys (`memDom`). -/
theorem membership.memAt_dom (c : Loc) (q : Qp) (ms : GMap w64 Loc)
    (mem : GMap w64 apply.MemberM) :
    membership.memAt (GF := GF) c q ms mem ⊢ ⌜membership.memDom ms mem⌝ ∗ membership.memAt c q ms mem := by
  unfold membership.memAt
  iintro ⟨%mp, Hf, Hm, %Hdom, Hms⟩
  isplitr
  · ipureintro; exact Hdom
  iexists mp; iframe; ipureintro; exact Hdom

/-- The lock's half and the apply thread's half of the members map make the whole map. -/
theorem membership.memAt_join (c : Loc) (ms ms' : GMap w64 Loc)
    (mem mem' : GMap w64 apply.MemberM) :
    membership.memAt (GF := GF) c (1 : Qp).half ms mem ∗ membership.memAt c (1 : Qp).half ms' mem' ⊢
      ⌜ms' = ms ∧ mem' = mem⌝ ∗ membership.memAt c 1 ms mem := by
  iintro ⟨H1, H2⟩
  ihave %Hag := membership.memAt_agree c _ _ ms ms' mem mem' $$ [H1 H2]
  · iframe
  obtain ⟨rfl, rfl⟩ := Hag
  isplitr; (ipureintro; exact ⟨rfl, rfl⟩)
  have h := (membership.memAt_split (GF := GF) c (1 : Qp).half (1 : Qp).half ms mem).2
  rw [Qp.half_add_half] at h
  iapply h; iframe

/-- The whole members map in two halves. -/
theorem membership.memAt_halve (c : Loc) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) :
    membership.memAt (GF := GF) c 1 ms mem ⊢
      membership.memAt c (1 : Qp).half ms mem ∗ membership.memAt c (1 : Qp).half ms mem := by
  have h := (membership.memAt_split (GF := GF) c (1 : Qp).half (1 : Qp).half ms mem).1
  rw [Qp.half_add_half] at h
  exact h

/-- The members of a map with `id` deleted (from both the map and the values). -/
theorem membership.memMembers_delete (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM)
    (id : w64) (m : Loc) (h : ms !! id = some m) :
    ([∗map] k ↦ x ∈ ms, membership.memberAt (GF := GF) x q ((mem !! k).getD default)) ⊢
      membership.memberAt m q ((mem !! id).getD default) ∗
      [∗map] k ↦ x ∈ GMap.delete id ms,
        membership.memberAt x q (((GMap.delete id mem) !! k).getD default) := by
  iintro H
  icases (BigSepM.bigSepM_delete (Φ := fun k x => membership.memberAt (GF := GF) x q
    ((mem !! k).getD default)) h).1 $$ H with ⟨Hm, H⟩
  iframe Hm
  iapply BigSepM.bigSepM_mono (fun {k _} hk => by
    have hne : id ≠ k := fun he => by
      rw [Iris.Std.LawfulPartialMap.get?_delete_eq he] at hk; cases hk
    rw [GMap.lookup_delete_ne _ hne]) $$ H

/-- The keys of the two maps, with `id` deleted from both. -/
theorem membership.memDom_delete (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (id : w64)
    (h : membership.memDom ms mem) :
    membership.memDom (GMap.delete id ms) (GMap.delete id mem) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : id = k
    · subst hk; simp
    · rw [GMap.lookup_delete_ne _ hk, GMap.lookup_delete_ne _ hk]; exact h.1 k
  · rw [GMap.map_size_delete, GMap.map_size_delete, h.1 id, h.2]

/-- The keys of the two maps, with `id` inserted into both. -/
theorem membership.memDom_insert (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (id : w64)
    (m : Loc) (mm : apply.MemberM) (h : membership.memDom ms mem) :
    membership.memDom (GMap.insert id m ms) (GMap.insert id mm mem) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : id = k
    · subst hk; simp [GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ hk, GMap.lookup_insert_ne _ _ hk]; exact h.1 k
  · rw [GMap.map_size_insert, GMap.map_size_insert, h.1 id, h.2]

/-- The members of a map with the member `m` of value `mm` put at `id` (in the map and the values),
replacing the old member there (dropped). -/
theorem membership.memMembers_insert (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM)
    (id : w64) (m : Loc) (mm : apply.MemberM) :
    ([∗map] k ↦ x ∈ ms, membership.memberAt (GF := GF) x q ((mem !! k).getD default)) ∗
      membership.memberAt m q mm ⊢
      [∗map] k ↦ x ∈ GMap.insert id m ms,
        membership.memberAt x q (((GMap.insert id mm mem) !! k).getD default) := by
  iintro ⟨H, Hm⟩
  ihave H' : iprop([∗map] k ↦ x ∈ GMap.delete id ms,
      membership.memberAt (GF := GF) x q (((GMap.insert id mm mem) !! k).getD default)) $$ [H]
  · cases h : ms !! id with
    | none =>
      rw [GMap.delete_notin _ _ h]
      iapply BigSepM.bigSepM_mono (fun {k _} hk => by
        have hne : id ≠ k := fun he => by
          subst he
          have : (Iris.Std.get? ms id) = ms !! id := rfl
          rw [this, h] at hk; cases hk
        rw [GMap.lookup_insert_ne _ _ hne]) $$ H
    | some m0 =>
      icases membership.memMembers_delete q ms mem id m0 h $$ H with ⟨-, H⟩
      iapply BigSepM.bigSepM_mono (fun {k _} hk => by
        have hne : id ≠ k := fun he => by
          subst he
          have : (Iris.Std.get? (GMap.delete id ms) id) = (GMap.delete id ms) !! id := rfl
          rw [this, GMap.lookup_delete] at hk; cases hk
        rw [GMap.lookup_insert_ne _ _ hne, GMap.lookup_delete_ne _ hne]) $$ H
  iapply (BigSepM.bigSepM_insert_delete (Φ := fun k x => membership.memberAt (GF := GF) x q
    (((GMap.insert id mm mem) !! k).getD default)) (m := ms) (i := id) (x := m)).2
  iframe H'
  rw [GMap.lookup_insert]
  simp only [Option.getD_some]
  iexact Hm

/-- `clusterMemIn` is `clusterMem` (forgetting the location). -/
theorem membership.clusterMemIn_mem (c : Loc) (mem : GMap w64 apply.MemberM) (id : w64) (m : Loc) :
    membership.clusterMemIn (GF := GF) c mem id m ⊢ membership.clusterMem c mem := by
  unfold membership.clusterMemIn membership.clusterMem
  iintro ⟨%ms, H, -⟩
  iexists ms
  iexact H

/-- The member `id` of `clusterMemIn`, borrowed at half. -/
theorem membership.clusterMemIn_acc (c : Loc) (mem : GMap w64 apply.MemberM) (id : w64) (m : Loc) :
    membership.clusterMemIn (GF := GF) c mem id m ⊢
      membership.memberAt m (1 : Qp).half ((mem !! id).getD default) ∗
      (membership.memberAt m (1 : Qp).half ((mem !! id).getD default) -∗
        membership.clusterMemIn c mem id m) := by
  unfold membership.clusterMemIn
  iintro ⟨%ms, H, %Hl⟩
  icases membership.memAt_open c _ ms mem $$ H with ⟨%mp, Hf, Hm, Hms, Hback⟩
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun k m' =>
      membership.memberAt (GF := GF) m' (1 : Qp).half ((mem !! k).getD default)) Hl).1 $$ Hms
    with ⟨Hmm, Hms⟩
  iframe Hmm
  iintro Hmm
  iexists ms
  isplitl
  · iapply Hback $$ Hf Hm
    iapply Hms $$ Hmm
  ipureintro; exact Hl

end lemmas

end EtcdGrove
end Perennial
