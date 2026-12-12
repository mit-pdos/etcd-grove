/-
**The membership buckets of a committed log's image are good for the server's cluster** (D22, J7,
2026-10-26; `notes/snapshot-sj-plan.md`, J0 decision 9): a fact about the Go code and the
deployment, not a Go function's triple; why it is true of the Go code below. An axiom at the trust
boundary until 2026-12-05 (crk-noax); now the theorem `membership.clusterImageOk_restModel_holds`
(`Proof/.../etcdserver/ClusterImageRest.lean`), proved from the rest model, once the statement took
`srvRaftLogInv γ` (ledger 2026-12-05, coordinator-E #50 7426861090: without it nothing tied
`γ.raft.boot` to the committed log, and the statement was false for boot logs with shared peer URLs or
duplicate ids). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The rest model's membership buckets at a committed log are an image of its members**
(`membership.clusterImageOk`, what `RaftCluster.Recover`'s axiom takes): for the server's
raft names `γ` from the fresh cluster's start (`γ.pre = []`, the start's consistent index
`c0 = 0`), the cluster `c` whose in-memory members are the rest model's at a log `L`
(`clusterMem`, which only the server's apply thread holds, at its applied log: `bootOk`'s
`memBoot`, then the cluster's contracts as the model says), and a committed log `L'` (`srvRLogLb`)
extending `L`, at least as long as the boot log, whose conf changes are all ones the server's
`applyConfChange` takes (`ccLogOk` at raft's configuration, the KV invariant's workload fact:
promotions admitted past the boot log; route B), those within the boot log's length the boot
policy's (`srvClusterOk`'s boot fact): the
model's buckets and members at `L'` satisfy `memBucketsOk` (`clusterMem` given back). (B1, 2026-12-04,
coordinator-E #50 7402647883, `notes/axiom-review/membuckets-def.md`: `memBucketsOk` is now defined, a
predicate of the buckets alone; until then an opaque of `c` whose docstring also claimed the local member
and the static cluster's members, which the second bullet below argued. The post now claims less: the
first, fourth and fifth bullets' facts. The second bullet's argument stays as the reason the in-memory
members' ids and peer URLs are the image's, which `Recover.spec` now takes as its premise B6′, proved at
`applySnapshot` from the model, `committed_peerURLs_eq`.) The
members premise is at any map `mem` with the model's ids at `L` (2026-11-06), not only the model's.

Why it is true of the Go code (etcd: `schema/membership.go`, `api/membership/cluster.go`,
`version/downgrade.go`) and the deployment (a fresh static cluster, every member running the same
binary, `bootOk`). Pin: etcd `673da07c8`; every line number below is at it (but the route-B
bullet's, at `6b942d23f`) (rechecked 2026-11-07:
`cluster.go:256-260` and `:265-302`, `schema/membership.go:83-120`, `server.go:1160-1171`,
`bootstrap.go:522`, `downgrade.go:42-55`). The first, second and fourth bullets were first checked at
`bc9c3868c` (2026-10-26); between the two, `schema/membership.go` and `version/downgrade.go` are
unchanged, and `cluster.go` changes only in `IsLocalMemberLearner`, which no bullet cites:

* *The buckets decode, to the model's members.* The rest model is what every member's apply
  thread writes (`InvRest.lean`): `members` holds, under `schema.BackendMemberKey(id)`, the JSON
  `MustSaveMemberToBackend` writes (`json.Marshal` of the `*Member`, `memberEnc`), which
  `MustReadMembersFromBackend` (`mustParseMemberIDFromBytes`, `json.Unmarshal`) decodes back to the
  record the model keeps in `mem` (`restUpdateAttrs` and `ccRest` change both together) (UTF-8:
  `json.Marshal` replaces invalid UTF-8, but the records are valid UTF-8: the attributes are
  decoded protobuf strings, which protobuf-go v2 validates, and the boot members decoded JSON,
  which `json.Unmarshal` normalizes: `TestBks2MemberEncUTF8`, `TestBks2AttrsValidUTF8`.); the boot
  log's members, which `memBoot` puts in `mem` before any is saved, are saved when the boot log's
  conf changes are applied (each an `AddNode` of a boot member, above `c0 = 0` so `v3`, valid:
  `ValidateConfigurationChange` finds no member with its id or peer URLs yet, the boot members
  being distinct with their own URLs), which `L'` includes (it is committed, so it extends raft's
  boot log, and it is at least as long). `members_removed` stays empty (no `RemoveNode`:
  `ccLogOk`); `cluster` holds only the version `SetVersion` saves (`semver`'s `String()` of a
  parsed version, `semverNorm`, which `semver.MustParse` reads back) and no downgrade record
  (`DowngradeInfoSet` is not in the workload: `clusterVerLogOk`, the premise).
* *The members are the static cluster's, the local member among them, none removed.* The later
  conf changes of `L'` are `AddNode`s of members of raft's configuration, the boot peers
  (`ccLogOk`), which `ValidateConfigurationChange` rejects (`ErrIDExists`: `ccValidOn` false), so
  `members` keeps exactly the boot members, with their boot peer URLs (`ClusterMemberAttrSet`
  changes only the name and client URLs); `c`'s local member (`isRaftCluster c`: `c.localID` in
  `c.members`, whose records are `clusterMem`'s, the model's at `L`, the boot members) is one.
* *Only the ids of `c`'s in-memory members matter* (2026-11-06; the members premise taken at any
  `m` with the model's keys, for the restart's WAL replay, whose in-memory attributes can be a
  mix that no prefix's model has; etcd at `673da07c8`). `Recover` never reads the members it replaces: `UnsafeLoad`
  (`cluster.go:256-260`) assigns `c.members` and `c.removed` from `MustReadMembersFromBackend`
  (`schema/membership.go:83-120`), which reads only the buckets. Everything after it in `Recover`
  (`cluster.go:265-302`: the metric, `MustDetectDowngrade` on the loaded version, the learner
  metric of the local member, the logs) and in its callers (`applySnapshot`'s `AddPeer` over
  `Members()`, `server.go:1160-1171`; `Finalize`'s `ValidateMaxLearnerConfig`,
  `bootstrap.go:522`) reads the loaded members. `c`'s current members enter only to place
  `c.localID` among the boot ids (`isRaftCluster`'s `rcLocalIn`, the halves of `memAt`
  agreeing; since F12 F-1, 2026-12-10, `rcLocalIn` may instead place it in the lock's URL map only). The ids of `restModel c0 boot L`'s members are the boot log's for every `L`
  (`memBoot`; `restUpdateAttrs` adds no key; the conf changes are rejected).
  (Reviewed with the `axiom` skill: `notes/axiom-review/clusterimage-ids.md`, survives.)
* *The cluster version passes `MustDetectDowngrade`.* `Recover` panics only if the version in
  `cluster` is above the server's own `major.minor.0` (`downgrade.go:42-55`). Every `ClusterVersionSet`
  of `L'` is `semverValid` and `semverAtMostServer`, and none is a `DowngradeInfoSet`
  (`clusterVerLogOk`, the premise; the only proposer of either is a member's
  `monitorClusterVersions`, `updateClusterVersionV3`, with `decideClusterVersion`'s minimum of the
  members' versions, all the binary's, whose `monitorReq` the KV invariant keeps). (Sweep repairs 1,
  S4, 2026-11-07: until then that step was the argument, not a premise, and the statement was
  stronger than it: `notes/axiom-review/membership-alarm.md`, attack 8.)

(AR-8, 2026-12-02, `notes/axiom-review/recover-translated.md`: a fifth bullet, *the cluster version
is present once `c`'s is set*, `memBucketsOk`'s widened meaning from prove-ps2-bootstage1, 2026-11-23,
is gone with that meaning: refuted for `Recover` of a boot-log image after the version was set, it is
no longer claimed.)

* *Promotions in the committed log write nothing* (route B, 2026-11-25, `notes/etcd-dist-plan.md`
  §17.3; etcd at the pin `6b942d23f`). Past the boot log, a conf change may be a promotion
  (`ccWideOk`'s second disjunct: an `AddNode` of a configuration member whose context has
  `IsPromote`, what `EtcdServer.PromoteMember` proposes, also on a forged peer request). Every
  saved member is a voter: the boot members are (`ccBootOk`'s `isLearner = false`, the boot log
  having no promotion: the second premise), and no other change saves a member (the non-promotion
  `AddNode`s are refused, `ErrIDExists`; `ClusterMemberAttrSet` keeps the learner flag). So with
  `shouldApplyV3` the promotion's validation fails, `ErrMemberNotLearner`
  (`api/membership/cluster.go:324-330`), and `applyConfChange` returns before
  `PromoteMember` (`etcdserver/server.go:2038-2050`): no bucket written, and `ccRest`'s
  validated branch (which would save the context's member, unlike `PromoteMember(id, true)`) is
  never taken. Without it (an entry at or below the start's consistent index; none here, `c0 = 0`)
  the validation passes without reading (`cluster.go:307-309`) and `PromoteMember(id, false)` writes
  no bucket: it logs, and for the local member resets the learner gauge (`cluster.go:498-531`). Go evidence `examples/axiomcx/promotenobucket` (3/3 runs): (a) a
  real server's promotion of itself, a voter: `ErrMemberNotLearner`, `PromoteMember(id, true)` never
  run, the `members`, `members_removed` and `cluster` buckets byte for byte as before; (b) the same
  entry replayed by a restart (`shouldApplyV3` false): `PromoteMember(_, false)` once, the buckets as
  before; (c) the image `Recover` would load (the members read with learner flags and peer URLs, the
  removed ids, the cluster version, the downgrade record) unchanged after (a) and (b); (d) a
  promotion of an id not saved yet: `ErrIDNotFound`, nothing written, replayed nothing written. A
  promotion **within** the boot log is excluded (the second premise) because it is not harmless:
  rejected with `ErrIDNotFound` at the first boot, its member is never saved, while raft's bootstrap
  put it in the configuration.

Not true for a cluster that changes membership (a `RemoveNode`, an added member), for a log
shorter than the boot log (its image misses boot members `mem` already has), or across binaries
of different versions; the premises exclude the first two, the deployment the third. -/
abbrev membership.clusterImageOk_restModel.spec : Prop :=
  ∀ (c : Loc) (γ : ServerRaftNames) (c0 : w64) (L L' : List EntryModel),
    γ.pre = [] → c0 = W64 0 → L <+: L' → γ.raft.boot.length ≤ L'.length →
    -- (route B, 2026-11-25; until then `∀ m ∈ L', m.typ ≠ W32 0 → ccBootOk γ.raft.cfg m.data`,
    -- which implies both premises below) the committed log's conf changes the committed log's
    -- policy (`ccWideOk`: promotions admitted), ...
    (∀ m ∈ L', m.typ ≠ W32 0 → ccWideOk γ.raft.cfg m.data) →
    -- ... and those within the boot log's length the boot policy's (`ccBootOk`: no promotion)
    (∀ (j : Nat) (m : EntryModel), L'[j]? = some m → j < γ.raft.boot.length → m.typ ≠ W32 0 →
      ccBootOk γ.raft.cfg m.data) →
    -- (sweep repairs 1, S4) the normal entries' cluster requests: the KV invariant's per-entry fact
    clusterVerLogOk L' →
    -- (2026-11-06, the ids form) any in-memory members with the model's ids; (k0, ledger 2026-12-12) from the
    -- recovered members of any start index `k0` (`restModelAt`; at `k0 = bootLen` the model's, `restModelAt_full`)
    ∀ (k0 : Nat) (mem : GMap w64 apply.MemberM),
      (∀ k, (mem !! k).isSome = ((restModelAt c0 γ.raft.boot k0 L).mem !! k).isSome) →
    -- (crk-noax, 2026-12-05) the server's raft log invariant: the committed log starts with the
    -- boot log, whose conf changes are `AddNode`s of distinct voters with disjoint valid peer URLs
    ⊢ membership.isRaftCluster (GF := GF) c -∗ srvRaftLogInv γ -∗ srvRLogLb γ L' -∗
      membership.clusterMem c mem -∗
      membership.clusterMem c mem ∗
      ⌜membership.clusterImageOk (restModel c0 γ.raft.boot L').bk
        (restModel c0 γ.raft.boot L').mem⌝

end spec

end EtcdGrove
end Perennial
