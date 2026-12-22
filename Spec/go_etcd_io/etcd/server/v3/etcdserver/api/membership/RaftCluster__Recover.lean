/-
`membership.RaftCluster.Recover(onSet)` (`cluster.go`): names-only. Lean-first (no Rocq
counterpart); D22 receiver epochs, S8d (2026-10-25, W6), for `applySnapshot`; proved
(`Proof/.../membership/RaftCluster__Recover.lean`, `Recover.wp_proof`; until then an axiom at the trust boundary).
(k0, ledger 2026-12-12) B6′ below is superseded: see the spec's premises.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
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

/-- **`c.Recover(api.UpdateCapability)`** of the cluster `c` on the real backend `d` (its `be`
field, owned: `clusterBeOn`, after `SetBackend`), with a pooled reader's resource and the caller's
thread token (`backend.bkRPool`, `threadTok`) and **the idle part of the cluster's buckets** `r`
(`rbOwnIn d.γB membership.clusterBkts r`: `members`, `members_removed`, `cluster`), whose three
buckets are an image of the members `mem'` (`clusterImageOk r mem'`), the cluster's in-memory members
at `mem` (`clusterMem`), and (k0, ledger 2026-12-12: until then B6′, the image's members the in-memory ones by id
with their peer URLs) the image's members' peer URLs the lock's URL map `U`'s (`memUrlsOk U mem'`; the apply
thread's share of the lock at `U`, `clusterBeOnU c d.be U`: the lock `Recover` re-closes) and at most `2^62` of them; `Recover` overwrites the members map whatever it held
(`cluster.go:258`), so the old members `mem` matter only to the lock invariant's local-member clause, which they
keep (a local member of the old map is a member of `U`, the new removed map empty); and (#84 (ii), 2026-12-05) the image's members
voters (`allVoters mem'`: the image is the rest model's at a committed log, whose members are voters,
`RestConf.memOk`; the lock's `rcLockInv` holds it of its members): it returns, the in-memory members `mem'`,
everything else given back. (2026-10-25, the user's decision: until then the axiom did not take
`clusterMem`, which `Recover` changes. 2026-11-01, the backend-auth-split stage: until then the
writer's half `rbOwn`, false inside a batch with a pending write to the members, and the reader
token `bkRTx` in place of the pool.)

Why it is true of the Go code (`cluster.go:256-302` and `schema/membership.go` at the etcd pin):
`Recover` takes `c`'s mutex (`isRaftCluster`: its invariant `rcLockInv c`), and `UnsafeLoad` makes
three read transactions of `d` in turn, each through `be.ReadTx()`, `RLock`…`RUnlock` (one slot at a
time, borrowed from the pool by the thread token and given back), each seeing the idle part's
contents (the Go basis: no write to the three buckets since the holder's last `Unlock`; read-only,
so the part is unchanged): the cluster version (`ClusterVersionFromBackend`, `Cluster` bucket), the
members and removed members (`MustReadMembersFromBackend`, which panics on a key or a JSON value it
cannot decode) and the downgrade info (`DowngradeInfoFromBackend`). `clusterImageOk r` says the
three buckets of `r` decode to `mem'` (each member under its own id, its strings valid UTF-8) and hold no
removed member (a static cluster: `rcLockInv`'s empty `removed`), a cluster version that
`MustDetectDowngrade` accepts for this server's version (not above it: `MustDetectDowngrade` has
no lower bound, `downgrade.go:42-54`) and no downgrade record; so nothing panics, and the
new members map (fresh `*Member`s, owned) and removed map re-establish `rcLockInv c` (B6′: `mem'` has
`mem`'s ids, so `c.localID`, which the lock's `rcLocalIn` puts among `mem`'s or (F12 F-1) among its URL map's
never removed, stays so,
and the map's size is the old one's); `c.members` now holds the members the buckets decode to, `mem'`
(`clusterMem c mem'`). `buildMembershipMetric` and the logs read the members under the lock; `onSet
= api.UpdateCapability` takes its own global mutex and updates the capability map (never panics: a
`nil` version returns at once). The `be` field is only read (the owned points-to given back). The
members' peer URLs are those of the image, which B6′ says are the in-memory members' before: what the
cluster's `Members()` returns afterwards is what it returned before, the boot contract's (the members
of the static cluster, the directory's URLs: `bootOk`'s `Hmembers`, true for good). (B1/B6′, 2026-12-04,
coordinator-E #50 7402647883, `notes/axiom-review/membuckets-def.md`: until then the opaque
`memBucketsOk` of `c` said the image holds `c`'s local member and the static cluster's members with the
directory's URLs; over its definition, a predicate of the buckets alone, the axiom without B6′ is false:
an image without the local member, or with other peer URLs, loads in Go.)

**Named limit (B6′, static membership).** B6′ assumes that no member's peer URLs change between the
applied log and the image's (longer) committed log. It holds while no workload changes membership: every
committed conf change past the boot log is refused (an `AddNode` of a present member, a promotion of a
voter), and `ClusterMemberAttrSet` changes only the name and client URLs (`committed_peerURLs`).
`MemberUpdate` (a `ConfChangeUpdateNode` changing a member's peer URLs) breaks it; the premise must be
generalized when membership changes are covered (`notes/membership-plan.md`, the deferred membership
work). (prove-ps2-bootstage1, 2026-11-23, #34 stage 1) `UnsafeLoad`'s
`c.version = ClusterVersionFromBackend()` is nil (no `clusterVersion` key) or `MustParse` of the
stored string (a fresh version, whose rendering parses), which keeps the lock's version slot
(`rcVerSlot`) once its ghost variable is set to whether the loaded version is non-nil: `Recover` holds
both shares, the lock's (under the mutex) and the apply thread's (in `clusterBeOn`, given back at the
new value). (#102 item 11, 2026-12-22, `notes/specs-only/ledger.md`: a set version is never unset.) `Recover` takes
the apply thread's half of the `version` field tied to the image, `clusterVerTie c r`: if the version is set, the
image holds one, so nil is not loaded over it, and the ghost variable does not go back to `false`. The caller has it at
the buckets of the log applied so far, and the image is of a longer committed log, which keeps the key
(`clusterVerIn_restModelAt`). (AR-8, 2026-12-02, `notes/axiom-review/recover-translated.md`: from 2026-11-23 the slot was
a monotone counter and the axiom claimed `Recover` never loaded nil once the version was set, from
`memBucketsOk`'s widened clause: false, `Recover` of a boot-log image after `SetVersion`.) (#85, 2026-12-04,
coordinator-E #85 7398828516 Q1: the lock invariant now owns `c.downgradeInfo`, `rcDgSlot`; until then
`UnsafeLoad` wrote it unowned.) `UnsafeLoad`'s `c.downgradeInfo = DowngradeInfoFromBackend()` stores nil
or a fresh `&d` that `json.Unmarshal` filled and nothing writes afterwards, which keeps the slot (nil, or
a read-only record). (B5/B8, recover-b5 2026-12-04, coordinator-E #50 7399466943: the precondition
strengthened by what the proved reads of the `cluster` bucket need, `ClusterVersionFromBackend` and
`DowngradeInfoFromBackend`: the three buckets' claim tokens `rbClaimToks d.γB d.P membership.clusterBkts`,
given back, and the table entry `d.P.has mvcc.clusterBI`. With the tokens the buckets are unclaimed, so a
read transaction sees the idle part's contents, `backend.rtHeld_rbOwnIn_idle`: the Go basis above, as a
law. Both callers hold them.) (mrm-noax, 2026-12-05, coordinator-E #50 7433436655: the
members buckets' claim tokens replaced by the persistent `rbNoClaim d.γB d.P membership.memberBkts` with their
table entries `d.P.has mvcc.membersBI`, `d.P.has mvcc.membersRemovedBI`, which the proved
`MustReadMembersFromBackend` takes; the `cluster` bucket's token stays, given back.) (Proved since; the text that called it an axiom, for B3, is superseded.) (recover-proof, 2026-12-04, coordinator-E #50 7424945860: the
precondition gains the cluster id read-only, `clusterCid c cid`, which the member loop's log line reads,
`zap.String("cluster-id", c.cid.String())`, and `schema`'s package initialization, which `UnsafeLoad`'s reads
of `schema.membershipBackend` take (ledger: pending coordinator-E); until then the body was not provable from it.) -/
abbrev membership.RaftCluster.Recover.spec : Prop :=
  ∀ (c : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (r : GMap GoString backend.BktData)
    (mem mem' : GMap w64 apply.MemberM) (U : w64 → Option (List GoString)),
  membership.clusterImageOk r mem' →
  -- (k0, ledger 2026-12-12; until then B6′, the image's members the in-memory ones by id and peer URLs) the
  -- image's members' peer URLs the lock's URL map `U`'s, and at most `2^62` of them (the lock invariant's `memSzOk`)
  membership.memUrlsOk U mem' → GMap.size mem' ≤ 2 ^ 62 →
  -- (#84 (ii), 2026-12-05) the image's members voters (the rest model's at a committed log, `RestConf.memOk`)
  membership.allVoters mem' →
  -- (B8, recover-b5 2026-12-04) the `cluster` bucket in the backend's table (its reads' `UnsafeRange`)
  d.P.has mvcc.clusterBI →
  -- (mrm-noax, 2026-12-05) the members buckets in the table, for `MustReadMembersFromBackend`
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api ∗
      -- (recover-proof, 2026-12-04, ledger: pending coordinator-E) `schema`'s, for `UnsafeLoad`'s reads
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      membership.isRaftCluster c ∗ clusterBeOnU c d.be U ∗
      (∃ lgc : Loc, membership.rcLgAddr c ↦□ lgc ∗ zapLoggerOk lgc) ∗
      -- (recover-proof, 2026-12-04, coordinator-E #50 7424945860) the cluster id, read-only (the member loop's log)
      (∃ cid : w64, membership.clusterCid c cid) ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB membership.clusterBkts r ∗
      backend.rbClaimToks d.γB d.P (· = go!"cluster") ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      membership.clusterMem c mem ∗
      -- (#102 item 11, 2026-12-22) if `c.version` is set, the image holds a version
      membership.clusterVerTie c r }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Recover"))
      (Val #(functions go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability [])))
  {{ RET #(); clusterBeOnU c d.be U ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB membership.clusterBkts r ∗
      backend.rbClaimToks d.γB d.P (· = go!"cluster") ∗
      membership.clusterMem c mem' ∗ membership.clusterVerTie c r }}


end spec

end EtcdGrove
end Perennial
