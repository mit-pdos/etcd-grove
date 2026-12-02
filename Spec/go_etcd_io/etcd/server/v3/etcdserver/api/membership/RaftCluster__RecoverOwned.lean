/-
`membership.RaftCluster.Recover(onSet)` (`cluster.go`) on a cluster **not yet shared**: a second spec of
`Recover`, for `bootstrap`'s restart (`Finalize`'s `haveWAL` arm). **PROPOSED, not proved**: a hypothesis
of `bootstrappedCluster.Finalize.wp_proofRestart` (bootstrap restart S4-B, 2026-12-02, GitHub #34's
restart plan), not an axiom; to be reviewed, then proved or axiomatized beside `Recover.spec`.

Why a second spec: `Recover.spec` (the axiom `applySnapshot` uses) takes the cluster's lock invariant
(`membership.isRaftCluster`), whose `rcLocalIn` puts the local member in the members map. On a restart
`bootstrapClusterWithWAL`'s `NewCluster` leaves the map empty (`clusterBuiltR`), so that invariant cannot
hold before `Recover` fills the map: `Recover.spec`'s precondition is unsatisfiable there.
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

/-- **`c.Recover(api.UpdateCapability)` of a cluster `c` owned field by field** (PROPOSED, not proved;
see the file header), on the real backend `d` (its `be` field, owned: `clusterBeOn`, after
`SetBackend`): with the mutex free (the zero value), the local id `lid`, the cluster id and the logger
read-only, any members map `ms` (at `mem`), removed map, version and downgrade record, a reader's token
of the backend (`rdTok`, with an open share, both given back) and **the idle part of the cluster's
buckets** `r` (`rbOwnIn d.γB membership.clusterBkts r`) whose three buckets are a good image for `c` of
the members `mem'` (`clusterImageOk c r mem'`, `Recover.spec`'s premise): it returns, the mutex free
again, `c.members` a fresh map `ms'` at `mem'` (owned, every member whole) holding the local member and
at most `2^62` entries, `c.removed` a fresh empty map, `c.version` nil or a read-only version whose
rendering parses, `c.downgradeInfo` nil; the old maps and records are dropped. And `c` is not nil
(`c.Lock()` takes `&c.Mutex`, which panics on a nil `c`; the cluster's fields' points-tos do not say it).

Why it is true of the Go code (`cluster.go:256-302`, `schema/membership.go` at the etcd pin): as
`Recover.spec`'s docstring, without the lock invariant. `c.Lock()` takes the free mutex (nobody else
holds `c`), `defer c.Unlock()` frees it. `UnsafeLoad` makes three read transactions of `d` in turn
(`be.ReadTx()`, `RLock`…`RUnlock`, one reader slot at a time: the token's, given back), each seeing the
idle part's contents (no write to the three buckets pending; read-only, so the part is unchanged):
`c.version = ClusterVersionFromBackend()` (nil without a `clusterVersion` key, else `semver.MustParse`
of the stored string, a fresh version whose rendering parses), `c.members, c.removed =
MustReadMembersFromBackend()` (fresh maps of fresh `*Member`s, which panics on a key or JSON value it
cannot decode: excluded by `clusterImageOk`, which also says the members are `mem'`, include `c`'s local
member `c.localID` and are a handful, and none is removed), `c.downgradeInfo =
DowngradeInfoFromBackend()` (`schema/membership.go:210-218`: nil when the `cluster` bucket holds no
downgrade key, which `clusterImageOk` says). Then `buildMembershipMetric` and the logs read the members;
`MustDetectDowngrade` accepts the version (`clusterImageOk`); `onSet = api.UpdateCapability` takes its
own global mutex and never panics; the local member's learner metric; `c.version`'s metric. -/
abbrev membership.RaftCluster.Recover.specOwned : Prop :=
  ∀ (c : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp) (r : GMap GoString backend.BktData)
    (lid cid : w64) (lgc : Loc) (ms : GMap w64 Loc) (mem mem' : GMap w64 apply.MemberM)
    (rp : Loc) (rm : GMap w64 Bool) (vp dp : Loc),
  membership.clusterImageOk c r mem' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api ∗
      membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.rcLocalIDAddr c ↦□ lid ∗ membership.clusterCid c cid ∗
      membership.rcLgAddr c ↦□ lgc ∗ zapLoggerOk lgc ∗
      membership.memAt c 1 ms mem ∗
      membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ rm ∗
      membership.rcVersionAddr c ↦ vp ∗
      structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"downgradeInfo" c ↦
        dp ∗
      clusterBeOn c d.be ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
      backend.rbOwnIn d.γB membership.clusterBkts r }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Recover"))
      (Val #(functions go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability [])))
  {{ RET #(); ⌜c ≠ null⌝ ∗ membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      clusterBeOn c d.be ∗ backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
      backend.rbOwnIn d.γB membership.clusterBkts r ∗
      ∃ (ms' : GMap w64 Loc) (rp' vp' : Loc),
        membership.memAt c 1 ms' mem' ∗ ⌜ms' !! lid ≠ none ∧ GMap.size ms' ≤ 2 ^ 62⌝ ∗
        membership.rcRemovedAddr c ↦ rp' ∗ rp' ↦$ (∅ : GMap w64 Bool) ∗
        membership.rcVersionAddr c ↦ vp' ∗
        (⌜vp' = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version,
          vp' ↦□ x ∗ ⌜apply.semverValid (semver.render x)⌝) ∗
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"downgradeInfo" c ↦
          (null : Loc) }}

end spec

end EtcdGrove
end Perennial
