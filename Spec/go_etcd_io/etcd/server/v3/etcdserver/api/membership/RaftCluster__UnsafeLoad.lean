/-
`membership.RaftCluster.UnsafeLoad()` (`cluster.go:256-260`), called by `Recover` under the cluster's lock.
Lean-first (no Rocq counterpart); recover-proof, 2026-12-04.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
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

/-- **`c.UnsafeLoad()`**: the cluster `c`'s four loaded fields replaced by what the backend `d`'s
cluster buckets hold, an image of the members `mem'` (`clusterImageOk r mem'`, the idle part `r` with its
claim tokens), by three read transactions in turn (`c.be` is a schema membership backend over `d.be`,
`clusterBeField`; a pooled reader's resource and the caller's thread token, `bkRPool`, `threadTok`):

* `c.version = ClusterVersionFromBackend()`: nil without a `clusterVersion` key in `cluster`, else a fresh
  read-only version that its stored string parses to;
* `c.members, c.removed = MustReadMembersFromBackend()`: fresh maps, the members `mem'` whole (each a fresh
  record, `memAt c 1`), the removed members none (the image holds none); the `members` buckets never claimed
  (`rbNoClaim`, persistent) and in the table, what the read takes (mrm-noax, 2026-12-05, coordinator-E #50
  7433436655);
* `c.downgradeInfo = DowngradeInfoFromBackend()`: nil (the image holds no downgrade record).

Everything else is given back; the old maps and records are dropped (the caller owns the fields: `Recover`
under the lock, with the apply thread's half of the members). -/
abbrev membership.RaftCluster.UnsafeLoad.spec : Prop :=
  ∀ (c : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (r : GMap GoString backend.BktData)
    (mem' : GMap w64 apply.MemberM) (mp0 rp0 vp0 dp0 : Loc),
  membership.clusterImageOk r mem' →
  d.P.has mvcc.clusterBI →
  -- (mrm-noax, 2026-12-05) the members buckets in the table, for `MustReadMembersFromBackend`
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      clusterBeField c d.be ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bkRPool d.γB d.P d.be ∗
      threadTok ∗ backend.rbOwnIn d.γB membership.clusterBkts r ∗
      backend.rbClaimToks d.γB d.P (· = go!"cluster") ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      membership.rcMembersAddr c ↦ mp0 ∗ membership.rcRemovedAddr c ↦ rp0 ∗
      membership.rcVersionAddr c ↦ vp0 ∗ membership.rcDowngradeInfoAddr c ↦ dp0 }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"UnsafeLoad")) (Val #()))
  {{ RET #(); clusterBeField c d.be ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB membership.clusterBkts r ∗
      backend.rbClaimToks d.γB d.P (· = go!"cluster") ∗
      (∃ ms : GMap w64 Loc, membership.memAt c 1 ms mem') ∗
      (∃ rp : Loc, membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ (∅ : GMap w64 Bool)) ∗
      (∃ vp : Loc, membership.rcVersionAddr c ↦ vp ∗
        match (backend.bktOf r go!"cluster").lookup go!"clusterVersion" with
        | none => ⌜vp = null⌝
        | some s => ∃ x : github_com.Masterminds.semver.v3.Version,
            ⌜vp ≠ null ∧ semver.parse s = some x⌝ ∗ vp ↦□ x) ∗
      membership.rcDowngradeInfoAddr c ↦ (null : Loc) }}

end spec

end EtcdGrove
end Perennial
