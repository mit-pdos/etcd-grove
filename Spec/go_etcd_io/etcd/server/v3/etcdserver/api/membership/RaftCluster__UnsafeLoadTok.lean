/-
Lean-first (no Rocq counterpart). `membership.RaftCluster.UnsafeLoad()` (`cluster.go:256-260`) on a reader's own
token (d4 M1 recF, 2026-12-11): `UnsafeLoad.spec` with the caller's reader slot and an open share (`rdTok`,
`bOpen`, given back) in place of the pool and the thread token. Called by `Recover` on a cluster not yet shared
(`Recover.specFolded`'s owned case), whose caller holds a slot of the backend constructor's.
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

/-- **`c.UnsafeLoad()` on the caller's reader slot**: as `UnsafeLoad.spec` (see its docstring), its three
read transactions on the slot `rdTok` with the open share `bOpen d.γB qo`, both given back. -/
abbrev membership.RaftCluster.UnsafeLoad.specTok : Prop :=
  ∀ (c : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (r : GMap GoString backend.BktData)
    (mem' : GMap w64 apply.MemberM) (mp0 rp0 vp0 dp0 : Loc) (qo : Qp),
  membership.clusterImageOk r mem' →
  d.P.has mvcc.clusterBI →
  -- (mrm-noax, 2026-12-05) the members buckets in the table, for `MustReadMembersFromBackend`
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      clusterBeField c d.be ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.rdTok d.γB d.P d.be ∗
      backend.bOpen d.γB qo ∗ backend.rbOwnIn d.γB membership.clusterBkts r ∗
      backend.rbClaimToks d.γB d.P (· = go!"cluster") ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      membership.rcMembersAddr c ↦ mp0 ∗ membership.rcRemovedAddr c ↦ rp0 ∗
      membership.rcVersionAddr c ↦ vp0 ∗ membership.rcDowngradeInfoAddr c ↦ dp0 }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"UnsafeLoad")) (Val #()))
  {{ RET #(); clusterBeField c d.be ∗ backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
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
