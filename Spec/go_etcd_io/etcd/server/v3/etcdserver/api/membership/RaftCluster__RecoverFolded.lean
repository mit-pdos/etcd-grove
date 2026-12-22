/-
`membership.RaftCluster.Recover(onSet)` (`cluster.go`), **one spec for both of its callers**: on a shared
cluster (`applySnapshot`, the existing axiom `Recover.spec`'s case) and on a cluster not yet shared
(`bootstrap`'s restart, `Finalize`'s `haveWAL` arm). A callee of `bootstrappedCluster.Finalize.wp_proof`
(bootstrap restart S4-B, 2026-12-02, GitHub #34's restart plan); **proved** since 2026-12-11 (d4 M1 recF,
`Proof/.../membership/RaftCluster__RecoverFolded.lean`: the shared case from `Recover.spec`, the owned case
from the body, on the caller's reader slot). `Recover.spec` is its shared case (`Recover.specFolded_shared`
below).

Why the owned case: `Recover.spec` takes the cluster's lock invariant (`membership.isRaftCluster`), whose
`rcLocalIn` puts the local member in the members map. On a restart `bootstrapClusterWithWAL`'s
`NewCluster` leaves the map empty (`clusterBuiltR`), so that invariant cannot hold before `Recover` fills
the map: `Recover.spec`'s precondition is unsatisfiable there.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Recover

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`c.Recover(api.UpdateCapability)`** (see the file header) on the real backend
`d` (its `be` field, owned: `clusterBeField`, after `SetBackend`; in the shared case also the apply
thread's share of the version slot, `rcVerApp`, the rest of `clusterBeOn`: AR-8, 2026-12-02; since k0, ledger 2026-12-12,
at the lock's `U`, the rest of `clusterBeOnU`), with **the idle part of the cluster's
buckets** `r` (`rbOwnIn d.γB membership.clusterBkts r`) whose three buckets are an image of the
members `mem'` (`clusterImageOk r mem'`), with (B5/B8, recover-b5 2026-12-04, as `Recover.spec`) their
claim tokens (`rbClaimToks d.γB d.P membership.clusterBkts`, given back) and the `cluster` bucket in the
backend's table (`d.P.has mvcc.clusterBI`), (mrm-noax, 2026-12-05, coordinator-E #50 7433436655: the
members buckets' claim tokens replaced by the persistent `rbNoClaim d.γB d.P membership.memberBkts` with their
table entries `d.P.has mvcc.membersBI`, `d.P.has mvcc.membersRemovedBI`, which the proved
`MustReadMembersFromBackend` takes; the `cluster` bucket's token stays, given back.) by whether `c` is shared:

* **`shared`** (`Recover.spec`, verbatim): the cluster's lock (`isRaftCluster`), its logger, its id read-only
  (recover-proof, 2026-12-04, coordinator-E #50 7424945860), a pooled
  reader's resource and the caller's thread token (`backend.bkRPool`, `threadTok`), and the cluster's
  in-memory members at `mem` (`clusterMem`), with B6′ (`mem'`'s members `mem`'s by id and peer URLs, and
  its named limit) and (#84 (ii), 2026-12-05) `mem'`'s members voters (`allVoters mem'`), and (#102 item 11,
  2026-12-22) `clusterVerTie c r` (given back): it returns, the in-memory members `mem'`, everything else
  given back. Why: `Recover.spec`'s docstring.
* **owned** (not shared yet), `c` not nil (2026-12-11, ledger: recF; Go's `c.Lock()`, `cluster.go:263`,
  panics on a nil `c`, the model's `&c.Mutex` does not, so the post's `c ≠ null` is the caller's), (B9, 2026-12-04) `mem'` of at most `2^62` members (until F12 F-1,
  2026-12-10, ledger, also the local id `lid` among `mem'`'s ids: a restart inside the bootstrap batch loads only
  the first boot members, the local one possibly not among them): the mutex free (the zero value), the local id `lid`, the cluster id and the
  logger read-only, any members map `ms` (at `mem`), removed map, version and downgrade record, a reader's
  token of the backend (`rdTok`, with an open share): it returns, `c` not nil, the mutex free again,
  `c.members` a fresh map `ms'` at `mem'` (owned, every member whole) of at most
  `2^62` entries (until F12 F-1 also holding the local member), `c.removed` a fresh empty map, `c.version` nil or a read-only version whose rendering
  parses, to a version whose `major.minor` is `3.0` or this server's (`apply.clusterStrOk`, #102 item 10), nil if (#102 item 11) the image holds none, `c.downgradeInfo` nil, the token and open share given back; the old maps and records dropped.

  Why it is true of the Go code (`cluster.go:256-302`, `schema/membership.go` at the etcd pin): as
  `Recover.spec`'s docstring, without the lock invariant. `c.Lock()` takes `&c.Mutex` (so `c` is not nil:
  that panics on a nil `c`) and the free mutex (nobody else holds `c`), `defer c.Unlock()` frees it.
  `UnsafeLoad` makes three read transactions of `d` in turn (`be.ReadTx()`, `RLock`…`RUnlock`, one reader
  slot at a time: the token's), each seeing the idle part's contents (no write to the three buckets
  pending; read-only, so the part is unchanged): `c.version = ClusterVersionFromBackend()` (nil without a
  `clusterVersion` key, else `semver.MustParse` of the stored string, a fresh version whose rendering
  parses), `c.members, c.removed = MustReadMembersFromBackend()` (fresh maps of fresh `*Member`s; it
  panics on a key or JSON value it cannot decode: excluded by `clusterImageOk`, which also says the
  members are `mem'` and none is removed; the size by B9's premise:
  until 2026-12-04 from the opaque `memBucketsOk` of `c`),
  `c.downgradeInfo = DowngradeInfoFromBackend()` (`schema/membership.go:210-218`: nil when the `cluster`
  bucket holds no downgrade key, which `clusterImageOk` says). Then `buildMembershipMetric` and the logs
  read the members; `MustDetectDowngrade` accepts the version (`clusterImageOk`); `onSet =
  api.UpdateCapability` takes its own global mutex and never panics; the local member's learner metric
  (`IsLocalMemberLearner`: at the fork `false` for a local member not among the loaded ones, F12 F-1);
  `c.version`'s metric. -/
abbrev membership.RaftCluster.Recover.specFolded : Prop :=
  ∀ (shared : Bool) (c : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (r : GMap GoString backend.BktData)
    (mem mem' : GMap w64 apply.MemberM) (qo : Qp) (lid cid : w64) (lgc : Loc) (ms : GMap w64 Loc)
    (rp : Loc) (rm : GMap w64 Bool) (vp dp : Loc) (U : w64 → Option (List GoString)),
  membership.clusterImageOk r mem' →
  -- (B6′ shared, B9 owned; 2026-12-04, coordinator-E #50 7402647883) the image's members the in-memory
  -- ones by id and peer URLs (`Recover.spec`'s named limit); (owned) at most `2^62` (F12 F-1: no longer the local id among them)
  -- (#84 (ii), 2026-12-05) shared, the image's members voters too (`Recover.spec`'s premise)
  -- (k0, ledger 2026-12-12) shared: the image's members' peer URLs the lock's `U`'s and at most `2^62` (until then B6′)
  (if shared then
    membership.memUrlsOk U mem' ∧ GMap.size mem' ≤ 2 ^ 62 ∧ membership.allVoters mem'
  else GMap.size mem' ≤ 2 ^ 62) →
  -- (B8, recover-b5 2026-12-04) the `cluster` bucket in the backend's table
  d.P.has mvcc.clusterBI →
  -- (mrm-noax, 2026-12-05) the members buckets in the table, for `MustReadMembersFromBackend`
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api ∗
      -- (recover-proof, 2026-12-04, ledger: pending coordinator-E) `schema`'s, for `UnsafeLoad`'s reads
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      clusterBeField c d.be ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗
      backend.rbOwnIn d.γB membership.clusterBkts r ∗
      backend.rbClaimToks d.γB d.P (· = go!"cluster") ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      (if shared then
        membership.isRaftCluster c ∗
        (∃ (γcv : GName) (b : Bool), membership.isRaftClusterV c γcv U ∗ membership.rcVerSh γcv b) ∗
        (∃ lgc : Loc, membership.rcLgAddr c ↦□ lgc ∗ zapLoggerOk lgc) ∗
        (∃ cid : w64, membership.clusterCid c cid) ∗
        backend.bkRPool d.γB d.P d.be ∗ threadTok ∗ membership.clusterMem c mem ∗ membership.clusterVerTie c r
      else
        -- (2026-12-11, ledger: recF) `c` not nil (the model's `&c.Mutex` does not fault on a nil `c`)
        ⌜c ≠ null⌝ ∗
        membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
        membership.rcLocalIDAddr c ↦□ lid ∗ membership.clusterCid c cid ∗
        membership.rcLgAddr c ↦□ lgc ∗ zapLoggerOk lgc ∗
        membership.memAt c 1 ms mem ∗
        membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ rm ∗
        membership.rcVersionAddr c ↦ vp ∗
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"downgradeInfo"
          c ↦ dp ∗
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo) }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Recover"))
      (Val #(functions go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability [])))
  {{ RET #(); clusterBeField c d.be ∗ backend.rbOwnIn d.γB membership.clusterBkts r ∗
      backend.rbClaimToks d.γB d.P (· = go!"cluster") ∗
      if shared then
        (∃ (γcv : GName) (b : Bool), membership.isRaftClusterV c γcv U ∗ membership.rcVerSh γcv b) ∗
          backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
          membership.clusterMem c mem' ∗ membership.clusterVerTie c r
      else
        ⌜c ≠ null⌝ ∗ membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
        ∃ (ms' : GMap w64 Loc) (rp' vp' : Loc),
          membership.memAt c 1 ms' mem' ∗ ⌜GMap.size ms' ≤ 2 ^ 62⌝ ∗
          membership.rcRemovedAddr c ↦ rp' ∗ rp' ↦$ (∅ : GMap w64 Bool) ∗
          membership.rcVersionAddr c ↦ vp' ∗
          (⌜vp' = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version,
            vp' ↦□ x ∗ ⌜apply.clusterStrOk (semver.render x)⌝) ∗ ⌜vp' ≠ null → apply.clusterVerIn r⌝ ∗
          structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"downgradeInfo"
            c ↦ (null : Loc) }}

/-- **The existing axiom's statement is the folded spec's shared case**: were `Recover.specFolded`
axiomatized, `Recover.spec` (`applySnapshot`'s) would be this corollary. -/
theorem membership.RaftCluster.Recover.specFolded_shared
    (h : membership.RaftCluster.Recover.specFolded (GF := GF) (hG := hG)) :
    membership.RaftCluster.Recover.spec (GF := GF) (hG := hG) := by
  intro c d W Pk Pr r mem mem' U Himg Hurl Hsz Hv Hcl Hm1 Hm2
  have h' := h true c d W Pk Pr r mem mem' 1 (W64 0) (W64 0) null ∅ null ∅ null null U Himg ⟨Hurl, Hsz, Hv⟩ Hcl Hm1
    Hm2
  simp only [↓reduceIte] at h'
  iintro %Φ ⟨#Hm, #Ha, #Hsch, #Hrc, HclBe, #Hlg, #Hcid, #HB, Hpool, Htt, HRB, HTok, #Hnc, Hmem, Hvt⟩ HΦ
  iunfold clusterBeOnU at HclBe
  icases HclBe with ⟨HclBe, Hva⟩
  iapply h' $$ [HclBe HRB HTok Hva Hpool Htt Hmem Hvt]
  · iframe HclBe HRB HTok Hva Hpool Htt Hmem Hvt; iframe #
  iintro !> ⟨HclBe, HRB, HTok, Hva, Hpool, Htt, Hmem, Hvt⟩
  iapply HΦ
  iunfold clusterBeOnU
  iframe

end spec

end EtcdGrove
end Perennial
