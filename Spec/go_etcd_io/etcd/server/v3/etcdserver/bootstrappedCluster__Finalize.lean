/-
`(*bootstrappedCluster).Finalize(cfg, s)` (`bootstrap.go:512-527` at the etcd pin `edc800c6f`;
names-only, a callee of `bootstrap`'s proof, `?` in the server's link until stage 2 proves it over
`SetID`, `NewMembershipBackend`, `RaftCluster.SetBackend` and `ValidateMaxLearnerConfig`). Lean-first;
claim #34, stage 3 (2026-11-23), `notes/bootstrap-proof-plan.md` §7.3. Its vocabulary:
`Proof/.../etcdserver/BootParts.lean`; (bootstrap restart S4-B, 2026-12-02: one spec for Go's case
`!s.wal.haveWAL`, a first start, and `s.wal.haveWAL`, a restart) `BootRestartParts.lean`
(`clusterBuiltR`) and `BootFinalizeR.lean` (`bootClusterDoneR`). `bootstrappedCluster.Finalize.spec_fresh`
restates the first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalizeR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBktsFresh

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`c.Finalize(cfg, s)`**: from the storage record `s` (its backend record's `be` the real backend `d`,
whose table has the membership's buckets) and the backend constructor's post over the data `D` with a
write-back token (`bootstrapBackend`'s), and by Go's case on `s.wal.haveWAL`, the cluster as
`bootstrapCluster` built it: the constructor's post over `D` with the membership's buckets created
(`bootGo.withMemBkts D`, whatever the result: the error comes after `SetBackend`, and `bootstrap`'s
error path closes the backend; on a restart's image the buckets exist and are kept), and either an
error or the cluster's rows. The records are read and given back.

* **`!s.wal.haveWAL`, a first start**: the cluster as `NewClusterFromURLsMap` built it (`clusterBuilt`,
  the initial cluster's facts `bootGo.membersOk`, the record's `nodeID` this member's id); its rows of
  `bootOk` (`bootClusterDone`: `Hcl Hrc Hcid Hclg Hvcn Hmembers Hisc HclBe Hmem`).
  The cluster's lock invariant is `membership.isRaftCluster`, which stage 1 (`ea2dc2dcf2`, plan §7.1 I2)
  widened with the version slot, given by `clusterBuilt`'s `version ↦ nil`. Its I3 made `Hclok` and
  `Hcvm` lemmas of `Hrc`, and `Hisc` the rest of the apply contract (`clusterApplyRest`).
  Why it is true of Go: `SetID(c.nodeID, c.cl.ID())` (`cluster.go:241-245`) writes `localID` (this
  member, in the members map: `membersOk`) and `cid` (unchanged, `bootGo.cid`) and records the metric;
  `SetBackend(NewMembershipBackend(cfg.Logger, s.backend.be))` (`:516`, `cluster.go:247-250`) stores the
  membership backend over `d` (`HclBe`) and runs `MustCreateBackendBuckets`
  (`schema/membership.go:171-178`): one session creating `members`, `members_removed` and `cluster`
  (empty if absent, kept if present: `withMemBkts`), one write-back; no `Recover` (`:517`); then
  `ValidateMaxLearnerConfig(cfg.MaxLearners, c.cl.Members(), false)` (`:526`): the members are voters,
  so an error only for a negative `MaxLearners`. The lock is made here from the zero mutex over the
  fields (`Hrc`), its other half of the members map the apply thread's (`Hmem`); the cluster is not
  shared before. The cluster's `Members()` answers the members by id with the directory's URLs
  (`Hmembers`) and `IsIDRemoved` returns (`Hcl`); the logger is read-only from here on (`Hclg`);
  `versionChanged` stays owned until `NewServer` sets it (`Hvcn`).
* **`s.wal.haveWAL`, a restart**: the cluster as `bootstrapClusterWithWAL` built it (`clusterBuiltR`: no
  members, the local id `id` and cluster id `cid` of the WAL's metadata), the backend's file having
  existed (`beExist`), and the membership buckets (as `SetBackend` leaves them) a good image of the
  members `mem'` (`clusterImageOk`), at most `2^62` of them (B9), and
  (#84 (ii), 2026-12-05) all voters (the lock invariant's `allVoters`), and (F12 F-1, 2026-12-10, coordinator-E #84
  7593848300, ledger: until then B9 also put the local id `id` among `mem'`'s) the cluster's URL map `Ur`, which
  gives the members `mem'` their peer URLs (`memUrlsOk`), with the local id `id` among its members (`Ur id ≠ none`:
  a boot member; at a restart inside the bootstrap batch it may be absent from `mem'`, and the lock invariant keeps it
  a boot member never removed, `membership.localIn`); its rows of `bootOkR` that `Finalize` makes
  (`bootClusterDoneR`: `Hcl Hrc Hcid Hclg Hvcn HclBe Hmem`, the members `mem'`, the lock at `Ur`; not
  `Hmembers`/`Hisc`).
  Why it is true of Go: no `SetID`; `SetBackend` as above; `c.cl.Recover(api.UpdateCapability)` loads
  the members `mem'`, no removed member, the version and the downgrade record from the three buckets
  (`Recover.specFolded`'s owned case, PROPOSED: the cluster is not shared yet); then the cluster's lock
  is made from its fields (the local member a member of `Ur` never removed: `Recover` leaves no removed member); `databaseFileMissing(s)` is false
  since the backend's file existed, so no `os.RemoveAll` and no error; `ValidateMaxLearnerConfig` under
  the lock, which may return an error.

(hNS H7, N7; ledger "hNS H7 composition: F3, `[backend.FsNoErrAll]` …, N7") At the backend's mode tag `tg`
(`backend.newPostKM`, its stop channels `isStopChansM … tg`), kept to the post (`bootNewPostIn … tg`): `Finalize`
never touches the stop channels. The plain constructor's callers take `tg := none` (`newPostK`).

(4(b) G1 (ii), coordinator-E #84 7605433117) **`pooled`**: at `false` the above. At `true` (a restart's only:
`pooled = true → haveWAL`) the backend arrives with its reader slots pooled and its members buckets' claim tokens
given up for good (`bootNewPoolM`, as catch-up's read of the members buckets before `Finalize` leaves it), and leaves
idle at the same shape (`bootNewPoolInM`): `Recover` reads through the spare slot, its members buckets never claimed
(`rbNoClaim`, already permanent). -/
abbrev bootstrappedCluster.Finalize.spec : Prop :=
  ∀ (pooled : Bool) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF) (N : Nat)
    (D : backend.Data) (dq dqs dqb dqw : DFrac) (id cid : w64) (mem' : GMap w64 apply.MemberM)
    (Ur : w64 → Option (List GoString)) (tg : Option Fs.Ino),
  -- (4(b) G1 (ii)) the pooled backend is a restart's
  (pooled = true → bw.haveWAL' = true) →
  -- (claim #34 stage 2, 2026-11-25, the ledger's entry of that date) the lock invariant's bound on the
  -- members (`rcLockInv`: at most `2^62`), from the initial cluster's size
  (bw.haveWAL' = false → bootGo.membersOk cfg U ∧ bootGo.initMapOk U cfg.InitialClusterToken' ∧
    bc.nodeID' = bootGo.id cfg U) →
  -- (B9, 2026-12-04, coordinator-E #50 7402647883) at most `2^62` of the image's members (`Recover.specFolded`'s
  -- owned case; until then from the opaque `memBucketsOk` of the cluster); (F12 F-1, 2026-12-10) the restart's URL
  -- map `Ur`, the members' (`memUrlsOk`), with the local id among its members (until then: among the image's)
  -- (#84 (ii), 2026-12-05) and voters (the lock invariant's `allVoters`: the rest model's members at a
  -- committed log, `committed_voters`)
  (bw.haveWAL' = true → bk.beExist' = true ∧
    membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P D)) mem' ∧
    membership.memUrlsOk Ur mem' ∧ Ur id ≠ none ∧ GMap.size mem' ≤ 2 ^ 62 ∧ membership.allVoters mem') →
  bk.be' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be →
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗
      (if bw.haveWAL' then clusterBuiltR bc.cl' cfg id cid else clusterBuilt bc.cl' U cfg) ∗
      (if pooled then bootNewPoolM d.γB d.P W Pk (bootLeft N) d.be D tg
       else backend.newPostKM d.γB d.P W Pk (bootLeft N) d.be D tg) ∗ backend.wbTok d.γB }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      -- (bootstrap restart S5, 2026-12-03) the tracked buckets idle (`bootNewPostIn`), for the restart's read
      -- of the membership buckets after it (`buildConfStateFromV3store`); (4(b) G1 (ii)) pooled, `bootNewPoolInM`
      (if pooled then bootNewPoolInM d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D) tg
       else bootNewPostIn d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D) tg) ∗
      -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the members buckets' claim tokens: a restart's made
      -- permanent (`rbNoClaim`: `Recover`'s and `buildConfStateFromV3store`'s reads take it), a first start's kept
      (if bw.haveWAL' then backend.rbNoClaim d.γB d.P membership.memberBkts
       else backend.rbClaimToks d.γB d.P membership.memberBkts) ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        if bw.haveWAL' then bootClusterDoneR bc.cl' d.be cid mem' Ur
        else bootClusterDone U cfg bc.cl' d.be) }}

/-- **The first start's case of `bootstrappedCluster.Finalize.spec`** (`!s.wal.haveWAL`), in the shape
`bootstrap`'s first start uses. -/
theorem bootstrappedCluster.Finalize.spec_fresh
    (h : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG)) :
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c s : Loc)
      (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
      (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF) (N : Nat)
      (D : backend.Data) (dq dqs dqb dqw : DFrac),
    bootGo.membersOk cfg U →
    bootGo.initMapOk U cfg.InitialClusterToken' →
    bc.nodeID' = bootGo.id cfg U → bw.haveWAL' = false →
    bk.be' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be →
    d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
        sto.wal' ↦{dqw} bw ∗ clusterBuilt bc.cl' U cfg ∗
        backend.newPostK d.γB d.P W Pk (bootLeft N) d.be D ∗ backend.wbTok d.γB }}
      (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
        (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err;
        c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
        backend.newPostK d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D) ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDone U cfg bc.cl' d.be) }} := by
  intro cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw Hok HiOk Hid Hhw Hbe Hm Hmr Hcl
  have h' := h false cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw (W64 0) (W64 0) ∅ (fun _ => none) none
    (fun h => nomatch h) (fun _ => ⟨Hok, HiOk, Hid⟩) (fun ht => absurd (Hhw.symm.trans ht) Bool.false_ne_true) Hbe Hm Hmr Hcl
  simp only [Hhw, Bool.false_eq_true, ↓reduceIte] at h'
  simp only [backend.newPostK_eq]
  iintro %Φ Hpre HΦ
  iapply h' $$ Hpre
  iintro !> %err ⟨Hc, Hs, Hbk, Hbw, Hnew, HtM, Hr⟩
  iapply HΦ
  ihave Hnew := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ $$ [Hnew HtM]
  · iframe Hnew HtM
  iframe

end spec

end EtcdGrove
end Perennial
