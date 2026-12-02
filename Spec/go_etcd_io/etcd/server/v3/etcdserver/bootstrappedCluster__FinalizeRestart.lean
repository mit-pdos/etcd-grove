/-
`(*bootstrappedCluster).Finalize(cfg, s)`'s restart arm (`server/etcdserver/bootstrap.go`: `s.wal.haveWAL`).
Lean-first; bootstrap restart S4-B (2026-12-02, GitHub #34's restart plan): a second spec of `Finalize`
(the first, `bootstrappedCluster.Finalize.spec`, is a first start's). Its vocabulary:
`Proof/.../etcdserver/BootRestartParts.lean` (`clusterBuiltR`) and `BootFinalizeR.lean`
(`bootClusterDoneR`).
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

/-- **`c.Finalize(cfg, s)` with the WAL read** (`s.wal.haveWAL`): from the cluster as
`bootstrapClusterWithWAL` built it (`clusterBuiltR`: no members, the local id `id` and cluster id `cid`
of the WAL's metadata), the storage record `s` (its backend record's `be` the real backend `d`, whose
table has the membership's buckets, and whose file existed, `beExist`) and the backend constructor's
post over the data `D` with a write-back token (`bootstrapBackend`'s): the constructor's post over `D`
with the membership's buckets created (`bootGo.withMemBkts D`: kept when present, as on a restart's
image), and either an error or the cluster's rows of `bootOkR` that `Finalize` makes
(`bootClusterDoneR`: `Hcl Hrc Hcid Hclg Hvcn HclBe Hmem`), its members `mem'` those the backend's
membership buckets hold (`clusterImageOk`, at the buckets as `SetBackend` leaves them). The records are
read and given back.

Why it is true of Go: `s.wal.haveWAL`, so no `SetID` (`clusterBuiltR` has the metadata's ids);
`SetBackend(NewMembershipBackend(cfg.Logger, s.backend.be))` stores the membership backend over `d`
(`HclBe`) and runs `MustCreateBackendBuckets` (one session, one write-back; the buckets exist on a
restart's image and are kept); `c.cl.Recover(api.UpdateCapability)` loads the members `mem'`, the
removed members (none), the version and the downgrade record from the three buckets
(`Recover.specOwned`, PROPOSED: the cluster is not shared yet); then the cluster's lock is made from its
fields (the local member among the loaded ones); `databaseFileMissing(s)` is false since the backend's
file existed (`beExist`), so no `os.RemoveAll` and no error; `ValidateMaxLearnerConfig(cfg.MaxLearners,
c.cl.Members(), false)` under the lock, which may return an error. -/
abbrev bootstrappedCluster.Finalize.specRestart : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF) (N : Nat)
    (D : backend.Data) (dq dqs dqb dqw : DFrac) (id cid : w64) (mem' : GMap w64 apply.MemberM),
  bw.haveWAL' = true → bk.beExist' = true →
  bk.be' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be →
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
  membership.clusterImageOk bc.cl' (schema.withMemBkts (backend.rbData d.P D)) mem' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗ clusterBuiltR bc.cl' cfg id cid ∗
      backend.newPostK d.γB d.P W Pk (bootLeft N) d.be D ∗ backend.wbTok d.γB }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      backend.newPostK d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D) ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDoneR bc.cl' d.be cid mem') }}

end spec

end EtcdGrove
end Perennial
