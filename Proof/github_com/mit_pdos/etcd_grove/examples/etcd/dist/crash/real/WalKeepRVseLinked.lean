/- W54. Link the restart-store reader to the ordinary server WAL callee. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepRVse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W and I-S. Use the server marshaller and the WAL implementation. -/
theorem walKeepR_vse_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walCodeR ℓ cl nid sd γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(ℓ.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walCodeR ℓ cl nid sd γw ∗ scanResultR γw sd sl err }} :=
  walKeepR_vse srvWalVSE_linked ℓ cl nid sd lg γw

/-- I-W and I-S. Use the server marshaller and the WAL implementation. -/
theorem walKeepR_vse_certified_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walScanCodeR ℓ cl nid sd γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(ℓ.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walScanCodeR ℓ cl nid sd γw ∗ scanCertifiedR γw sd sl err }} :=
  walKeepR_vse_certified srvWalVSE_linked ℓ cl nid sd lg γw

#print axioms walKeepR_vse_certified_linked
#print axioms walKeepR_vse_linked
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
