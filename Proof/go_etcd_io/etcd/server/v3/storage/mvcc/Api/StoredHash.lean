module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.Ghost

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc Iris Iris.BI
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- A compaction at r has already occurred, and the recorded digest
was computed from a notified prefix through r. -/
def storedHash (a : AbsNames) (kh : KeyValueHash) : IProp GF :=
  iprop(∃ L : Log, nlLb a L ∗ crevAtLeast a (sint.Z kh.Revision') ∗
    ⌜LogB L ∧ -1 ≤ sint.Z kh.CompactRevision' ∧ sint.Z kh.CompactRevision' < sint.Z kh.Revision' ∧
     sint.Z kh.Revision' < L.length ∧
     kh.Hash' = hashOfLog L (sint.Z kh.CompactRevision') (sint.Z kh.Revision')⌝)

end Perennial.EtcdGrove.mvcc.api
