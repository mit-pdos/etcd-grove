/- MoveLeader's wire contract (#101 item 10), shared by the member that serves
`/etcdserverpb.Maintenance/MoveLeader` (`etcdMaintSvc`) and the client that calls it. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI EtcdPb

variable {GF : BundledGFunctors}

/-- MoveLeader leaves no reply field for the workload to check, and promises nothing of who leads
afterwards (as Defragment's `etcdDefragSpecV`). -/
def etcdMoveLeaderSpecV (q : MoveLeaderReqC) (Φ : MoveLeaderRespC → IProp GF) : IProp GF :=
  iprop(⌜q.uf = []⌝ ∗ ∀ a, Φ a)

end etcd_dist
end EtcdGrove
end Perennial
