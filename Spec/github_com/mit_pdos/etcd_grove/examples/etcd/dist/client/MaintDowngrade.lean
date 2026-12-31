/- Downgrade's wire contract (#102 item 10), shared by the member that serves
`/etcdserverpb.Maintenance/Downgrade` (`etcdMaintSvc`) and the client that calls it, and the fact of a
Status reply that goes with it. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvDowngrade
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI EtcdPb

variable [GooseExts] {GF : BundledGFunctors}

/-- **Downgrade's contract**: the caller sends no unknown fields and does not ask to enable a downgrade
that is allowed (`srvDgReqOk`); a success is of a Validate of an allowed version, or of a Cancel
(`srvDgOk`). The reply's fields are not described, and a Cancel's success says nothing. -/
def etcdDowngradeSpecV (q : DowngradeReqC) (Φ : DowngradeRespC → IProp GF) : IProp GF :=
  iprop(⌜q.uf = [] ∧ srvDgReqOk q⌝ ∗ ∀ a, ⌜srvDgOk q⌝ -∗ Φ a)

/-- **No downgrade is enabled** in the Status reply `a` (a missing `DowngradeInfo` reads as not enabled). -/
def statusNoDowngrade (a : StatusRespC) : Prop :=
  ∀ d, a.downgradeInfo = some d → d.enabled = false

end etcd_dist
end EtcdGrove
end Perennial
