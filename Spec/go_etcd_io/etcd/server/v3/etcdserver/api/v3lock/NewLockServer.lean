/- The Lock service's interface value, constructed over a supplied client. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Defs

@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace v3lock

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions]

/-- The returned interface points to a freshly constructed server over `c`. -/
def isLockService (sv : GoInterfaceOk) (c : Loc) : IProp GF :=
  iprop(∃ ls : Loc, ⌜sv = ⟨go.GoType.PointerType lockServer.ty, #ls⟩ ∧ ls ≠ null⌝ ∗
    isLockServer ls c)

instance isLockService_persistent (sv : GoInterfaceOk) (c : Loc) :
    Persistent (isLockService (GF := GF) sv c) := by
  unfold isLockService
  infer_instance

/-- Construction only stores the pointer. The methods require the client contracts. -/
abbrev NewLockServer.spec : Prop :=
  ∀ c : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer)) (Val #c))
  {{ (sv : GoInterfaceOk), RET #(GoInterface.ok sv); isLockService sv c }}

end v3lock
end EtcdGrove
end Perennial
end
