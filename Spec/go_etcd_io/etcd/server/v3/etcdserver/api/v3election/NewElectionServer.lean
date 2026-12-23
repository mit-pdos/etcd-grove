/- The interface returned by v3election.NewElectionServer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3election

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api.v3election

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions]

/-- An ElectionServer interface holding the concrete server for client c. -/
def isElectionService (sv : GoInterfaceOk) (c : Loc) : IProp GF :=
  iprop(∃ es : Loc, ⌜sv = ⟨go.GoType.PointerType electionServer.ty, #es⟩ ∧ es ≠ null⌝ ∗
    isElectionServer es c)

instance isElectionService_persistent (sv : GoInterfaceOk) (c : Loc) :
    Persistent (isElectionService (GF := GF) sv c) := by unfold isElectionService; infer_instance

/-- The constructor stores c without calling it. The handlers require the
client contract when they use it. -/
abbrev NewElectionServer.spec : Prop :=
  ∀ (c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election }}
    (App (Val (@! NewElectionServer)) (Val #c))
  {{ (sv : GoInterfaceOk), RET #(GoInterface.ok sv); isElectionService sv c }}

end v3election
end EtcdGrove
end Perennial
