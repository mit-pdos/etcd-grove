/- The generated Maintenance client stores a gRPC connection. Errors
carry no facts about the state of the operation at the member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb etcd_dist
open go_etcd_io.etcd.cache.v3 (statusErrOk)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def maintenanceStubAt (mc conn : Loc) : IProp GF :=
  iprop(structFieldRef etcdserverpb.maintenanceClient go!"cc" mc ↦□
    (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #conn :
      GoInterface))

instance maintenanceStubAt_persistent (mc conn : Loc) :
    Persistent (maintenanceStubAt (GF := GF) mc conn) := by
  unfold maintenanceStubAt
  infer_instance

def defragmentCallOut (Q : DefragRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : DefragRespC, ⌜resp ≠ null⌝ ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

def hashKVCallOut (Q : HashKVRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : HashKVRespC, maintHashRecv resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-- MoveLeader's reply carries nothing the caller reads (as Defragment's). -/
def moveLeaderCallOut (Q : MoveLeaderRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : MoveLeaderRespC, ⌜resp ≠ null⌝ ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

def alarmCallOut (Q : AlarmRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : AlarmRespC, maintAlarmRecv resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

end EtcdGrove
end Perennial
