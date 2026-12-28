/-
**What `v3electionpb.RegisterElectionServer` registers** (`server/etcdserver/api/v3election/v3electionpb`, generated; real start-up P10): the
Election service's methods and streams under their full names, with their generated handlers and the service value.
`v3election.electionServer` is a service value it takes. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api.v3election

section pure
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The interface `RegisterElectionServer` asserts the service value to (`InvGrpcServer.lean`, `testEmbeddedIface`, with
this package's qualifier). -/
def v3electionpb.testEmbeddedIface : go.GoType :=
  go.GoType.InterfaceType [go.InterfaceElem.MethodElem
    go!"go.etcd.io/etcd/server/v3/etcdserver/api/v3election/v3electionpb.testEmbeddedByValue"
    (go.signature.Signature [] false [])]

/-- **A service value `RegisterElectionServer` takes**: it implements `ElectionServer` and does not embed
`UnimplementedElectionServer` by value (facts of its method set). -/
def v3electionpb.electionSrvOk (srv : GoInterface) : Prop :=
  ∃ si : GoInterfaceOk, srv = GoInterface.ok si ∧ go.typeSetContains si.ty v3electionpb.ElectionServer.ty = true ∧
    go.typeSetContains si.ty v3electionpb.testEmbeddedIface = false

/-- The Election service's methods as registered with the service value `srv`. -/
def v3electionpb.electionRegs (srv : GoInterface) : List (GoString × GoFunc × GoInterface) :=
  [(go!"/v3electionpb.Election/Campaign", functions v3electionpb._Election_Campaign_Handler [], srv),
   (go!"/v3electionpb.Election/Proclaim", functions v3electionpb._Election_Proclaim_Handler [], srv),
   (go!"/v3electionpb.Election/Leader", functions v3electionpb._Election_Leader_Handler [], srv),
   (go!"/v3electionpb.Election/Resign", functions v3electionpb._Election_Resign_Handler [], srv)]

/-- The Election service's streams as registered with the service value `srv`. -/
def v3electionpb.electionSRegs (srv : GoInterface) : List (GoString × GoFunc × GoInterface) :=
  [(go!"/v3electionpb.Election/Observe", functions v3electionpb._Election_Observe_Handler [], srv)]

end pure

/-- `v3election`'s `*electionServer` is such a service value (its method set, from the translation). -/
theorem v3electionpb.electionSrvOk_ptr [GooseExts] [GoGlobalContext] [GoLocalContext] [sem : go.Semantics]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions] (p : Loc) :
    v3electionpb.electionSrvOk (interface.mkOk (go.GoType.PointerType electionServer.ty) #p) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · show go.typeSetContains (go.GoType.PointerType electionServer.ty) _ = true
    go_type_set
  · show go.typeSetContains (go.GoType.PointerType electionServer.ty) _ = false
    unfold v3electionpb.testEmbeddedIface
    go_type_set

end EtcdGrove
end Perennial
