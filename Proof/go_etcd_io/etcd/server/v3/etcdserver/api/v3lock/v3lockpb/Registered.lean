/-
**What `v3lockpb.RegisterLockServer` registers** (`server/etcdserver/api/v3lock/v3lockpb`, generated; real start-up P10): the
Lock service's methods and streams under their full names, with their generated handlers and the service value.
`v3lock.lockServer` is a service value it takes. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

section pure
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The interface `RegisterLockServer` asserts the service value to (`InvGrpcServer.lean`, `testEmbeddedIface`, with
this package's qualifier). -/
def v3lockpb.testEmbeddedIface : go.GoType :=
  go.GoType.InterfaceType [go.InterfaceElem.MethodElem
    go!"go.etcd.io/etcd/server/v3/etcdserver/api/v3lock/v3lockpb.testEmbeddedByValue"
    (go.signature.Signature [] false [])]

/-- **A service value `RegisterLockServer` takes**: it implements `LockServer` and does not embed
`UnimplementedLockServer` by value (facts of its method set). -/
def v3lockpb.lockSrvOk (srv : GoInterface) : Prop :=
  ∃ si : GoInterfaceOk, srv = GoInterface.ok si ∧ go.typeSetContains si.ty v3lockpb.LockServer.ty = true ∧
    go.typeSetContains si.ty v3lockpb.testEmbeddedIface = false

/-- The Lock service's methods as registered with the service value `srv`. -/
def v3lockpb.lockRegs (srv : GoInterface) : List (GoString × GoFunc × GoInterface) :=
  [(go!"/v3lockpb.Lock/Lock", functions v3lockpb._Lock_Lock_Handler [], srv),
   (go!"/v3lockpb.Lock/Unlock", functions v3lockpb._Lock_Unlock_Handler [], srv)]

/-- The Lock service's streams as registered with the service value `srv`. -/
def v3lockpb.lockSRegs (srv : GoInterface) : List (GoString × GoFunc × GoInterface) :=
  []

end pure

/-- `v3lock`'s `*lockServer` is such a service value (its method set, from the translation). -/
theorem v3lockpb.lockSrvOk_ptr [GooseExts] [GoGlobalContext] [GoLocalContext] [sem : go.Semantics]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions] (p : Loc) :
    v3lockpb.lockSrvOk (interface.mkOk (go.GoType.PointerType lockServer.ty) #p) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · show go.typeSetContains (go.GoType.PointerType lockServer.ty) _ = true
    go_type_set
  · show go.typeSetContains (go.GoType.PointerType lockServer.ty) _ = false
    unfold v3lockpb.testEmbeddedIface
    go_type_set

end EtcdGrove
end Perennial
