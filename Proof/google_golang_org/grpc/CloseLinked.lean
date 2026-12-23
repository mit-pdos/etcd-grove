/-
**`(*grpc.ClientConn).Close` linked over its callees' proofs** (#102 item 12, 2026-12-22): the theorem
`grpc.ClientConn.wp_Close`, which the linking modules of the connection's users pass (in place of the former
axiom `grpc.ClientConn.Close.wp_proof`). A linking module (`*Linked`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.ClientConn__Close
public import Proof.google_golang_org.grpc.ccResolverWrapper__close
public import Proof.google_golang_org.grpc.connectivityStateManager__updateState
public import Proof.google_golang_org.grpc.transportFailure
public import Proof.google_golang_org.grpc.modelChooseN
public import Proof.google_golang_org.grpc.status.New
public import Perennial.Proof.sync.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

/-- `(*ClientConn).Close` linked over its callees' proofs. -/
theorem grpc.ClientConn.wp_Close : grpc.ClientConn.Close.spec (GF := GF) (hG := hG) :=
  grpc.ClientConn.Close.wp_proof _root_.Perennial.sync.Mutex.wp_Lock _root_.Perennial.sync.Mutex.wp_Unlock
    _root_.Perennial.sync.rwmutex.RWMutex.wp_Lock _root_.Perennial.sync.rwmutex.RWMutex.wp_Unlock
    (grpc.connectivityStateManager.updateState.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
      _root_.Perennial.sync.Mutex.wp_Unlock)
    (grpc.ccResolverWrapper.close.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
      _root_.Perennial.sync.Mutex.wp_Unlock)
    (grpc.transportFailure.wp_proof grpc.modelChooseN.wp_proof status.New.wp_proof)

end linked

end EtcdGrove
end Perennial
