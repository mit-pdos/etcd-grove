/-
`(*ClientConn).exitIdleMode()` linked over its callees' proofs (#81 group D stage 2, 2026-12-03): the
theorem `grpc.ClientConn.wp_exitIdleMode`, which `QuePaxa/Proof/raxos/Replica/Results.lean` passes to
`DialContext`'s proof (in place of the former axiom). A linking module (`*Linked`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.ClientConn__exitIdleMode
public import Proof.google_golang_org.grpc.connectivityStateManager__updateState
public import Proof.google_golang_org.grpc.newCCResolverWrapper
public import Proof.google_golang_org.grpc.ccResolverWrapper__update
public import Proof.google_golang_org.grpc.ccResolverWrapper__eagerDial
public import Proof.google_golang_org.grpc.ClientConn__dialAddr
public import Proof.google_golang_org.grpc.ClientConn__getServerName
public import Proof.google_golang_org.grpc.readFrameKind
public import Proof.google_golang_org.grpc.readFull
public import Proof.google_golang_org.grpc.modelChoose
public import Proof.google_golang_org.grpc.internal.transport.networktype.Get
public import Proof.google_golang_org.grpc.attributes.Attributes__Value
public import Net.Proof.net.DialTimeout
public import Net.Proof.net.Conn__Close
public import Net.Proof.net.Conn__Write
public import Net.Proof.net.Conn__Read
public import Net.Proof.net.Conn__SetReadDeadline
public import Perennial.Proof.context.Link
public import Proof.google_golang_org.grpc.ccResolverWrapper__UpdateState
public import Proof.google_golang_org.grpc.ccResolverWrapper__ParseServiceConfig
public import Proof.google_golang_org.grpc.parseServiceConfig
public import Proof.google_golang_org.grpc.resolver.Address__Equal
public import Proof.google_golang_org.grpc.resolver.Target__Endpoint
public import Proof.google_golang_org.grpc.attributes.Attributes__Equal
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder__Build
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__start
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__ResolveNow
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__Close
public import Perennial.Proof.sync.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.strings.Link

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
variable [resolver_sem : google_golang_org.grpc.resolver.Assumptions]
variable [attributes_sem : google_golang_org.grpc.attributes.Assumptions]
variable [passthrough_sem : google_golang_org.grpc.internal.resolver.passthrough.Assumptions]

/-- `(*resolver.Target).Endpoint` linked. -/
theorem resolver.Target.wp_Endpoint : resolver.Target.Endpoint.spec (GF := GF) (hG := hG) :=
  resolver.Target.Endpoint.wp_proof _root_.Perennial.strings.wp_TrimPrefix

-- The eager dial's (#81's F1) instances: only the theorems below take them.
variable [HasExt netExt] [π : NetProtoGS]
variable [networktype_sem : google_golang_org.grpc.internal.transport.networktype.Assumptions]
variable [net.Assumptions] [_root_.Perennial.io.Assumptions] [go.BasicIntoValInj]

/-- `(*ClientConn).dialAddr` linked (#81's F1: the eager dial's). -/
theorem grpc.ClientConn.wp_dialAddr [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : grpc.ClientConn.dialAddr.spec (GF := GF) (hG := hG) :=
  grpc.ClientConn.dialAddr.wp_proof _root_.Perennial.context.wp_WithTimeout
    (networktype.Get.wp_proof attributes.Attributes.Value.wp_proof) net.DialTimeout.wp_proof
    grpc.ClientConn.getServerName.wp_proof net.Conn.Write.wp_proof net.Conn.SetReadDeadline.wp_proof
    (grpc.readFrameKind.wp_proof (grpc.readFull.wp_proof net.Conn.Read.wp_proof))
    net.Conn.Close.wp_proof

/-- `(*ccResolverWrapper).eagerDial` linked (#81's F1). -/
theorem grpc.ccResolverWrapper.wp_eagerDial [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    grpc.ccResolverWrapper.eagerDial.spec (GF := GF) (hG := hG) :=
  grpc.ccResolverWrapper.eagerDial.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
    _root_.Perennial.sync.Mutex.wp_Unlock grpc.ClientConn.wp_dialAddr net.Conn.Close.wp_proof
    grpc.modelChoose.wp_proof

/-- `(*ccResolverWrapper).update` linked. -/
theorem grpc.ccResolverWrapper.wp_update [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG) :=
  grpc.ccResolverWrapper.update.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
    _root_.Perennial.sync.Mutex.wp_Unlock
    (resolver.Address.Equal.wp_proof attributes.Attributes.Equal.wp_proof)
    grpc.ccResolverWrapper.wp_eagerDial

/-- `(*ClientConn).exitIdleMode` linked over its callees' proofs. -/
theorem grpc.ClientConn.wp_exitIdleMode [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    grpc.ClientConn.exitIdleMode.spec (GF := GF) (hG := hG) :=
  grpc.ClientConn.exitIdleMode.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
    _root_.Perennial.sync.Mutex.wp_Unlock _root_.Perennial.sync.rwmutex.RWMutex.wp_Lock
    _root_.Perennial.sync.rwmutex.RWMutex.wp_Unlock
    (grpc.connectivityStateManager.updateState.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
      _root_.Perennial.sync.Mutex.wp_Unlock)
    grpc.newCCResolverWrapper.wp_proof
    grpc.ccResolverWrapper.wp_update
    (grpc.ccResolverWrapper.UpdateState.wp_proof grpc.ccResolverWrapper.wp_update
      _root_.Perennial.errors.wp_New)
    (grpc.ccResolverWrapper.ParseServiceConfig.wp_proof
      (grpc.parseServiceConfig.wp_proof _root_.Perennial.strings.wp_Fields _root_.Perennial.strings.wp_Join))
    (grpc.internal.resolver.passthrough.passthroughBuilder.Build.wp_proof resolver.Target.wp_Endpoint
      (grpc.internal.resolver.passthrough.passthroughResolver.start.wp_proof resolver.Target.wp_Endpoint)
      grpc.internal.resolver.passthrough.passthroughResolver.ResolveNow.wp_proof
      grpc.internal.resolver.passthrough.passthroughResolver.Close.wp_proof
      _root_.Perennial.errors.wp_New)
    _root_.Perennial.errors.wp_New

end linked

end EtcdGrove
end Perennial
